/-
  Theorem 3 (Confluence / Church-Rosser) for full reduction of λ▷% (Section 3.4).

  Proof strategy (Hindley-Rosen + Takahashi complete development):
  Because transition substitution `[α := A]` expands a single `◀_α ▶_α` redex into an
  iterated cancellation `◀_A ▶_A`, we decompose full reduction `⟶` into two subrelations:
  1. `StepEB`: escape-bracket cancellation `◀_α ▶_α M ⟶ M` under full congruence.
     `StepEB` is orthogonal and satisfies the strong diamond property directly.
  2. `Par₂`: standard parallel reduction for `β` and `β_Λ` (without `◀ ▶`),
     which is closed under both term and transition substitution and satisfies
     Takahashi's triangle property via complete development `cd₂`.

  We show `StepEB` and `Par₂` commute (`StepEB` + `Par₂` closes via `Par₂` + `StepsEB`),
  whence `StepsEB ∪ Par₂s` has the diamond property, yielding Confluence for `Steps`.
-/
import LambdaCSP.Reduction

namespace LambdaCSP

/-! ### Generic reflexive-transitive closure and diamond-to-confluence lemma -/

private inductive Star (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (M : Term) : Star R M M
  | head {M₁ M₂ M₃ : Term} : R M₁ M₂ → Star R M₂ M₃ → Star R M₁ M₃

private theorem Star.single {R : Term → Term → Prop} {M M' : Term} (h : R M M') :
    Star R M M' :=
  .head h (.refl M')

private theorem Star.trans {R : Term → Term → Prop} {M₁ M₂ M₃ : Term}
    (h₁ : Star R M₁ M₂) (h₂ : Star R M₂ M₃) : Star R M₁ M₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hs _ ih => exact .head hs (ih h₂)

private theorem diamond_strip {R : Term → Term → Prop}
    (hdiam : ∀ {M M₁ M₂}, R M M₁ → R M M₂ → ∃ M₃, R M₁ M₃ ∧ R M₂ M₃)
    {M M₁ M₂ : Term} (h₁ : R M M₁) (h₂ : Star R M M₂) :
    ∃ M₃, Star R M₁ M₃ ∧ R M₂ M₃ := by
  induction h₂ generalizing M₁ with
  | refl _ => exact ⟨M₁, .refl M₁, h₁⟩
  | head hr _ ih =>
    rcases hdiam h₁ hr with ⟨N, hM₁N, hMN⟩
    rcases ih hMN with ⟨M₃, hNM₃, hM₂M₃⟩
    exact ⟨M₃, .head hM₁N hNM₃, hM₂M₃⟩

private theorem diamond_confluent {R : Term → Term → Prop}
    (hdiam : ∀ {M M₁ M₂}, R M M₁ → R M M₂ → ∃ M₃, R M₁ M₃ ∧ R M₂ M₃)
    {M M₁ M₂ : Term} (h₁ : Star R M M₁) (h₂ : Star R M M₂) :
    ∃ M₃, Star R M₁ M₃ ∧ Star R M₂ M₃ := by
  induction h₁ generalizing M₂ with
  | refl _ => exact ⟨M₂, h₂, .refl M₂⟩
  | head hr _ ih =>
    rcases diamond_strip hdiam hr h₂ with ⟨N, hN₁, hN₂⟩
    rcases ih hN₁ with ⟨M₃, h₁₃, h₂₃⟩
    exact ⟨M₃, h₁₃, .head hN₂ h₂₃⟩

/-! ### Part 1: Escape-bracket cancellation (`StepEB`) and its confluence -/

/-- One-step escape-bracket cancellation `◀_α ▶_α M ⟶ M` under full congruence. -/
private inductive StepEB : Term → Term → Prop where
  | esc_brk (α : Nat) (M : Term) :
      StepEB (.esc α (.brk α M)) M
  | lam (τ : Ty) {M M' : Term} :
      StepEB M M' → StepEB (.lam τ M) (.lam τ M')
  | appL {M M' : Term} (N : Term) :
      StepEB M M' → StepEB (.app M N) (.app M' N)
  | appR (M : Term) {N N' : Term} :
      StepEB N N' → StepEB (.app M N) (.app M N')
  | brk (α : Nat) {M M' : Term} :
      StepEB M M' → StepEB (.brk α M) (.brk α M')
  | esc (α : Nat) {M M' : Term} :
      StepEB M M' → StepEB (.esc α M) (.esc α M')
  | tlam {M M' : Term} :
      StepEB M M' → StepEB (.tlam M) (.tlam M')
  | tapp {M M' : Term} (A : Trans) :
      StepEB M M' → StepEB (.tapp M A) (.tapp M' A)
  | csp (α : Nat) {M M' : Term} :
      StepEB M M' → StepEB (.csp α M) (.csp α M')

private abbrev StepsEB := Star StepEB

private theorem StepEB.toStep {M M' : Term} (h : StepEB M M') : Step M M' := by
  induction h with
  | esc_brk α M => exact .esc_brk α M
  | lam τ _ ih => exact .lam τ ih
  | appL N _ ih => exact .appL N ih
  | appR M _ ih => exact .appR M ih
  | brk α _ ih => exact .brk α ih
  | esc α _ ih => exact .esc α ih
  | tlam _ ih => exact .tlam ih
  | tapp A _ ih => exact .tapp A ih
  | csp α _ ih => exact .csp α ih

private theorem StepsEB.toSteps {M M' : Term} (h : StepsEB M M') : Steps M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head hs.toStep ih

private theorem StepEB.congr_mkBrk (A : Trans) {M M' : Term} (h : StepEB M M') :
    StepEB (mkBrk A M) (mkBrk A M') := by
  induction A with
  | nil => exact h
  | cons α A ih => exact .brk α ih

private theorem StepEB.congr_mkEsc (A : Trans) {M M' : Term} (h : StepEB M M') :
    StepEB (mkEsc A M) (mkEsc A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.esc α h)

private theorem StepEB.congr_mkCsp (A : Trans) {M M' : Term} (h : StepEB M M') :
    StepEB (mkCsp A M) (mkCsp A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.csp α h)

private theorem StepsEB.lam (τ : Ty) {M M' : Term} (h : StepsEB M M') :
    StepsEB (.lam τ M) (.lam τ M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.lam τ hs) ih

private theorem StepsEB.appL {M M' : Term} (N : Term) (h : StepsEB M M') :
    StepsEB (.app M N) (.app M' N) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appL N hs) ih

private theorem StepsEB.appR (M : Term) {N N' : Term} (h : StepsEB N N') :
    StepsEB (.app M N) (.app M N') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appR M hs) ih

private theorem StepsEB.app {M M' N N' : Term} (hM : StepsEB M M') (hN : StepsEB N N') :
    StepsEB (.app M N) (.app M' N') :=
  (hM.appL N).trans (hN.appR M')

private theorem StepsEB.brk (α : Nat) {M M' : Term} (h : StepsEB M M') :
    StepsEB (.brk α M) (.brk α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.brk α hs) ih

private theorem StepsEB.esc (α : Nat) {M M' : Term} (h : StepsEB M M') :
    StepsEB (.esc α M) (.esc α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.esc α hs) ih

private theorem StepsEB.tlam {M M' : Term} (h : StepsEB M M') :
    StepsEB (.tlam M) (.tlam M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tlam hs) ih

private theorem StepsEB.tapp {M M' : Term} (A : Trans) (h : StepsEB M M') :
    StepsEB (.tapp M A) (.tapp M' A) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tapp A hs) ih

private theorem StepsEB.csp (α : Nat) {M M' : Term} (h : StepsEB M M') :
    StepsEB (.csp α M) (.csp α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.csp α hs) ih

private theorem StepsEB.congr_mkBrk (A : Trans) {M M' : Term} (h : StepsEB M M') :
    StepsEB (mkBrk A M) (mkBrk A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.congr_mkBrk A) ih

private theorem StepsEB.congr_mkEsc (A : Trans) {M M' : Term} (h : StepsEB M M') :
    StepsEB (mkEsc A M) (mkEsc A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.congr_mkEsc A) ih

private theorem StepsEB.congr_mkCsp (A : Trans) {M M' : Term} (h : StepsEB M M') :
    StepsEB (mkCsp A M) (mkCsp A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.congr_mkCsp A) ih

private theorem stepsEB_mkEsc_mkBrk (A : Trans) (M : Term) :
    StepsEB (mkEsc A (mkBrk A M)) M := by
  induction A with
  | nil => exact .refl M
  | cons α A ih =>
    simp only [mkEsc_cons, mkBrk_cons]
    exact .head (StepEB.congr_mkEsc A (.esc_brk α (mkBrk A M))) ih

private theorem StepEB.ren (ξ : Nat → Nat) {M M' : Term} (h : StepEB M M') :
    StepEB (M.ren ξ) (M'.ren ξ) := by
  induction h generalizing ξ with
  | esc_brk α M => exact .esc_brk α (M.ren ξ)
  | lam τ _ ih => exact .lam τ (ih (upRen ξ))
  | appL N _ ih => exact .appL (N.ren ξ) (ih ξ)
  | appR M _ ih => exact .appR (M.ren ξ) (ih ξ)
  | brk α _ ih => exact .brk α (ih ξ)
  | esc α _ ih => exact .esc α (ih ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp A _ ih => exact .tapp A (ih ξ)
  | csp α _ ih => exact .csp α (ih ξ)

private theorem StepsEB.ren (ξ : Nat → Nat) {M M' : Term} (h : StepsEB M M') :
    StepsEB (M.ren ξ) (M'.ren ξ) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.ren ξ) ih

private theorem StepEB.tren (ξ : Nat → Nat) {M M' : Term} (h : StepEB M M') :
    StepEB (M.tren ξ) (M'.tren ξ) := by
  induction h generalizing ξ with
  | esc_brk α M => exact .esc_brk (ξ α) (M.tren ξ)
  | lam τ _ ih => exact .lam (τ.tren ξ) (ih ξ)
  | appL N _ ih => exact .appL (N.tren ξ) (ih ξ)
  | appR M _ ih => exact .appR (M.tren ξ) (ih ξ)
  | brk α _ ih => exact .brk (ξ α) (ih ξ)
  | esc α _ ih => exact .esc (ξ α) (ih ξ)
  | tlam _ ih => exact .tlam (ih (upRen ξ))
  | tapp A _ ih => exact .tapp (A.map ξ) (ih ξ)
  | csp α _ ih => exact .csp (ξ α) (ih ξ)

private theorem StepsEB.tren (ξ : Nat → Nat) {M M' : Term} (h : StepsEB M M') :
    StepsEB (M.tren ξ) (M'.tren ξ) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.tren ξ) ih

private theorem StepEB.tsubst (θ : Nat → Trans) {M M' : Term} (h : StepEB M M') :
    StepsEB (M.tsubst θ) (M'.tsubst θ) := by
  induction h generalizing θ with
  | esc_brk α M => exact stepsEB_mkEsc_mkBrk (θ α) (M.tsubst θ)
  | lam τ _ ih => exact (ih θ).lam (τ.tsubst θ)
  | appL N _ ih => exact (ih θ).appL (N.tsubst θ)
  | appR M _ ih => exact (ih θ).appR (M.tsubst θ)
  | brk α _ ih => exact (ih θ).congr_mkBrk (θ α)
  | esc α _ ih => exact (ih θ).congr_mkEsc (θ α)
  | tlam _ ih => exact (ih (upTSubst θ)).tlam
  | tapp A _ ih => exact (ih θ).tapp (A.flatMap θ)
  | csp α _ ih => exact (ih θ).congr_mkCsp (θ α)

private theorem StepsEB.tsubst (θ : Nat → Trans) {M M' : Term} (h : StepsEB M M') :
    StepsEB (M.tsubst θ) (M'.tsubst θ) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact (hs.tsubst θ).trans ih

private theorem StepEB.subst_left (σ : Nat → Term) {M M' : Term} (h : StepEB M M') :
    StepEB (M.subst σ) (M'.subst σ) := by
  induction h generalizing σ with
  | esc_brk α M => exact .esc_brk α (M.subst σ)
  | lam τ _ ih => exact .lam τ (ih (upSubst σ))
  | appL N _ ih => exact .appL (N.subst σ) (ih σ)
  | appR M _ ih => exact .appR (M.subst σ) (ih σ)
  | brk α _ ih => exact .brk α (ih σ)
  | esc α _ ih => exact .esc α (ih σ)
  | tlam _ ih => exact .tlam (ih (shiftTSubst σ))
  | tapp A _ ih => exact .tapp A (ih σ)
  | csp α _ ih => exact .csp α (ih σ)

private theorem StepsEB.subst_left (σ : Nat → Term) {M M' : Term} (h : StepsEB M M') :
    StepsEB (M.subst σ) (M'.subst σ) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.subst_left σ) ih

private theorem StepsEB.subst_right (M : Term) {σ₁ σ₂ : Nat → Term}
    (hσ : ∀ x, StepsEB (σ₁ x) (σ₂ x)) :
    StepsEB (M.subst σ₁) (M.subst σ₂) := by
  induction M generalizing σ₁ σ₂ with
  | var x => exact hσ x
  | lam τ _ ih =>
    apply StepsEB.lam
    apply ih
    intro x
    cases x with
    | zero => exact .refl _
    | succ x => exact (hσ x).ren (· + 1)
  | app _ _ ih1 ih2 => exact (ih1 hσ).app (ih2 hσ)
  | brk α _ ih => exact (ih hσ).brk α
  | esc α _ ih => exact (ih hσ).esc α
  | tlam _ ih =>
    apply StepsEB.tlam
    apply ih
    intro x
    exact (hσ x).tren (· + 1)
  | tapp _ A ih => exact (ih hσ).tapp A
  | csp α _ ih => exact (ih hσ).csp α

/-- Reflexive closure of `StepEB`, used for its strong diamond property. -/
private abbrev StepEBRefl (M M' : Term) : Prop := M = M' ∨ StepEB M M'

private theorem stepEB_diamond {M M₁ M₂ : Term} (h₁ : StepEB M M₁) (h₂ : StepEB M M₂) :
    ∃ M₃, StepEBRefl M₁ M₃ ∧ StepEBRefl M₂ M₃ := by
  induction h₁ generalizing M₂ with
  | esc_brk α N =>
    cases h₂ with
    | esc_brk => exact ⟨N, Or.inl rfl, Or.inl rfl⟩
    | esc _ hBrk =>
      cases hBrk with
      | brk _ hN => exact ⟨_, Or.inr hN, Or.inr (.esc_brk α _)⟩
  | lam τ _ ih =>
    cases h₂ with
    | lam _ h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.lam τ h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.lam τ h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.lam τ h₁₃), Or.inr (.lam τ h₂₃)⟩
  | appL N hM₁ ih =>
    cases h₂ with
    | appL _ hM₂ =>
      rcases ih hM₂ with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.appL N h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.appL N h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.appL N h₁₃), Or.inr (.appL N h₂₃)⟩
    | appR _ hN₂ =>
      exact ⟨.app _ _, Or.inr (.appR _ hN₂), Or.inr (.appL _ hM₁)⟩
  | appR M hN₁ ih =>
    cases h₂ with
    | appL _ hM₂ =>
      exact ⟨.app _ _, Or.inr (.appL _ hM₂), Or.inr (.appR _ hN₁)⟩
    | appR _ hN₂ =>
      rcases ih hN₂ with ⟨N₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.appR M h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.appR M h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.appR M h₁₃), Or.inr (.appR M h₂₃)⟩
  | brk α _ ih =>
    cases h₂ with
    | brk _ h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.brk α h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.brk α h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.brk α h₁₃), Or.inr (.brk α h₂₃)⟩
  | esc α h₁' ih =>
    cases h₂ with
    | esc_brk =>
      cases h₁' with
      | brk _ hN => exact ⟨_, Or.inr (.esc_brk α _), Or.inr hN⟩
    | esc _ h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.esc α h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.esc α h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.esc α h₁₃), Or.inr (.esc α h₂₃)⟩
  | tlam _ ih =>
    cases h₂ with
    | tlam h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.tlam h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.tlam h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.tlam h₁₃), Or.inr (.tlam h₂₃)⟩
  | tapp A _ ih =>
    cases h₂ with
    | tapp _ h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.tapp A h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.tapp A h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.tapp A h₁₃), Or.inr (.tapp A h₂₃)⟩
  | csp α _ ih =>
    cases h₂ with
    | csp _ h₂' =>
      rcases ih h₂' with ⟨M₃, h₁₃ | h₁₃, h₂₃ | h₂₃⟩
      · subst h₁₃; subst h₂₃; exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · subst h₁₃; exact ⟨_, Or.inl rfl, Or.inr (.csp α h₂₃)⟩
      · subst h₂₃; exact ⟨_, Or.inr (.csp α h₁₃), Or.inl rfl⟩
      · exact ⟨_, Or.inr (.csp α h₁₃), Or.inr (.csp α h₂₃)⟩

private theorem stepEBRefl_diamond {M M₁ M₂ : Term}
    (h₁ : StepEBRefl M M₁) (h₂ : StepEBRefl M M₂) :
    ∃ M₃, StepEBRefl M₁ M₃ ∧ StepEBRefl M₂ M₃ := by
  rcases h₁ with rfl | h₁
  · exact ⟨M₂, h₂, Or.inl rfl⟩
  · rcases h₂ with rfl | h₂
    · exact ⟨M₁, Or.inl rfl, Or.inr h₁⟩
    · exact stepEB_diamond h₁ h₂

private theorem stepsEB_to_starRefl {M M' : Term} (h : StepsEB M M') :
    Star StepEBRefl M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (Or.inr hs) ih

private theorem starRefl_to_stepsEB {M M' : Term} (h : Star StepEBRefl M M') :
    StepsEB M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hr _ ih =>
    rcases hr with rfl | hs
    · exact ih
    · exact .head hs ih

private theorem stepsEB_confluent {M M₁ M₂ : Term}
    (h₁ : StepsEB M M₁) (h₂ : StepsEB M M₂) :
    ∃ M₃, StepsEB M₁ M₃ ∧ StepsEB M₂ M₃ := by
  rcases diamond_confluent stepEBRefl_diamond (stepsEB_to_starRefl h₁) (stepsEB_to_starRefl h₂) with
    ⟨M₃, h₁₃, h₂₃⟩
  exact ⟨M₃, starRefl_to_stepsEB h₁₃, starRefl_to_stepsEB h₂₃⟩

/-! ### Part 2: Parallel `β` + `β_Λ` reduction (`Par₂`) and Takahashi complete development -/

/-- Parallel reduction for `β` and `β_Λ` (excluding `◀ ▶`). -/
private inductive Par₂ : Term → Term → Prop where
  | var (x : Nat) : Par₂ (.var x) (.var x)
  | lam (τ : Ty) {M M' : Term} :
      Par₂ M M' → Par₂ (.lam τ M) (.lam τ M')
  | app {M M' N N' : Term} :
      Par₂ M M' → Par₂ N N' → Par₂ (.app M N) (.app M' N')
  | brk (α : Nat) {M M' : Term} :
      Par₂ M M' → Par₂ (.brk α M) (.brk α M')
  | esc (α : Nat) {M M' : Term} :
      Par₂ M M' → Par₂ (.esc α M) (.esc α M')
  | tlam {M M' : Term} :
      Par₂ M M' → Par₂ (.tlam M) (.tlam M')
  | tapp {M M' : Term} (A : Trans) :
      Par₂ M M' → Par₂ (.tapp M A) (.tapp M' A)
  | csp (α : Nat) {M M' : Term} :
      Par₂ M M' → Par₂ (.csp α M) (.csp α M')
  | beta (τ : Ty) {M M' N N' : Term} :
      Par₂ M M' → Par₂ N N' → Par₂ (.app (.lam τ M) N) (M'.subst0 N')
  | beta_tlam {M M' : Term} (A : Trans) :
      Par₂ M M' → Par₂ (.tapp (.tlam M) A) (M'.tsubst0 A)

private abbrev Par₂s := Star Par₂

private theorem Par₂.refl (M : Term) : Par₂ M M := by
  induction M with
  | var x => exact .var x
  | lam τ _ ih => exact .lam τ ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | brk α _ ih => exact .brk α ih
  | esc α _ ih => exact .esc α ih
  | tlam _ ih => exact .tlam ih
  | tapp _ A ih => exact .tapp A ih
  | csp α _ ih => exact .csp α ih

private theorem Par₂.toSteps {M M' : Term} (h : Par₂ M M') : Steps M M' := by
  induction h with
  | var _ => exact .refl _
  | lam τ _ ih => exact ih.lam τ
  | app _ _ ih1 ih2 => exact ih1.app ih2
  | brk α _ ih => exact ih.brk α
  | esc α _ ih => exact ih.esc α
  | tlam _ ih => exact ih.tlam
  | tapp A _ ih => exact ih.tapp A
  | csp α _ ih => exact ih.csp α
  | beta τ _ _ ih1 ih2 =>
    exact ((ih1.lam τ).app ih2).tail (.beta τ _ _)
  | beta_tlam A _ ih =>
    exact (ih.tlam.tapp A).tail (.beta_tlam _ A)

private theorem Par₂s.toSteps {M M' : Term} (h : Par₂s M M') : Steps M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hp _ ih => exact hp.toSteps.trans ih

private theorem Par₂.congr_mkBrk (A : Trans) {M M' : Term} (h : Par₂ M M') :
    Par₂ (mkBrk A M) (mkBrk A M') := by
  induction A with
  | nil => exact h
  | cons α A ih => exact .brk α ih

private theorem Par₂.congr_mkEsc (A : Trans) {M M' : Term} (h : Par₂ M M') :
    Par₂ (mkEsc A M) (mkEsc A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.esc α h)

private theorem Par₂.congr_mkCsp (A : Trans) {M M' : Term} (h : Par₂ M M') :
    Par₂ (mkCsp A M) (mkCsp A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.csp α h)

private theorem Par₂.ren (ξ : Nat → Nat) {M M' : Term} (h : Par₂ M M') :
    Par₂ (M.ren ξ) (M'.ren ξ) := by
  induction h generalizing ξ with
  | var x => exact .var (ξ x)
  | lam τ _ ih => exact .lam τ (ih (upRen ξ))
  | app _ _ ih1 ih2 => exact .app (ih1 ξ) (ih2 ξ)
  | brk α _ ih => exact .brk α (ih ξ)
  | esc α _ ih => exact .esc α (ih ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp A _ ih => exact .tapp A (ih ξ)
  | csp α _ ih => exact .csp α (ih ξ)
  | @beta τ _ M' _ N' _ _ ih1 ih2 =>
    have hEq : (M'.subst0 N').ren ξ = (M'.ren (upRen ξ)).subst0 (N'.ren ξ) := by
      rw [Term.ren_eq_subst, Term.ren_eq_subst, Term.ren_eq_subst, Term.subst_subst0]
      congr 2; funext x; cases x <;> rfl
    rw [hEq]
    exact .beta τ (ih1 (upRen ξ)) (ih2 ξ)
  | beta_tlam A _ ih =>
    rw [Term.ren_tsubst]
    exact .beta_tlam A (ih ξ)

private theorem Par₂.tren (ξ : Nat → Nat) {M M' : Term} (h : Par₂ M M') :
    Par₂ (M.tren ξ) (M'.tren ξ) := by
  induction h generalizing ξ with
  | var x => exact .var x
  | lam τ _ ih => exact .lam (τ.tren ξ) (ih ξ)
  | app _ _ ih1 ih2 => exact .app (ih1 ξ) (ih2 ξ)
  | brk α _ ih => exact .brk (ξ α) (ih ξ)
  | esc α _ ih => exact .esc (ξ α) (ih ξ)
  | tlam _ ih => exact .tlam (ih (upRen ξ))
  | tapp A _ ih => exact .tapp (A.map ξ) (ih ξ)
  | csp α _ ih => exact .csp (ξ α) (ih ξ)
  | @beta τ _ M' _ N' _ _ ih1 ih2 =>
    have hEq : (M'.subst0 N').tren ξ = (M'.tren ξ).subst0 (N'.tren ξ) := by
      rw [Term.tren_eq_tsubst, Term.tren_eq_tsubst, Term.tren_eq_tsubst, Term.tsubst_subst0]
    rw [hEq]
    exact .beta (τ.tren ξ) (ih1 ξ) (ih2 ξ)
  | @beta_tlam _ M' A _ ih =>
    have hEq : (M'.tsubst0 A).tren ξ = (M'.tren (upRen ξ)).tsubst0 (A.map ξ) := by
      rw [Term.tren_eq_tsubst, Term.tren_eq_tsubst, Term.tsubst_tsubst0]
      have hA : A.flatMap (fun α => [ξ α]) = A.map ξ := by
        induction A with
        | nil => rfl
        | cons α A ihA => simp [ihA]
      rw [hA]
      congr 2; funext α; cases α <;> rfl
    rw [hEq]
    exact .beta_tlam (A.map ξ) (ih (upRen ξ))

private theorem Par₂.tsubst (θ : Nat → Trans) {M M' : Term} (h : Par₂ M M') :
    Par₂ (M.tsubst θ) (M'.tsubst θ) := by
  induction h generalizing θ with
  | var x => exact .var x
  | lam τ _ ih => exact .lam (τ.tsubst θ) (ih θ)
  | app _ _ ih1 ih2 => exact .app (ih1 θ) (ih2 θ)
  | brk α _ ih => exact (ih θ).congr_mkBrk (θ α)
  | esc α _ ih => exact (ih θ).congr_mkEsc (θ α)
  | tlam _ ih => exact .tlam (ih (upTSubst θ))
  | tapp A _ ih => exact .tapp (A.flatMap θ) (ih θ)
  | csp α _ ih => exact (ih θ).congr_mkCsp (θ α)
  | beta τ _ _ ih1 ih2 =>
    rw [Term.tsubst_subst0]
    exact .beta (τ.tsubst θ) (ih1 θ) (ih2 θ)
  | beta_tlam A _ ih =>
    rw [Term.tsubst_tsubst0]
    exact .beta_tlam (A.flatMap θ) (ih (upTSubst θ))

private theorem Par₂.tsubst0 (A : Trans) {M M' : Term} (h : Par₂ M M') :
    Par₂ (M.tsubst0 A) (M'.tsubst0 A) :=
  h.tsubst (singleTSubst A)

private theorem Par₂.subst {M M' : Term} {σ₁ σ₂ : Nat → Term}
    (hM : Par₂ M M') (hσ : ∀ x, Par₂ (σ₁ x) (σ₂ x)) :
    Par₂ (M.subst σ₁) (M'.subst σ₂) := by
  induction hM generalizing σ₁ σ₂ with
  | var x => exact hσ x
  | lam τ _ ih =>
    apply Par₂.lam
    apply ih
    intro x
    cases x with
    | zero => exact .var 0
    | succ x => exact (hσ x).ren (· + 1)
  | app _ _ ih1 ih2 => exact .app (ih1 hσ) (ih2 hσ)
  | brk α _ ih => exact .brk α (ih hσ)
  | esc α _ ih => exact .esc α (ih hσ)
  | tlam _ ih =>
    apply Par₂.tlam
    apply ih
    intro x
    exact (hσ x).tren (· + 1)
  | tapp A _ ih => exact .tapp A (ih hσ)
  | csp α _ ih => exact .csp α (ih hσ)
  | beta τ _ _ ih1 ih2 =>
    rw [Term.subst_subst0]
    apply Par₂.beta τ
    · apply ih1
      intro x
      cases x with
      | zero => exact .var 0
      | succ x => exact (hσ x).ren (· + 1)
    · exact ih2 hσ
  | beta_tlam A _ ih =>
    rw [Term.subst_tsubst0]
    apply Par₂.beta_tlam A
    apply ih
    intro x
    exact (hσ x).tren (· + 1)

private theorem Par₂.subst0 {M M' N N' : Term} (hM : Par₂ M M') (hN : Par₂ N N') :
    Par₂ (M.subst0 N) (M'.subst0 N') := by
  apply hM.subst
  intro x
  cases x with
  | zero => exact hN
  | succ x => exact .var x

/-- Complete development for `Par₂` (simultaneously contracts all existing `β` and `β_Λ` redexes). -/
private def cd₂ : Term → Term
  | .var x => .var x
  | .lam τ M => .lam τ (cd₂ M)
  | .app (.lam _ M) N => (cd₂ M).subst0 (cd₂ N)
  | .app M N => .app (cd₂ M) (cd₂ N)
  | .brk α M => .brk α (cd₂ M)
  | .esc α M => .esc α (cd₂ M)
  | .tlam M => .tlam (cd₂ M)
  | .tapp (.tlam M) A => (cd₂ M).tsubst0 A
  | .tapp M A => .tapp (cd₂ M) A
  | .csp α M => .csp α (cd₂ M)

/-- Takahashi's triangle property for `Par₂`. -/
private theorem par₂_triangle {M M' : Term} (h : Par₂ M M') : Par₂ M' (cd₂ M) := by
  induction h with
  | var x => exact .var x
  | lam τ _ ih => exact .lam τ ih
  | @app M M' N N' hM hN ih1 ih2 =>
    cases M with
    | lam τ B =>
      cases hM with
      | lam _ hB =>
        cases ih1 with
        | lam _ ihB => exact .beta τ ihB ih2
    | var _ | app _ _ | brk _ _ | esc _ _ | tlam _ | tapp _ _ | csp _ _ =>
      exact .app ih1 ih2
  | brk α _ ih => exact .brk α ih
  | esc α _ ih => exact .esc α ih
  | tlam _ ih => exact .tlam ih
  | @tapp M M' A hM ih =>
    cases M with
    | tlam B =>
      cases hM with
      | tlam hB =>
        cases ih with
        | tlam ihB => exact .beta_tlam A ihB
    | var _ | lam _ _ | app _ _ | brk _ _ | esc _ _ | tapp _ _ | csp _ _ =>
      exact .tapp A ih
  | csp α _ ih => exact .csp α ih
  | beta _ _ _ ih1 ih2 => exact ih1.subst0 ih2
  | beta_tlam A _ ih => exact ih.tsubst0 A

private theorem par₂_diamond {M M₁ M₂ : Term} (h₁ : Par₂ M M₁) (h₂ : Par₂ M M₂) :
    ∃ M₃, Par₂ M₁ M₃ ∧ Par₂ M₂ M₃ :=
  ⟨cd₂ M, par₂_triangle h₁, par₂_triangle h₂⟩

private theorem par₂s_confluent {M M₁ M₂ : Term} (h₁ : Par₂s M M₁) (h₂ : Par₂s M M₂) :
    ∃ M₃, Par₂s M₁ M₃ ∧ Par₂s M₂ M₃ :=
  diamond_confluent par₂_diamond h₁ h₂

/-! ### Part 3: Commutation of `StepsEB` and `Par₂s` -/

private theorem StepsEB.inv_lam {τ : Ty} {M M' : Term} (h : StepsEB (.lam τ M) (.lam τ M')) :
    StepsEB M M' := by
  generalize h1 : Term.lam τ M = X at h
  generalize h2 : Term.lam τ M' = Y at h
  induction h generalizing M M' with
  | refl _ =>
    subst h1; cases h2; exact .refl M
  | head hs _ ih =>
    subst h1
    cases hs with
    | lam _ hsB => exact .head hsB (ih rfl h2)

private theorem StepsEB.inv_tlam {M M' : Term} (h : StepsEB (.tlam M) (.tlam M')) :
    StepsEB M M' := by
  generalize h1 : Term.tlam M = X at h
  generalize h2 : Term.tlam M' = Y at h
  induction h generalizing M M' with
  | refl _ =>
    subst h1; cases h2; exact .refl M
  | head hs _ ih =>
    subst h1
    cases hs with
    | tlam hsB => exact .head hsB (ih rfl h2)

private theorem stepEB_par₂_commute {M M₁ M₂ : Term}
    (hEB : StepEB M M₁) (hPar : Par₂ M M₂) :
    ∃ M₃, Par₂ M₁ M₃ ∧ StepsEB M₂ M₃ := by
  induction hEB generalizing M₂ with
  | esc_brk α N =>
    cases hPar with
    | esc _ hBrk =>
      cases hBrk with
      | brk _ hN => exact ⟨_, hN, .single (.esc_brk α _)⟩
  | lam τ _ ih =>
    cases hPar with
    | lam _ hM =>
      rcases ih hM with ⟨M₃, hP, hE⟩
      exact ⟨.lam τ M₃, .lam τ hP, hE.lam τ⟩
  | appL N hM₁ ih =>
    cases hPar with
    | app hM₂ hN₂ =>
      rcases ih hM₂ with ⟨M₃, hP, hE⟩
      exact ⟨.app M₃ _, .app hP hN₂, hE.appL _⟩
    | @beta τ _ B' _ N' hB hN₂ =>
      cases hM₁ with
      | lam _ hB₁ =>
        rcases ih (.lam τ hB) with ⟨L₃, hP, hE⟩
        cases hP with
        | @lam _ _ B₃ hB₃ =>
          exact ⟨B₃.subst0 N', .beta τ hB₃ hN₂, hE.inv_lam.subst_left (singleSubst N')⟩
  | appR M hN₁ ih =>
    cases hPar with
    | app hM₂ hN₂ =>
      rcases ih hN₂ with ⟨N₃, hP, hE⟩
      exact ⟨.app _ N₃, .app hM₂ hP, hE.appR _⟩
    | @beta τ _ B' _ N' hB hN₂ =>
      rcases ih hN₂ with ⟨N₃, hP, hE⟩
      refine ⟨B'.subst0 N₃, .beta τ hB hP, ?_⟩
      apply StepsEB.subst_right
      intro x
      cases x with
      | zero => exact hE
      | succ x => exact .refl (.var x)
  | brk α _ ih =>
    cases hPar with
    | brk _ hM =>
      rcases ih hM with ⟨M₃, hP, hE⟩
      exact ⟨.brk α M₃, .brk α hP, hE.brk α⟩
  | esc α _ ih =>
    cases hPar with
    | esc _ hM =>
      rcases ih hM with ⟨M₃, hP, hE⟩
      exact ⟨.esc α M₃, .esc α hP, hE.esc α⟩
  | tlam _ ih =>
    cases hPar with
    | tlam hM =>
      rcases ih hM with ⟨M₃, hP, hE⟩
      exact ⟨.tlam M₃, .tlam hP, hE.tlam⟩
  | tapp A hM₁ ih =>
    cases hPar with
    | tapp _ hM₂ =>
      rcases ih hM₂ with ⟨M₃, hP, hE⟩
      exact ⟨.tapp M₃ A, .tapp A hP, hE.tapp A⟩
    | @beta_tlam _ B' _ hB =>
      cases hM₁ with
      | tlam hB₁ =>
        rcases ih (.tlam hB) with ⟨L₃, hP, hE⟩
        cases hP with
        | @tlam _ B₃ hB₃ =>
          exact ⟨B₃.tsubst0 A, .beta_tlam A hB₃, hE.inv_tlam.tsubst (singleTSubst A)⟩
  | csp α _ ih =>
    cases hPar with
    | csp _ hM =>
      rcases ih hM with ⟨M₃, hP, hE⟩
      exact ⟨.csp α M₃, .csp α hP, hE.csp α⟩

private theorem stepsEB_par₂_commute {M M₁ M₂ : Term}
    (hEB : StepsEB M M₁) (hPar : Par₂ M M₂) :
    ∃ M₃, Par₂ M₁ M₃ ∧ StepsEB M₂ M₃ := by
  induction hEB generalizing M₂ with
  | refl _ => exact ⟨M₂, hPar, .refl M₂⟩
  | head hs _ ih =>
    rcases stepEB_par₂_commute hs hPar with ⟨N, hPN, hEN⟩
    rcases ih hPN with ⟨M₃, hPM₃, hEM₃⟩
    exact ⟨M₃, hPM₃, hEN.trans hEM₃⟩

private theorem stepsEB_par₂s_commute {M M₁ M₂ : Term}
    (hEB : StepsEB M M₁) (hPar : Par₂s M M₂) :
    ∃ M₃, Par₂s M₁ M₃ ∧ StepsEB M₂ M₃ := by
  induction hPar generalizing M₁ with
  | refl _ => exact ⟨M₁, .refl M₁, hEB⟩
  | head hp _ ih =>
    rcases stepsEB_par₂_commute hEB hp with ⟨N, hPN, hEN⟩
    rcases ih hEN with ⟨M₃, hPM₃, hEM₃⟩
    exact ⟨M₃, .head hPN hPM₃, hEM₃⟩

/-! ### Part 4: Hindley-Rosen combination and Theorem 3 (Confluence) -/

/-- Union of the two confluent, commuting closures `StepsEB` and `Par₂s`. -/
private abbrev UnionStep (M M' : Term) : Prop := StepsEB M M' ∨ Par₂s M M'

private theorem unionStep_diamond {M M₁ M₂ : Term}
    (h₁ : UnionStep M M₁) (h₂ : UnionStep M M₂) :
    ∃ M₃, UnionStep M₁ M₃ ∧ UnionStep M₂ M₃ := by
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · rcases stepsEB_confluent h₁ h₂ with ⟨M₃, h₁₃, h₂₃⟩
      exact ⟨M₃, Or.inl h₁₃, Or.inl h₂₃⟩
    · rcases stepsEB_par₂s_commute h₁ h₂ with ⟨M₃, h₁₃, h₂₃⟩
      exact ⟨M₃, Or.inr h₁₃, Or.inl h₂₃⟩
  · rcases h₂ with h₂ | h₂
    · rcases stepsEB_par₂s_commute h₂ h₁ with ⟨M₃, h₂₃, h₁₃⟩
      exact ⟨M₃, Or.inl h₁₃, Or.inr h₂₃⟩
    · rcases par₂s_confluent h₁ h₂ with ⟨M₃, h₁₃, h₂₃⟩
      exact ⟨M₃, Or.inr h₁₃, Or.inr h₂₃⟩

private theorem step_split {M M' : Term} (h : Step M M') : StepEB M M' ∨ Par₂ M M' := by
  induction h with
  | beta τ M N => exact Or.inr (.beta τ (.refl M) (.refl N))
  | esc_brk α M => exact Or.inl (.esc_brk α M)
  | beta_tlam M A => exact Or.inr (.beta_tlam A (.refl M))
  | lam τ _ ih => exact ih.elim (Or.inl ∘ .lam τ) (Or.inr ∘ .lam τ)
  | appL N _ ih => exact ih.elim (Or.inl ∘ .appL N) (fun hp => Or.inr (.app hp (.refl N)))
  | appR M _ ih => exact ih.elim (Or.inl ∘ .appR M) (fun hp => Or.inr (.app (.refl M) hp))
  | brk α _ ih => exact ih.elim (Or.inl ∘ .brk α) (Or.inr ∘ .brk α)
  | esc α _ ih => exact ih.elim (Or.inl ∘ .esc α) (Or.inr ∘ .esc α)
  | tlam _ ih => exact ih.elim (Or.inl ∘ .tlam) (Or.inr ∘ .tlam)
  | tapp A _ ih => exact ih.elim (Or.inl ∘ .tapp A) (Or.inr ∘ .tapp A)
  | csp α _ ih => exact ih.elim (Or.inl ∘ .csp α) (Or.inr ∘ .csp α)

private theorem step_to_unionStep {M M' : Term} (h : Step M M') : UnionStep M M' :=
  (step_split h).elim (Or.inl ∘ Star.single) (Or.inr ∘ Star.single)

private theorem steps_to_starUnion {M M' : Term} (h : Steps M M') : Star UnionStep M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (step_to_unionStep hs) ih

private theorem starUnion_to_steps {M M' : Term} (h : Star UnionStep M M') : Steps M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hu _ ih =>
    rcases hu with hEB | hPar
    · exact hEB.toSteps.trans ih
    · exact hPar.toSteps.trans ih

/-- **Theorem 3 (Confluence)**:
    For any term `M`, if `M ⟶* M₁` and `M ⟶* M₂`, then there exists `M₃`
    such that `M₁ ⟶* M₃` and `M₂ ⟶* M₃`. -/
theorem confluence {M M₁ M₂ : Term} (h₁ : Steps M M₁) (h₂ : Steps M M₂) :
    ∃ M₃, Steps M₁ M₃ ∧ Steps M₂ M₃ := by
  rcases diamond_confluent unionStep_diamond (steps_to_starUnion h₁) (steps_to_starUnion h₂) with
    ⟨M₃, h₁₃, h₂₃⟩
  exact ⟨M₃, starUnion_to_steps h₁₃, starUnion_to_steps h₂₃⟩

end LambdaCSP
