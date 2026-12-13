/-
  Call-by-value staged semantics and Theorems 4–7 for λ▷% (Section 4, Defs. 5–7, Fig. 4):
  - Theorem 4: `StagedStep A M M' → Step M M'` (`⟶_s ⊆ ⟶`)
  - Theorem 5: Unique Decomposition (and determinism of `StagedStep`)
  - Theorem 6: Progress
  - Theorem 7: Type-Safe Residualization
-/
import LambdaCSP.StrongNorm

namespace LambdaCSP

/-! ### Values, Redexes, and Evaluation Contexts (Definitions 5 & 6) -/

/-- Stage-indexed values `v^A ∈ V^A` (Definition 5).
    Under `tlam`, the stage `A` is shifted by `· + 1` to match de Bruijn transition indexing. -/
inductive Val : Trans → Term → Prop where
  | var {A : Trans} (hA : A ≠ []) (x : Nat) :
      Val A (.var x)
  | lam0 (τ : Ty) (M : Term) :
      Val [] (.lam τ M)
  | lam {A : Trans} (hA : A ≠ []) (τ : Ty) {M : Term} :
      Val A M → Val A (.lam τ M)
  | app {A : Trans} (hA : A ≠ []) {M N : Term} :
      Val A M → Val A N → Val A (.app M N)
  | brk {A : Trans} (α : Nat) {M : Term} :
      Val (A ++ [α]) M → Val A (.brk α M)
  | esc {A A' : Trans} (α : Nat) (hA : A = A' ++ [α]) (hA' : A' ≠ []) {M : Term} :
      Val A' M → Val A (.esc α M)
  | tlam {A : Trans} {M : Term} :
      Val (A.map (· + 1)) M → Val A (.tlam M)
  | tapp {A : Trans} (hA : A ≠ []) {M : Term} (B : Trans) :
      Val A M → Val A (.tapp M B)
  | csp {A A' : Trans} (α : Nat) (hA : A = A' ++ [α]) {M : Term} :
      Val A' M → Val A (.csp α M)

/-- Stage-indexed redexes `R^B` (Definition 5 + Fig. 4).
    Note: Following Fig. 4, the `α`-redex requires its body to be a value `v^α`
    so that Unique Decomposition (Theorem 5) holds strictly. -/
inductive Redex : Trans → Term → Prop where
  | beta (τ : Ty) (M v : Term) (hv : Val [] v) :
      Redex [] (.app (.lam τ M) v)
  | beta_tlam (v : Term) (hv : Val [] v) (B : Trans) :
      Redex [] (.tapp (.tlam v) B)
  | esc_brk (α : Nat) (v : Term) (hv : Val [α] v) :
      Redex [α] (.esc α (.brk α v))

/-- Every redex sits at stage `ε` (`[]`) or a single transition variable `[α]`. -/
theorem Redex.stage_form {B : Trans} {R : Term} (h : Redex B R) :
    B = [] ∨ ∃ α, B = [α] := by
  cases h with
  | beta _ _ _ _ => exact Or.inl rfl
  | beta_tlam _ _ _ => exact Or.inl rfl
  | esc_brk α _ _ => exact Or.inr ⟨α, rfl⟩

/-- Evaluation contexts `E^A_B ∈ ECtx^A_B` (Definition 6).
    `A` is the outer stage (in the outer scope) and `B` is the hole stage (in the hole's scope). -/
inductive ECtx : Trans → Trans → Type where
  | hole (A : Trans) : ECtx A A
  | lam {A B : Trans} (hA : A ≠ []) (τ : Ty) (E : ECtx A B) : ECtx A B
  | appL {A B : Trans} (E : ECtx A B) (N : Term) : ECtx A B
  | appR {A B : Trans} {v : Term} (hv : Val A v) (E : ECtx A B) : ECtx A B
  | brk {A B : Trans} (α : Nat) (E : ECtx (A ++ [α]) B) : ECtx A B
  | esc {A A' B : Trans} (α : Nat) (hA : A = A' ++ [α]) (E : ECtx A' B) : ECtx A B
  | tlam {A B : Trans} (E : ECtx (A.map (· + 1)) B) : ECtx A B
  | tapp {A B : Trans} (E : ECtx A B) (C : Trans) : ECtx A B
  | csp {A A' B : Trans} (α : Nat) (hA : A = A' ++ [α]) (E : ECtx A' B) : ECtx A B

/-- Plug a term `M` into the hole of an evaluation context `E^A_B[M]`. -/
def ECtx.fill {A B : Trans} : ECtx A B → Term → Term
  | .hole _, M => M
  | .lam _ τ E, M => .lam τ (E.fill M)
  | .appL E N, M => .app (E.fill M) N
  | .appR (v := v) _ E, M => .app v (E.fill M)
  | .brk α E, M => .brk α (E.fill M)
  | .esc α _ E, M => .esc α (E.fill M)
  | .tlam E, M => .tlam (E.fill M)
  | .tapp E C, M => .tapp (E.fill M) C
  | .csp α _ E, M => .csp α (E.fill M)

/-! ### Staged Reduction (Definition 7, Fig. 4) and Theorem 4 -/

/-- One-step call-by-value staged reduction at outer stage `A`: `M ⟶_s M'` (Fig. 4). -/
inductive StagedStep (A : Trans) : Term → Term → Prop where
  | beta (E : ECtx A []) (τ : Ty) (M v : Term) (hv : Val [] v) :
      StagedStep A (E.fill (.app (.lam τ M) v)) (E.fill (M.subst0 v))
  | beta_tlam (E : ECtx A []) (v : Term) (hv : Val [] v) (B : Trans) :
      StagedStep A (E.fill (.tapp (.tlam v) B)) (E.fill (v.tsubst0 B))
  | esc_brk (α : Nat) (E : ECtx A [α]) (v : Term) (hv : Val [α] v) :
      StagedStep A (E.fill (.esc α (.brk α v))) (E.fill v)

/-- Reflexive-transitive closure `M ⟶_s* M'` of staged reduction at stage `A`. -/
inductive StagedSteps (A : Trans) : Term → Term → Prop where
  | refl (M : Term) : StagedSteps A M M
  | head {M₁ M₂ M₃ : Term} : StagedStep A M₁ M₂ → StagedSteps A M₂ M₃ → StagedSteps A M₁ M₃

theorem ECtx.fill_step {A B : Trans} (E : ECtx A B) {M M' : Term} (h : Step M M') :
    Step (E.fill M) (E.fill M') := by
  induction E with
  | hole _ => exact h
  | lam _ τ _ ih => exact .lam τ ih
  | appL _ N ih => exact .appL N ih
  | appR _ _ ih => exact .appR _ ih
  | brk α _ ih => exact .brk α ih
  | esc α _ _ ih => exact .esc α ih
  | tlam _ ih => exact .tlam ih
  | tapp _ C ih => exact .tapp C ih
  | csp α _ _ ih => exact .csp α ih

/-- **Theorem 4 (`⟶_s ⊆ ⟶`)**: Staged reduction is a subrelation of full reduction. -/
theorem stagedStep_to_step {A : Trans} {M M' : Term} (h : StagedStep A M M') : Step M M' := by
  cases h with
  | beta E τ M v _ => exact E.fill_step (.beta τ M v)
  | beta_tlam E v _ B => exact E.fill_step (.beta_tlam v B)
  | esc_brk α E v _ => exact E.fill_step (.esc_brk α v)

theorem stagedSteps_to_steps {A : Trans} {M M' : Term} (h : StagedSteps A M M') : Steps M M' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (stagedStep_to_step hs) ih

/-- Subject reduction for staged reduction (immediate from Theorems 1 and 4). -/
theorem staged_subject_reduction {Γ : Ctx} {Δ : TCtx} {A : Trans} {M M' : Term} {τ : Ty}
    (hTy : Typing Γ Δ A M τ) (hStep : StagedStep A M M') :
    Typing Γ Δ A M' τ :=
  subject_reduction hTy (stagedStep_to_step hStep)

/-! ### Disjointness and Syntactic Uniqueness of Decomposition -/

private theorem append_singleton_inj {A₁ A₂ : Trans} {α β : Nat}
    (h : A₁ ++ [α] = A₂ ++ [β]) : A₁ = A₂ ∧ α = β := by
  have h1 := List.append_inj_left' h rfl
  have h2 := List.append_inj_right' h rfl
  exact ⟨h1, List.cons.inj h2 |>.1⟩

theorem not_val_redex {A : Trans} {M : Term} (hVal : Val A M) (hRed : Redex A M) : False := by
  cases hRed with
  | beta _ _ _ _ =>
    cases hVal with
    | app hA _ _ => exact hA rfl
  | beta_tlam _ _ _ =>
    cases hVal with
    | tapp hA _ _ => exact hA rfl
  | esc_brk α _ _ =>
    cases hVal with
    | esc _ hA hA' _ =>
      have ⟨hNil, _⟩ := append_singleton_inj (A₁ := []) hA
      exact hA' hNil.symm

theorem not_val_fill {A B : Trans} (E : ECtx A B) {R : Term}
    (hVal : Val A (E.fill R)) (hRed : Redex B R) : False := by
  induction E with
  | hole _ => exact not_val_redex hVal hRed
  | lam hA _ _ ih =>
    cases hVal with
    | lam0 => exact hA rfl
    | lam _ _ hM => exact ih hM hRed
  | appL _ _ ih =>
    cases hVal with
    | app _ hM _ => exact ih hM hRed
  | appR _ _ ih =>
    cases hVal with
    | app _ _ hN => exact ih hN hRed
  | brk _ _ ih =>
    cases hVal with
    | brk _ hM => exact ih hM hRed
  | esc _ hA _ ih =>
    cases hVal with
    | esc _ hA₂ _ hM =>
      have ⟨hEq, _⟩ := append_singleton_inj (hA.symm.trans hA₂)
      subst hEq
      exact ih hM hRed
  | tlam _ ih =>
    cases hVal with
    | tlam hM => exact ih hM hRed
  | tapp _ _ ih =>
    cases hVal with
    | tapp _ _ hM => exact ih hM hRed
  | csp _ hA _ ih =>
    cases hVal with
    | csp _ hA₂ hM =>
      have ⟨hEq, _⟩ := append_singleton_inj (hA.symm.trans hA₂)
      subst hEq
      exact ih hM hRed

/-- A decomposition of a term `M` at stage `A` into a hole stage `B`,
    an evaluation context `E : ECtx A B`, and a `B`-redex `R`. -/
structure Decomp (A : Trans) (M : Term) where
  stage : Trans
  ctx : ECtx A stage
  redex : Term
  isRedex : Redex stage redex
  eq : M = ctx.fill redex

/-- Syntactic uniqueness of evaluation-context / redex decomposition (untyped). -/
theorem decomp_unique_aux {A B₁ B₂ : Trans} (E₁ : ECtx A B₁) (E₂ : ECtx A B₂)
    {R₁ R₂ : Term} (hR₁ : Redex B₁ R₁) (hR₂ : Redex B₂ R₂)
    (hEq : E₁.fill R₁ = E₂.fill R₂) :
    B₁ = B₂ ∧ HEq E₁ E₂ ∧ R₁ = R₂ := by
  induction E₁ generalizing B₂ with
  | hole A =>
    cases E₂ with
    | hole _ => exact ⟨rfl, HEq.rfl, hEq⟩
    | lam hA _ E₂' =>
      cases hR₁ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | appL E₂' N =>
      cases hR₁ with
      | beta τ M v _ =>
        simp only [ECtx.fill, Term.app.injEq] at hEq
        exact False.elim (not_val_fill E₂' (hEq.1 ▸ Val.lam0 τ M) hR₂)
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | appR hv E₂' =>
      cases hR₁ with
      | beta _ _ v hv' =>
        simp only [ECtx.fill, Term.app.injEq] at hEq
        exact False.elim (not_val_fill E₂' (hEq.2 ▸ hv') hR₂)
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | brk _ _ =>
      cases hR₁ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | esc α hA E₂' =>
      cases hR₁ with
      | esc_brk β v hv =>
        simp only [ECtx.fill, Term.esc.injEq] at hEq
        rcases hEq with ⟨rfl, hBrk⟩
        have ⟨hNil, _⟩ := append_singleton_inj (A₁ := []) hA
        subst hNil
        exact False.elim (not_val_fill E₂' (hBrk ▸ Val.brk β hv) hR₂)
      | beta _ _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | tlam _ =>
      cases hR₁ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | tapp E₂' C =>
      cases hR₁ with
      | beta_tlam v hv _ =>
        simp only [ECtx.fill, Term.tapp.injEq] at hEq
        exact False.elim (not_val_fill E₂' (hEq.1 ▸ Val.tlam hv) hR₂)
      | beta _ _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | csp _ _ _ =>
      cases hR₁ <;> simp only [ECtx.fill] at hEq <;> cases hEq
  | lam hA₁ τ₁ E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | lam hA₂ τ₂ E₂' =>
      simp only [ECtx.fill, Term.lam.injEq] at hEq
      rcases hEq with ⟨rfl, hFill⟩
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | appL E₁' N₁ ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ with
      | beta τ M v _ =>
        simp only [ECtx.fill, Term.app.injEq] at hEq
        exact False.elim (not_val_fill E₁' (hEq.1.symm ▸ Val.lam0 τ M) hR₁)
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | appL E₂' N₂ =>
      simp only [ECtx.fill, Term.app.injEq] at hEq
      rcases hEq with ⟨hFill, rfl⟩
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | appR hv E₂' =>
      simp only [ECtx.fill, Term.app.injEq] at hEq
      exact False.elim (not_val_fill E₁' (hEq.1.symm ▸ hv) hR₁)
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | appR hv₁ E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ with
      | beta _ _ v hv' =>
        simp only [ECtx.fill, Term.app.injEq] at hEq
        exact False.elim (not_val_fill E₁' (hEq.2.symm ▸ hv') hR₁)
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | appL E₂' N₂ =>
      simp only [ECtx.fill, Term.app.injEq] at hEq
      exact False.elim (not_val_fill E₂' (hEq.1 ▸ hv₁) hR₂)
    | appR hv₂ E₂' =>
      simp only [ECtx.fill, Term.app.injEq] at hEq
      rcases hEq with ⟨rfl, hFill⟩
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | brk α₁ E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | brk α₂ E₂' =>
      simp only [ECtx.fill, Term.brk.injEq] at hEq
      rcases hEq with ⟨rfl, hFill⟩
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | esc α₁ hA₁ E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ with
      | esc_brk β v hv =>
        simp only [ECtx.fill, Term.esc.injEq] at hEq
        rcases hEq with ⟨rfl, hBrk⟩
        have ⟨hNil, _⟩ := append_singleton_inj (A₁ := []) hA₁
        subst hNil
        exact False.elim (not_val_fill E₁' (hBrk.symm ▸ Val.brk α₁ hv) hR₁)
      | beta _ _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | beta_tlam _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | esc α₂ hA₂ E₂' =>
      simp only [ECtx.fill, Term.esc.injEq] at hEq
      rcases hEq with ⟨rfl, hFill⟩
      have ⟨hEqA, _⟩ := append_singleton_inj (hA₁.symm.trans hA₂)
      subst hEqA
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | tlam E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | tlam E₂' =>
      simp only [ECtx.fill, Term.tlam.injEq] at hEq
      rcases ih E₂' hR₁ hR₂ hEq with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | tapp E₁' C₁ ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ with
      | beta_tlam v hv _ =>
        simp only [ECtx.fill, Term.tapp.injEq] at hEq
        exact False.elim (not_val_fill E₁' (hEq.1.symm ▸ Val.tlam hv) hR₁)
      | beta _ _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
      | esc_brk _ _ _ => simp only [ECtx.fill] at hEq; cases hEq
    | tapp E₂' C₂ =>
      simp only [ECtx.fill, Term.tapp.injEq] at hEq
      rcases hEq with ⟨hFill, rfl⟩
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq
  | csp α₁ hA₁ E₁' ih =>
    cases E₂ with
    | hole _ =>
      cases hR₂ <;> simp only [ECtx.fill] at hEq <;> cases hEq
    | csp α₂ hA₂ E₂' =>
      simp only [ECtx.fill, Term.csp.injEq] at hEq
      rcases hEq with ⟨rfl, hFill⟩
      have ⟨hEqA, _⟩ := append_singleton_inj (hA₁.symm.trans hA₂)
      subst hEqA
      rcases ih E₂' hR₁ hR₂ hFill with ⟨rfl, hE, rfl⟩
      cases eq_of_heq hE
      exact ⟨rfl, HEq.rfl, rfl⟩
    | _ => simp only [ECtx.fill] at hEq; cases hEq

theorem decomp_unique {A : Trans} {M : Term} (d₁ d₂ : Decomp A M) : d₁ = d₂ := by
  rcases d₁ with ⟨B₁, E₁, R₁, hR₁, hEq₁⟩
  rcases d₂ with ⟨B₂, E₂, R₂, hR₂, hEq₂⟩
  rcases decomp_unique_aux E₁ E₂ hR₁ hR₂ (hEq₁.symm.trans hEq₂) with ⟨rfl, hE, rfl⟩
  cases eq_of_heq hE
  rfl

/-- Determinism of staged reduction at any fixed outer stage `A`. -/
theorem stagedStep_deterministic {A : Trans} {M M₁ M₂ : Term}
    (h₁ : StagedStep A M M₁) (h₂ : StagedStep A M M₂) : M₁ = M₂ := by
  cases h₁ with
  | beta E₁ τ₁ B₁ v₁ hv₁ =>
    generalize hM : E₁.fill (.app (.lam τ₁ B₁) v₁) = X at h₂
    cases h₂ with
    | beta E₂ τ₂ B₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta τ₁ B₁ v₁ hv₁) (.beta τ₂ B₂ v₂ hv₂) hM with
        ⟨_, hE, hR⟩
      cases eq_of_heq hE
      cases hR
      rfl
    | beta_tlam E₂ v₂ hv₂ C₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta τ₁ B₁ v₁ hv₁) (.beta_tlam v₂ hv₂ C₂) hM with
        ⟨_, _, hR⟩
      cases hR
    | esc_brk α E₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta τ₁ B₁ v₁ hv₁) (.esc_brk α v₂ hv₂) hM with
        ⟨hB, _, _⟩
      cases hB
  | beta_tlam E₁ v₁ hv₁ C₁ =>
    generalize hM : E₁.fill (.tapp (.tlam v₁) C₁) = X at h₂
    cases h₂ with
    | beta E₂ τ₂ B₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta_tlam v₁ hv₁ C₁) (.beta τ₂ B₂ v₂ hv₂) hM with
        ⟨_, _, hR⟩
      cases hR
    | beta_tlam E₂ v₂ hv₂ C₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta_tlam v₁ hv₁ C₁) (.beta_tlam v₂ hv₂ C₂) hM with
        ⟨_, hE, hR⟩
      cases eq_of_heq hE
      cases hR
      rfl
    | esc_brk α E₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.beta_tlam v₁ hv₁ C₁) (.esc_brk α v₂ hv₂) hM with
        ⟨hB, _, _⟩
      cases hB
  | esc_brk α₁ E₁ v₁ hv₁ =>
    generalize hM : E₁.fill (.esc α₁ (.brk α₁ v₁)) = X at h₂
    cases h₂ with
    | beta E₂ τ₂ B₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.esc_brk α₁ v₁ hv₁) (.beta τ₂ B₂ v₂ hv₂) hM with
        ⟨hB, _, _⟩
      cases hB
    | beta_tlam E₂ v₂ hv₂ C₂ =>
      rcases decomp_unique_aux E₁ E₂ (.esc_brk α₁ v₁ hv₁) (.beta_tlam v₂ hv₂ C₂) hM with
        ⟨hB, _, _⟩
      cases hB
    | esc_brk α₂ E₂ v₂ hv₂ =>
      rcases decomp_unique_aux E₁ E₂ (.esc_brk α₁ v₁ hv₁) (.esc_brk α₂ v₂ hv₂) hM with
        ⟨hB, hE, hR⟩
      cases hB
      cases eq_of_heq hE
      cases hR
      rfl

/-! ### Canonical Forms for Stage-ε Values and Theorem 5 (Unique Decomposition) -/

/-- `NoStageZero Γ` states that `Γ` has no variable declared at stage `ε` (`[]`). -/
def NoStageZero (Γ : Ctx) : Prop :=
  ∀ x τ, Γ x ≠ some (τ, [])

theorem NoStageZero.extend {Γ : Ctx} (h : NoStageZero Γ) {τ : Ty} {A : Trans} (hA : A ≠ []) :
    NoStageZero (Γ.extend τ A) := by
  intro x σ hx
  cases x with
  | zero =>
    simp only [Ctx.extend_zero, Option.some.injEq, Prod.mk.injEq] at hx
    exact hA hx.2
  | succ x => exact h x σ hx

theorem NoStageZero.shiftT {Γ : Ctx} (h : NoStageZero Γ) : NoStageZero Γ.shiftT := by
  intro x σ hx
  simp only [Ctx.shiftT, Ctx.tren, Option.map_eq_some_iff] at hx
  rcases hx with ⟨⟨σ', B⟩, hx', hEq⟩
  simp only [Prod.mk.injEq] at hEq
  have hB : B = [] := List.map_eq_nil_iff.mp hEq.2
  subst hB
  exact h x σ' hx'

private theorem canonical_arr {Γ : Ctx} {Δ : TCtx} {M : Term} {τ σ : Ty}
    (hVal : Val [] M) (hTy : Typing Γ Δ [] M (.arr τ σ)) :
    ∃ τ₁ B, M = .lam τ₁ B := by
  cases hVal with
  | lam0 τ₁ B => exact ⟨τ₁, B, rfl⟩
  | brk α _ =>
    rcases hTy.inv_brk with ⟨_, hSub, _⟩
    rcases hSub.arr_right with ⟨_, _, hEq, _, _⟩
    cases hEq
  | tlam _ =>
    rcases hTy.inv_tlam with ⟨_, hSub, _⟩ | ⟨_, hSub, _⟩
    · rcases hSub.arr_right with ⟨_, _, hEq, _, _⟩; cases hEq
    · rcases hSub.arr_right with ⟨_, _, hEq, _, _⟩; cases hEq
  | var hA _ => exact False.elim (hA rfl)
  | lam hA _ _ => exact False.elim (hA rfl)
  | app hA _ _ => exact False.elim (hA rfl)
  | esc _ hA _ _ => simp at hA
  | tapp hA _ _ => exact False.elim (hA rfl)
  | csp _ hA _ => simp at hA

private theorem canonical_code {Γ : Ctx} {Δ : TCtx} {α : Nat} {M : Term} {τ : Ty}
    (hVal : Val [] M) (hTy : Typing Γ Δ [] M (.code α τ)) :
    ∃ N, Val [α] N ∧ M = .brk α N := by
  cases hVal with
  | brk β hN =>
    rcases hTy.inv_brk with ⟨_, hSub, _⟩
    rcases hSub.inv_code with ⟨rfl, _⟩
    exact ⟨_, hN, rfl⟩
  | lam0 _ _ =>
    rcases hTy.inv_lam with ⟨_, hSub, _⟩
    rcases hSub.code_right with ⟨_, hEq, _⟩
    cases hEq
  | tlam _ =>
    rcases hTy.inv_tlam with ⟨_, hSub, _⟩ | ⟨_, hSub, _⟩
    · rcases hSub.code_right with ⟨_, hEq, _⟩; cases hEq
    · rcases hSub.code_right with ⟨_, hEq, _⟩; cases hEq
  | var hA _ => exact False.elim (hA rfl)
  | lam hA _ _ => exact False.elim (hA rfl)
  | app hA _ _ => exact False.elim (hA rfl)
  | esc _ hA _ _ => simp at hA
  | tapp hA _ _ => exact False.elim (hA rfl)
  | csp _ hA _ => simp at hA

private theorem canonical_all {Γ : Ctx} {Δ : TCtx} {M : Term} {τ : Ty}
    (hVal : Val [] M) (hTy : Typing Γ Δ [] M (.all τ)) :
    ∃ v, Val [] v ∧ M = .tlam v := by
  cases hVal with
  | tlam hv => exact ⟨_, hv, rfl⟩
  | lam0 _ _ =>
    rcases hTy.inv_lam with ⟨_, hSub, _⟩
    rcases hSub.all_right with ⟨_, hEq, _⟩
    cases hEq
  | brk _ _ =>
    rcases hTy.inv_brk with ⟨_, hSub, _⟩
    rcases hSub.all_right with ⟨_, hEq, _⟩
    cases hEq
  | var hA _ => exact False.elim (hA rfl)
  | lam hA _ _ => exact False.elim (hA rfl)
  | app hA _ _ => exact False.elim (hA rfl)
  | esc _ hA _ _ => simp at hA
  | tapp hA _ _ => exact False.elim (hA rfl)
  | csp _ hA _ => simp at hA

private theorem canonical_allE {Γ : Ctx} {Δ : TCtx} {M : Term} {τ : Ty}
    (hVal : Val [] M) (hTy : Typing Γ Δ [] M (.allE τ)) :
    ∃ v, Val [] v ∧ M = .tlam v := by
  cases hVal with
  | tlam hv => exact ⟨_, hv, rfl⟩
  | lam0 _ _ =>
    rcases hTy.inv_lam with ⟨_, hSub, _⟩
    rcases hSub.allE_right with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> cases hEq
  | brk _ _ =>
    rcases hTy.inv_brk with ⟨_, hSub, _⟩
    rcases hSub.allE_right with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> cases hEq
  | var hA _ => exact False.elim (hA rfl)
  | lam hA _ _ => exact False.elim (hA rfl)
  | app hA _ _ => exact False.elim (hA rfl)
  | esc _ hA _ _ => simp at hA
  | tapp hA _ _ => exact False.elim (hA rfl)
  | csp _ hA _ => simp at hA

private theorem decomposition_exists {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (hNoZero : NoStageZero Γ) (hTy : Typing Γ Δ A M τ) :
    Val A M ∨ Nonempty (Decomp A M) := by
  induction hTy with
  | @var Γ Δ A x τ hx =>
    have hA : A ≠ [] := fun hNil => hNoZero x τ (hNil ▸ hx)
    exact Or.inl (.var hA x)
  | @abs Γ Δ A M τ σ hBody ih =>
    by_cases hA : A = []
    · subst hA; exact Or.inl (.lam0 τ M)
    · rcases ih (hNoZero.extend hA) with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
      · exact Or.inl (.lam hA τ hVal)
      · exact Or.inr ⟨⟨B, .lam hA τ E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @app Γ Δ A M N τ σ hM hN ihM ihN =>
    rcases ihM hNoZero with hValM | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · rcases ihN hNoZero with hValN | ⟨⟨B, E, R, hRed, hEq⟩⟩
      · by_cases hA : A = []
        · subst hA
          rcases canonical_arr hValM hM with ⟨τ₁, Body, rfl⟩
          exact Or.inr ⟨⟨[], .hole [], .app (.lam τ₁ Body) N, .beta τ₁ Body N hValN, rfl⟩⟩
        · exact Or.inl (.app hA hValM hValN)
      · exact Or.inr ⟨⟨B, .appR hValM E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
    · exact Or.inr ⟨⟨B, .appL E N, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @brk Γ Δ A α M τ _ ih =>
    rcases ih hNoZero with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · exact Or.inl (.brk α hVal)
    · exact Or.inr ⟨⟨B, .brk α E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @esc Γ Δ A' α M τ hM ih =>
    rcases ih hNoZero with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · by_cases hA' : A' = []
      · subst hA'
        rcases canonical_code hVal hM with ⟨N, hValN, rfl⟩
        exact Or.inr ⟨⟨[α], .hole [α], .esc α (.brk α N), .esc_brk α N hValN, rfl⟩⟩
      · exact Or.inl (.esc α rfl hA' hVal)
    · exact Or.inr ⟨⟨B, .esc α rfl E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @gen Γ Δ A M τ _ ih =>
    rcases ih hNoZero.shiftT with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · exact Or.inl (.tlam hVal)
    · exact Or.inr ⟨⟨B, .tlam E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @ins Γ Δ A C M τ hM ih =>
    rcases ih hNoZero with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · by_cases hA : A = []
      · subst hA
        rcases canonical_all hVal hM with ⟨v, hValv, rfl⟩
        exact Or.inr ⟨⟨[], .hole [], .tapp (.tlam v) C, .beta_tlam v hValv C, rfl⟩⟩
      · exact Or.inl (.tapp hA C hVal)
    · exact Or.inr ⟨⟨B, .tapp E C, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @genE Γ Δ A M τ _ ih =>
    rcases ih hNoZero.shiftT with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · exact Or.inl (.tlam hVal)
    · exact Or.inr ⟨⟨B, .tlam E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @insE Γ Δ A C M τ hM _ ih =>
    rcases ih hNoZero with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · by_cases hA : A = []
      · subst hA
        rcases canonical_allE hVal hM with ⟨v, hValv, rfl⟩
        exact Or.inr ⟨⟨[], .hole [], .tapp (.tlam v) C, .beta_tlam v hValv C, rfl⟩⟩
      · exact Or.inl (.tapp hA C hVal)
    · exact Or.inr ⟨⟨B, .tapp E C, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | @csp Γ Δ A' α M τ _ _ ih =>
    rcases ih hNoZero with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
    · exact Or.inl (.csp α rfl hVal)
    · exact Or.inr ⟨⟨B, .csp α rfl E, R, hRed, by simp [ECtx.fill, hEq]⟩⟩
  | sub _ _ ih => exact ih hNoZero

/-- **Theorem 5 (Unique Decomposition)**:
    If `Γ` has no variable declared at stage `ε` and `Γ; Δ ⊢^A M : τ`, then
    either (1) `M ∈ V^A` (and `M` admits no decomposition), or
    (2) there exists a unique decomposition `(E^A_B, R^B)` with `M = E^A_B[R^B]`
    (where `B = ε` or `B = [β]` for some `β`, and `M ∉ V^A`). -/
theorem unique_decomposition {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (hNoZero : NoStageZero Γ) (hTy : Typing Γ Δ A M τ) :
    (Val A M ∧ ¬ Nonempty (Decomp A M)) ∨
    (¬ Val A M ∧ ∃ d : Decomp A M, (d.stage = [] ∨ ∃ β, d.stage = [β]) ∧ ∀ d' : Decomp A M, d' = d) := by
  rcases decomposition_exists hNoZero hTy with hVal | hD
  · left
    refine ⟨hVal, ?_⟩
    rintro ⟨⟨B, E, R, hRed, hEq⟩⟩
    exact not_val_fill E (hEq ▸ hVal) hRed
  · right
    rcases hD with ⟨d⟩
    refine ⟨fun hVal => not_val_fill d.ctx (d.eq ▸ hVal) d.isRedex, d, d.isRedex.stage_form, ?_⟩
    intro d'
    exact decomp_unique d' d

/-! ### Theorem 6: Progress -/

/-- **Theorem 6 (Progress)**:
    If `Γ` has no variable declared at stage `ε` and `Γ; Δ ⊢^A M : τ`, then
    either `M ∈ V^A` or there exists `M'` such that `M ⟶_s M'`. -/
theorem progress {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (hNoZero : NoStageZero Γ) (hTy : Typing Γ Δ A M τ) :
    Val A M ∨ ∃ M', StagedStep A M M' := by
  rcases decomposition_exists hNoZero hTy with hVal | ⟨⟨B, E, R, hRed, hEq⟩⟩
  · exact Or.inl hVal
  · right
    subst hEq
    cases hRed with
    | beta τ Body v hv => exact ⟨E.fill (Body.subst0 v), .beta E τ Body v hv⟩
    | beta_tlam v hv C => exact ⟨E.fill (v.tsubst0 C), .beta_tlam E v hv C⟩
    | esc_brk α v hv => exact ⟨E.fill v, .esc_brk α E v hv⟩

/-! ### Theorem 7: Type-Safe Residualization -/

/-- Context stage-dropping `Γ^{-α} = { x : τ@B | x : τ@αB ∈ Γ }` (Section 4.1). -/
def Ctx.dropStage (α : Nat) (Γ : Ctx) : Ctx :=
  fun x => match Γ x with
    | some (τ, β :: B) => if β == α then some (τ, B) else none
    | _ => none

theorem Ctx.dropStage_extend (α : Nat) (Γ : Ctx) (τ : Ty) (A : Trans) :
    (Γ.extend τ (α :: A)).dropStage α = (Γ.dropStage α).extend τ A := by
  funext x
  cases x with
  | zero => simp [Ctx.dropStage, Ctx.extend]
  | succ x => rfl

theorem Ctx.dropStage_shiftT (α : Nat) (Γ : Ctx) :
    Γ.shiftT.dropStage (α + 1) = (Γ.dropStage α).shiftT := by
  funext x
  simp only [Ctx.dropStage, Ctx.shiftT, Ctx.tren]
  cases Γ x with
  | none => rfl
  | some p =>
    rcases p with ⟨τ, B⟩
    cases B with
    | nil => rfl
    | cons β B' =>
      by_cases h : β = α
      · subst h; simp
      · simp [h]

/-- Generalized stage-dropping lemma: a value `N ∈ V^{αA}` typed at stage `αA`
    under `α ∉ Δ` is also well-typed at stage `A` under `Γ^{-α}`. -/
theorem typing_dropStage {Γ : Ctx} {Δ : TCtx} {α : Nat} {A : Trans} {N : Term} {τ : Ty}
    (hTy : Typing Γ Δ (α :: A) N τ)
    (hVal : Val (α :: A) N)
    (hNotIn : ¬ Δ α) :
    Typing (Γ.dropStage α) Δ A N τ := by
  generalize hSt : α :: A = S at hTy hVal
  induction hTy generalizing α A with
  | var hx =>
    subst hSt
    apply Typing.var
    simp [Ctx.dropStage, hx]
  | abs _ ih =>
    subst hSt
    cases hVal with
    | lam _ _ hBody =>
      apply Typing.abs
      rw [← Ctx.dropStage_extend]
      exact ih hNotIn rfl hBody
  | app _ _ ih1 ih2 =>
    subst hSt
    cases hVal with
    | app _ hM hN =>
      exact .app (ih1 hNotIn rfl hM) (ih2 hNotIn rfl hN)
  | brk _ ih =>
    subst hSt
    cases hVal with
    | brk β hM =>
      exact .brk (ih hNotIn rfl hM)
  | @esc Γ Δ A' β M τ _ ih =>
    cases A' with
    | nil =>
      cases hVal with
      | esc _ hEq hA' _ =>
        have ⟨hNil, _⟩ := append_singleton_inj (A₁ := []) hEq
        exact False.elim (hA' hNil.symm)
    | cons γ A'' =>
      simp only [List.cons_append, List.cons.injEq] at hSt
      rcases hSt with ⟨rfl, rfl⟩
      cases hVal with
      | esc _ hEq _ hM =>
        have ⟨hEqA', _⟩ := append_singleton_inj hEq
        subst hEqA'
        exact .esc (ih hNotIn rfl hM)
  | gen _ ih =>
    subst hSt
    cases hVal with
    | tlam hM =>
      apply Typing.gen
      rw [← Ctx.dropStage_shiftT]
      exact ih hNotIn rfl hM
  | ins _ ih =>
    subst hSt
    cases hVal with
    | tapp _ _ hM => exact .ins (ih hNotIn rfl hM)
  | genE _ ih =>
    subst hSt
    cases hVal with
    | tlam hM =>
      apply Typing.genE
      rw [← Ctx.dropStage_shiftT]
      exact ih hNotIn rfl hM
  | insE _ hB ih =>
    subst hSt
    cases hVal with
    | tapp _ _ hM => exact .insE (ih hNotIn rfl hM) hB
  | @csp Γ Δ A' β M τ _ hβ ih =>
    cases A' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hSt
      rcases hSt with ⟨rfl, rfl⟩
      exact False.elim (hNotIn hβ)
    | cons γ A'' =>
      simp only [List.cons_append, List.cons.injEq] at hSt
      rcases hSt with ⟨rfl, rfl⟩
      cases hVal with
      | csp _ hEq hM =>
        have ⟨hEqA', _⟩ := append_singleton_inj hEq
        subst hEqA'
        exact .csp (ih hNotIn rfl hM) hβ
  | sub _ hsub ih =>
    exact .sub (ih hNotIn hSt hVal) hsub

/-- **Theorem 7 (Type-Safe Residualization)**:
    If `Γ` has no variable declared at stage `ε` and `Γ; ∅ ⊢^ε M : ▷_α τ`, then there
    exists a code value `v^ε = ▶_α N ∈ V^ε` (with `N ∈ V^α`) such that `M ⟶_s* ▶_α N`
    and `Γ^{-α}; ∅ ⊢^ε N : τ` is derivable. -/
theorem type_safe_residualization {Γ : Ctx} {α : Nat} {M : Term} {τ : Ty}
    (hNoZero : NoStageZero Γ)
    (hTy : Typing Γ TCtx.empty [] M (.code α τ)) :
    ∃ N, Val [α] N ∧ Val [] (.brk α N) ∧
      StagedSteps [] M (.brk α N) ∧
      Typing (Γ.dropStage α) TCtx.empty [] N τ := by
  have hSN : SN M := strong_normalization hTy
  induction hSN with
  | intro M _ ih =>
    rcases progress hNoZero hTy with hVal | ⟨M', hStep⟩
    · rcases canonical_code hVal hTy with ⟨N, hValN, rfl⟩
      rcases hTy.inv_brk with ⟨σ, hSub, hN⟩
      rcases hSub.inv_code with ⟨_, hSub'⟩
      have hN' : Typing Γ TCtx.empty [α] N τ := hN.sub hSub'
      have hDrop : Typing (Γ.dropStage α) TCtx.empty [] N τ :=
        typing_dropStage hN' hValN (fun h => h)
      exact ⟨N, hValN, .brk α hValN, .refl (.brk α N), hDrop⟩
    · have hStepFull : Step M M' := stagedStep_to_step hStep
      have hTy' : Typing Γ TCtx.empty [] M' (.code α τ) := subject_reduction hTy hStepFull
      rcases ih M' hStepFull hTy' with ⟨N, hValN, hValBrk, hSteps', hDrop⟩
      exact ⟨N, hValN, hValBrk, .head hStep hSteps', hDrop⟩

end LambdaCSP
