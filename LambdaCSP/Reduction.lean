/-
  Full nondeterministic reduction and Theorem 1 (Subject Reduction) for λ▷%
  (Section 3.2 and Section 3.4, Definition 1, Theorem 1).
-/
import LambdaCSP.Typing

namespace LambdaCSP

/-! ### Full Reduction (Definition 1) -/

/-- One-step full reduction `M ⟶ M'` (Definition 1). -/
inductive Step : Term → Term → Prop where
  | beta (τ : Ty) (M N : Term) :
      Step (.app (.lam τ M) N) (M.subst0 N)
  | esc_brk (α : Nat) (M : Term) :
      Step (.esc α (.brk α M)) M
  | beta_tlam (M : Term) (A : Trans) :
      Step (.tapp (.tlam M) A) (M.tsubst0 A)
  | lam (τ : Ty) {M M' : Term} :
      Step M M' → Step (.lam τ M) (.lam τ M')
  | appL {M M' : Term} (N : Term) :
      Step M M' → Step (.app M N) (.app M' N)
  | appR (M : Term) {N N' : Term} :
      Step N N' → Step (.app M N) (.app M N')
  | brk (α : Nat) {M M' : Term} :
      Step M M' → Step (.brk α M) (.brk α M')
  | esc (α : Nat) {M M' : Term} :
      Step M M' → Step (.esc α M) (.esc α M')
  | tlam {M M' : Term} :
      Step M M' → Step (.tlam M) (.tlam M')
  | tapp {M M' : Term} (A : Trans) :
      Step M M' → Step (.tapp M A) (.tapp M' A)
  | csp (α : Nat) {M M' : Term} :
      Step M M' → Step (.csp α M) (.csp α M')

/-- Reflexive-transitive closure `M ⟶* M'` of full reduction. -/
inductive Steps : Term → Term → Prop where
  | refl (M : Term) : Steps M M
  | head {M₁ M₂ M₃ : Term} : Step M₁ M₂ → Steps M₂ M₃ → Steps M₁ M₃

theorem Steps.single {M M' : Term} (h : Step M M') : Steps M M' :=
  .head h (.refl M')

theorem Steps.trans {M₁ M₂ M₃ : Term} (h₁ : Steps M₁ M₂) (h₂ : Steps M₂ M₃) :
    Steps M₁ M₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | head hs _ ih => exact .head hs (ih h₂)

theorem Steps.tail {M₁ M₂ M₃ : Term} (h₁ : Steps M₁ M₂) (h₂ : Step M₂ M₃) :
    Steps M₁ M₃ :=
  h₁.trans (.single h₂)

/-! ### Congruence lemmas for `Step` and `Steps` -/

theorem Step.mkBrk (A : Trans) {M M' : Term} (h : Step M M') :
    Step (mkBrk A M) (mkBrk A M') := by
  induction A with
  | nil => exact h
  | cons α A ih => exact .brk α ih

theorem Step.mkEsc (A : Trans) {M M' : Term} (h : Step M M') :
    Step (mkEsc A M) (mkEsc A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.esc α h)

theorem Step.mkCsp (A : Trans) {M M' : Term} (h : Step M M') :
    Step (mkCsp A M) (mkCsp A M') := by
  induction A generalizing M M' with
  | nil => exact h
  | cons α A ih => exact ih (.csp α h)

theorem Steps.lam (τ : Ty) {M M' : Term} (h : Steps M M') :
    Steps (.lam τ M) (.lam τ M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.lam τ hs) ih

theorem Steps.appL {M M' : Term} (N : Term) (h : Steps M M') :
    Steps (.app M N) (.app M' N) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appL N hs) ih

theorem Steps.appR (M : Term) {N N' : Term} (h : Steps N N') :
    Steps (.app M N) (.app M N') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appR M hs) ih

theorem Steps.app {M M' N N' : Term} (hM : Steps M M') (hN : Steps N N') :
    Steps (.app M N) (.app M' N') :=
  (hM.appL N).trans (hN.appR M')

theorem Steps.brk (α : Nat) {M M' : Term} (h : Steps M M') :
    Steps (.brk α M) (.brk α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.brk α hs) ih

theorem Steps.esc (α : Nat) {M M' : Term} (h : Steps M M') :
    Steps (.esc α M) (.esc α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.esc α hs) ih

theorem Steps.tlam {M M' : Term} (h : Steps M M') :
    Steps (.tlam M) (.tlam M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tlam hs) ih

theorem Steps.tapp {M M' : Term} (A : Trans) (h : Steps M M') :
    Steps (.tapp M A) (.tapp M' A) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tapp A hs) ih

theorem Steps.csp (α : Nat) {M M' : Term} (h : Steps M M') :
    Steps (.csp α M) (.csp α M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.csp α hs) ih

theorem Steps.mkBrk (A : Trans) {M M' : Term} (h : Steps M M') :
    Steps (mkBrk A M) (mkBrk A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.mkBrk A) ih

theorem Steps.mkEsc (A : Trans) {M M' : Term} (h : Steps M M') :
    Steps (mkEsc A M) (mkEsc A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.mkEsc A) ih

theorem Steps.mkCsp (A : Trans) {M M' : Term} (h : Steps M M') :
    Steps (mkCsp A M) (mkCsp A M') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (hs.mkCsp A) ih

/-- Iterated escape-bracket cancellation: `◀_A ▶_A M ⟶* M`. -/
theorem Steps.mkEsc_mkBrk (A : Trans) (M : Term) :
    Steps (LambdaCSP.mkEsc A (LambdaCSP.mkBrk A M)) M := by
  induction A with
  | nil => exact .refl M
  | cons α A ih =>
    simp only [mkEsc_cons, mkBrk_cons]
    exact .head (Step.mkEsc A (.esc_brk α (LambdaCSP.mkBrk A M))) ih

/-! ### Theorem 1: Subject Reduction -/

/-- **Theorem 1 (Subject Reduction)**:
    If `Γ; Δ ⊢^A M : τ` and `M ⟶ M'`, then `Γ; Δ ⊢^A M' : τ`. -/
theorem subject_reduction {Γ : Ctx} {Δ : TCtx} {A : Trans} {M M' : Term} {τ : Ty}
    (hTy : Typing Γ Δ A M τ) (hStep : Step M M') :
    Typing Γ Δ A M' τ := by
  induction hStep generalizing Γ Δ A τ with
  | beta τ₁ M N =>
    rcases hTy.inv_app with ⟨σ₁, σ₂, hsub, hLam, hN⟩
    rcases hLam.inv_lam with ⟨τ₂, hArr, hBody⟩
    rcases hArr.inv_arr with ⟨hArg, hRet⟩
    exact (hBody.subst0 (hN.sub hArg)).sub (hRet.trans hsub)
  | esc_brk α M =>
    rcases hTy.inv_esc with ⟨A', σ, rfl, hsub, hBrk⟩
    rcases hBrk.inv_brk with ⟨σ', hCode, hM⟩
    rcases hCode.inv_code with ⟨_, hSub'⟩
    exact hM.sub (hSub'.trans hsub)
  | beta_tlam M B =>
    rcases hTy.inv_tapp with ⟨σ, hsub, hTlam⟩ | ⟨σ, hsub, hTlam, hB⟩
    · rcases hTlam.inv_tlam with ⟨σ', hAll, hM⟩ | ⟨σ', hAllE, _⟩
      · exact (hM.tsubst0_gen (B := B)).sub ((hAll.inv_all_all.tsubst0 B).trans hsub)
      · exact False.elim hAllE.not_allE_all
    · rcases hTlam.inv_tlam with ⟨σ', hAll, hM⟩ | ⟨σ', hAllE, hM⟩
      · exact (hM.tsubst0_gen (B := B)).sub ((hAll.inv_all_allE.tsubst0 B).trans hsub)
      · exact (hM.tsubst0_genE hB).sub ((hAllE.inv_allE_allE.tsubst0 B).trans hsub)
  | lam τ₁ _ ih =>
    rcases hTy.inv_lam with ⟨τ₂, hsub, hBody⟩
    exact (Typing.abs (ih hBody)).sub hsub
  | appL N _ ih =>
    rcases hTy.inv_app with ⟨σ₁, σ₂, hsub, hM, hN⟩
    exact (Typing.app (ih hM) hN).sub hsub
  | appR M _ ih =>
    rcases hTy.inv_app with ⟨σ₁, σ₂, hsub, hM, hN⟩
    exact (Typing.app hM (ih hN)).sub hsub
  | brk α _ ih =>
    rcases hTy.inv_brk with ⟨σ, hsub, hM⟩
    exact (Typing.brk (ih hM)).sub hsub
  | esc α _ ih =>
    rcases hTy.inv_esc with ⟨A', σ, rfl, hsub, hM⟩
    exact (Typing.esc (ih hM)).sub hsub
  | tlam _ ih =>
    rcases hTy.inv_tlam with ⟨σ, hsub, hM⟩ | ⟨σ, hsub, hM⟩
    · exact (Typing.gen (ih hM)).sub hsub
    · exact (Typing.genE (ih hM)).sub hsub
  | tapp B _ ih =>
    rcases hTy.inv_tapp with ⟨σ, hsub, hM⟩ | ⟨σ, hsub, hM, hB⟩
    · exact (Typing.ins (ih hM)).sub hsub
    · exact (Typing.insE (ih hM) hB).sub hsub
  | csp α _ ih =>
    rcases hTy.inv_csp with ⟨A', σ, rfl, hα, hsub, hM⟩
    exact (Typing.csp (ih hM) hα).sub hsub

/-- Multi-step Subject Reduction: if `Γ; Δ ⊢^A M : τ` and `M ⟶* M'`, then `Γ; Δ ⊢^A M' : τ`. -/
theorem subject_reduction_steps {Γ : Ctx} {Δ : TCtx} {A : Trans} {M M' : Term} {τ : Ty}
    (hTy : Typing Γ Δ A M τ) (hSteps : Steps M M') :
    Typing Γ Δ A M' τ := by
  induction hSteps with
  | refl _ => exact hTy
  | head hs _ ih => exact ih (subject_reduction hTy hs)

end LambdaCSP
