/-
  Theorem 2 (Strong Normalization) for full reduction of λ▷% (Section 3.4).

  Proof strategy (following the paper):
  1. Self-contained Simply Typed Lambda Calculus (STLC) with de Bruijn indices and
     strong normalization proved via Tait's reducibility candidates (`Red`).
  2. Erasure translation `eraseTy : Ty → STy`, `erase : Term → STerm` that strips all
     staging annotations (`▷`, `∀`, `∀ε`, `▶`, `◀`, `Λ`, `M A`, `%`), preserving typing
     and mapping `β`-steps to one-step STLC reduction while leaving `β_Λ` and `◀ ▶`
     invariant under erasure.
  3. Termination of non-`β` steps (`β_Λ`, `◀ ▶`) by the lexicographic measure
     `(numTApp M, termSize M)`, since transition substitution preserves `numTApp`.
  4. Nested well-founded induction on `(SSN (erase M), numTApp M, termSize M)` yields
     constructive `SN M` (`Acc (fun M' M => Step M M') M`), and consequently the absence
     of any infinite reduction sequence (`strong_normalization_no_inf`).
-/
import LambdaCSP.Reduction

namespace LambdaCSP

/-! ### Part 1: Self-contained STLC and Strong Normalization (Tait's Reducibility) -/

/-- Simple types (target of stage erasure). -/
private inductive STy where
  | base (b : Nat)
  | arr  (τ σ : STy)
  deriving DecidableEq, Repr

/-- Curry-style STLC terms with de Bruijn indices. -/
private inductive STerm where
  | var (x : Nat)
  | lam (M : STerm)
  | app (M N : STerm)
  deriving DecidableEq, Repr

private def STerm.ren (ξ : Nat → Nat) : STerm → STerm
  | .var x => .var (ξ x)
  | .lam M => .lam (M.ren (upRen ξ))
  | .app M N => .app (M.ren ξ) (N.ren ξ)

private def sUpSubst (σ : Nat → STerm) : Nat → STerm
  | 0 => .var 0
  | x + 1 => (σ x).ren (· + 1)

private def STerm.subst (σ : Nat → STerm) : STerm → STerm
  | .var x => σ x
  | .lam M => .lam (M.subst (sUpSubst σ))
  | .app M N => .app (M.subst σ) (N.subst σ)

private def sSingleSubst (N : STerm) : Nat → STerm
  | 0 => N
  | x + 1 => .var x

private abbrev STerm.subst0 (M N : STerm) : STerm := M.subst (sSingleSubst N)

private theorem STerm.ren_id (M : STerm) : M.ren id = M := by
  induction M with
  | var _ => rfl
  | lam _ ih => simp [STerm.ren, upRen_id, ih]
  | app _ _ ih1 ih2 => simp [STerm.ren, ih1, ih2]

private theorem STerm.ren_comp (M : STerm) (ξ₁ ξ₂ : Nat → Nat) :
    (M.ren ξ₁).ren ξ₂ = M.ren (ξ₂ ∘ ξ₁) := by
  induction M generalizing ξ₁ ξ₂ with
  | var _ => rfl
  | lam _ ih => simp [STerm.ren, upRen_comp, ih]
  | app _ _ ih1 ih2 => simp [STerm.ren, ih1, ih2]

private theorem STerm.ren_eq_subst (M : STerm) (ξ : Nat → Nat) :
    M.ren ξ = M.subst (fun x => .var (ξ x)) := by
  induction M generalizing ξ with
  | var _ => rfl
  | lam _ ih =>
    simp only [STerm.ren, STerm.subst, ih]
    congr 2; funext x; cases x <;> rfl
  | app _ _ ih1 ih2 => simp [STerm.ren, STerm.subst, ih1, ih2]

private theorem STerm.subst_id (M : STerm) : M.subst STerm.var = M := by
  change M.subst (fun x => .var (id x)) = M
  rw [← STerm.ren_eq_subst, STerm.ren_id]

private theorem STerm.ren_subst (M : STerm) (σ : Nat → STerm) (ξ : Nat → Nat) :
    (M.subst σ).ren ξ = M.subst (fun x => (σ x).ren ξ) := by
  induction M generalizing σ ξ with
  | var _ => rfl
  | lam _ ih =>
    simp only [STerm.ren, STerm.subst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [sUpSubst, STerm.ren_comp]; rfl
  | app _ _ ih1 ih2 => simp [STerm.ren, STerm.subst, ih1, ih2]

private theorem STerm.subst_ren (M : STerm) (ξ : Nat → Nat) (σ : Nat → STerm) :
    (M.ren ξ).subst σ = M.subst (fun x => σ (ξ x)) := by
  induction M generalizing ξ σ with
  | var _ => rfl
  | lam _ ih =>
    simp only [STerm.ren, STerm.subst, ih]
    congr 2; funext x; cases x <;> rfl
  | app _ _ ih1 ih2 => simp [STerm.ren, STerm.subst, ih1, ih2]

private theorem STerm.subst_comp (M : STerm) (σ₁ σ₂ : Nat → STerm) :
    (M.subst σ₁).subst σ₂ = M.subst (fun x => (σ₁ x).subst σ₂) := by
  induction M generalizing σ₁ σ₂ with
  | var _ => rfl
  | lam _ ih =>
    simp only [STerm.subst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [sUpSubst, STerm.subst_ren, STerm.ren_subst]
  | app _ _ ih1 ih2 => simp [STerm.subst, ih1, ih2]

private theorem STerm.subst_subst0 (M N : STerm) (σ : Nat → STerm) :
    (M.subst0 N).subst σ = (M.subst (sUpSubst σ)).subst0 (N.subst σ) := by
  simp only [STerm.subst0, STerm.subst_comp]
  congr 1; funext x
  cases x with
  | zero => rfl
  | succ x => simp [sSingleSubst, sUpSubst, STerm.subst_ren, STerm.subst_id, STerm.subst]

private theorem STerm.subst_upSubst_subst0 (M u : STerm) (ρ : Nat → STerm) :
    (M.subst (sUpSubst ρ)).subst0 u =
      M.subst (fun | 0 => u | x + 1 => ρ x) := by
  rw [STerm.subst0, STerm.subst_comp]
  congr 1; funext x
  cases x with
  | zero => rfl
  | succ x => simp [sUpSubst, STerm.subst_ren, sSingleSubst, STerm.subst_id]

/-- Full β-reduction in STLC. -/
private inductive SStep : STerm → STerm → Prop where
  | beta (M N : STerm) : SStep (.app (.lam M) N) (M.subst0 N)
  | lam {M M' : STerm} : SStep M M' → SStep (.lam M) (.lam M')
  | appL {M M' : STerm} (N : STerm) : SStep M M' → SStep (.app M N) (.app M' N)
  | appR (M : STerm) {N N' : STerm} : SStep N N' → SStep (.app M N) (.app M N')

private theorem SStep.subst_left (σ : Nat → STerm) {M M' : STerm} (h : SStep M M') :
    SStep (M.subst σ) (M'.subst σ) := by
  induction h generalizing σ with
  | beta M N =>
    rw [STerm.subst_subst0]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (sUpSubst σ))
  | appL N _ ih => exact .appL (N.subst σ) (ih σ)
  | appR M _ ih => exact .appR (M.subst σ) (ih σ)

private abbrev SSN (e : STerm) : Prop := Acc (fun e' e => SStep e e') e

private theorem ssn_of_subst (σ : Nat → STerm) {e : STerm} (h : SSN (e.subst σ)) : SSN e := by
  generalize he : e.subst σ = t at h
  induction h generalizing e with
  | intro _ _ ih =>
    subst he
    refine Acc.intro e fun e' hStep => ?_
    exact ih (e'.subst σ) (hStep.subst_left σ) rfl

private theorem ssn_of_appL {e u : STerm} (h : SSN (.app e u)) : SSN e := by
  generalize he : STerm.app e u = t at h
  induction h generalizing e u with
  | intro _ _ ih =>
    subst he
    refine Acc.intro e fun e' hStep => ?_
    exact ih (.app e' u) (.appL u hStep) rfl

/-- Functional STLC typing context. -/
private abbrev SCtx := Nat → Option STy

private def SCtx.extend (Γ : SCtx) (τ : STy) : SCtx
  | 0 => some τ
  | x + 1 => Γ x

private inductive STyping : SCtx → STerm → STy → Prop where
  | var {Γ : SCtx} {x : Nat} {τ : STy} :
      Γ x = some τ → STyping Γ (.var x) τ
  | lam {Γ : SCtx} {M : STerm} {τ σ : STy} :
      STyping (Γ.extend τ) M σ → STyping Γ (.lam M) (.arr τ σ)
  | app {Γ : SCtx} {M N : STerm} {τ σ : STy} :
      STyping Γ M (.arr τ σ) → STyping Γ N τ → STyping Γ (.app M N) σ

/-- Neutral STLC terms (non-abstractions, i.e., variables and applications). -/
private def Neutral : STerm → Prop
  | .lam _ => False
  | _ => True

/-- Tait's reducibility predicate. -/
private def Red : STy → STerm → Prop
  | .base _, e => SSN e
  | .arr τ σ, e => ∀ u, Red τ u → Red σ (.app e u)

/-- Simultaneous CR1, CR2, CR3 for Tait's reducibility predicate. -/
private theorem red_cr (τ : STy) :
    (∀ e, Red τ e → SSN e) ∧
    (∀ e e', Red τ e → SStep e e' → Red τ e') ∧
    (∀ e, Neutral e → (∀ e', SStep e e' → Red τ e') → Red τ e) := by
  induction τ with
  | base b =>
    refine ⟨fun _ h => h, ?_, ?_⟩
    · intro e e' h hStep
      exact h.inv hStep
    · intro e _ h
      exact Acc.intro e h
  | arr τ σ ihτ ihσ =>
    rcases ihτ with ⟨cr1τ, cr2τ, cr3τ⟩
    rcases ihσ with ⟨cr1σ, cr2σ, cr3σ⟩
    have hVar : Red τ (.var 0) := cr3τ (.var 0) trivial (fun _ h => by cases h)
    refine ⟨?_, ?_, ?_⟩
    · -- CR1
      intro e he
      exact ssn_of_appL (cr1σ (.app e (.var 0)) (he (.var 0) hVar))
    · -- CR2
      intro e e' he hStep u hu
      exact cr2σ (.app e u) (.app e' u) (he u hu) (.appL u hStep)
    · -- CR3
      intro e hNeut hSteps u hu
      have hSNu : SSN u := cr1τ u hu
      induction hSNu with
      | intro u _ ihu =>
        apply cr3σ (.app e u) trivial
        intro t hStep
        cases hStep with
        | beta _ _ => cases hNeut
        | appL _ hStepE => exact hSteps _ hStepE u hu
        | appR _ hStepU => exact ihu _ hStepU (cr2τ _ _ hu hStepU)

private theorem red_cr1 {τ : STy} {e : STerm} (h : Red τ e) : SSN e :=
  (red_cr τ).1 e h

private theorem red_cr2 {τ : STy} {e e' : STerm} (h : Red τ e) (hStep : SStep e e') :
    Red τ e' :=
  (red_cr τ).2.1 e e' h hStep

private theorem red_cr3 {τ : STy} {e : STerm} (hNeut : Neutral e)
    (h : ∀ e', SStep e e' → Red τ e') : Red τ e :=
  (red_cr τ).2.2 e hNeut h

private theorem red_var (τ : STy) (x : Nat) : Red τ (.var x) :=
  red_cr3 trivial (fun _ h => by cases h)

private theorem red_lam {τ σ : STy} {M : STerm}
    (hSNM : SSN M) (hBody : ∀ u, Red τ u → Red σ (M.subst0 u)) :
    Red (.arr τ σ) (.lam M) := by
  intro u hu
  have hSNu : SSN u := red_cr1 hu
  induction hSNM generalizing u with
  | intro M _ ihM =>
    induction hSNu with
    | intro u _ ihu =>
      apply red_cr3 (e := .app (.lam M) u) trivial
      intro t hStep
      cases hStep with
      | beta _ _ => exact hBody u hu
      | appL _ hLam =>
        cases hLam with
        | lam hStepM =>
          apply ihM _ hStepM
          · intro w hw
            exact red_cr2 (hBody w hw) (hStepM.subst_left (sSingleSubst w))
          · exact hu
          · exact Acc.intro u (fun u' h' => (red_cr1 hu).inv h')
      | appR _ hStepU =>
        exact ihu _ hStepU (red_cr2 hu hStepU)

/-- Fundamental Lemma of Tait's reducibility for STLC. -/
private theorem stlc_fundamental {Γ : SCtx} {e : STerm} {τ : STy}
    (hTy : STyping Γ e τ) {ρ : Nat → STerm}
    (hρ : ∀ x σ, Γ x = some σ → Red σ (ρ x)) :
    Red τ (e.subst ρ) := by
  induction hTy generalizing ρ with
  | var hx => exact hρ _ _ hx
  | @lam Γ M τ₁ τ₂ _ ih =>
    have hSub : ∀ u, Red τ₁ u → Red τ₂ ((M.subst (sUpSubst ρ)).subst0 u) := by
      intro u hu
      rw [STerm.subst_upSubst_subst0]
      apply ih
      intro x σ hx
      cases x with
      | zero =>
        simp only [SCtx.extend, Option.some.injEq] at hx
        subst hx; exact hu
      | succ x => exact hρ x σ hx
    have hSNBody : SSN (M.subst (sUpSubst ρ)) :=
      ssn_of_subst (sSingleSubst (.var 0)) (red_cr1 (hSub (.var 0) (red_var τ₁ 0)))
    exact red_lam hSNBody hSub
  | app _ _ ih1 ih2 =>
    exact ih1 hρ _ (ih2 hρ)

private theorem stlc_sn {Γ : SCtx} {e : STerm} {τ : STy} (hTy : STyping Γ e τ) : SSN e := by
  have h := stlc_fundamental hTy (ρ := STerm.var) (fun x σ _ => red_var σ x)
  rw [STerm.subst_id] at h
  exact red_cr1 h

/-! ### Part 2: Erasure translation from λ▷% to STLC -/

/-- Erase all staging modalities from a λ▷% type. -/
private def eraseTy : Ty → STy
  | .base b => .base b
  | .arr τ σ => .arr (eraseTy τ) (eraseTy σ)
  | .code _ τ => eraseTy τ
  | .all τ => eraseTy τ
  | .allE τ => eraseTy τ

/-- Erase all staging constructs from a λ▷% term. -/
private def erase : Term → STerm
  | .var x => .var x
  | .lam _ M => .lam (erase M)
  | .app M N => .app (erase M) (erase N)
  | .brk _ M => erase M
  | .esc _ M => erase M
  | .tlam M => erase M
  | .tapp M _ => erase M
  | .csp _ M => erase M

private def eraseCtx (Γ : Ctx) : SCtx :=
  fun x => (Γ x).map (fun p => eraseTy p.1)

private theorem eraseTy_mkCode (A : Trans) (τ : Ty) : eraseTy (mkCode A τ) = eraseTy τ := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact ih

private theorem eraseTy_tren (ξ : Nat → Nat) (τ : Ty) : eraseTy (τ.tren ξ) = eraseTy τ := by
  induction τ generalizing ξ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, eraseTy, ih1, ih2]
  | code _ _ ih => simp [Ty.tren, eraseTy, ih]
  | all _ ih => simp [Ty.tren, eraseTy, ih]
  | allE _ ih => simp [Ty.tren, eraseTy, ih]

private theorem eraseTy_tsubst (θ : Nat → Trans) (τ : Ty) : eraseTy (τ.tsubst θ) = eraseTy τ := by
  induction τ generalizing θ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tsubst, eraseTy, ih1, ih2]
  | code α _ ih => simp [Ty.tsubst, eraseTy, eraseTy_mkCode, ih]
  | all _ ih => simp [Ty.tsubst, eraseTy, ih]
  | allE _ ih => simp [Ty.tsubst, eraseTy, ih]

private theorem subty_eraseTy {τ σ : Ty} (h : Subty τ σ) : eraseTy τ = eraseTy σ := by
  induction h with
  | all_to_allE _ => rfl
  | refl _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | arr _ _ ih1 ih2 => simp [eraseTy, ih1, ih2]
  | code _ _ ih => exact ih
  | all _ ih => exact ih
  | allE _ ih => exact ih

private theorem erase_mkBrk (A : Trans) (M : Term) : erase (mkBrk A M) = erase M := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact ih

private theorem erase_mkEsc (A : Trans) (M : Term) : erase (mkEsc A M) = erase M := by
  induction A generalizing M with
  | nil => rfl
  | cons _ A ih => exact ih _

private theorem erase_mkCsp (A : Trans) (M : Term) : erase (mkCsp A M) = erase M := by
  induction A generalizing M with
  | nil => rfl
  | cons _ A ih => exact ih _

private theorem erase_tren (ξ : Nat → Nat) (M : Term) : erase (M.tren ξ) = erase M := by
  induction M generalizing ξ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, erase, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, erase, ih1, ih2]
  | brk _ _ ih => exact ih ξ
  | esc _ _ ih => exact ih ξ
  | tlam _ ih => exact ih (upRen ξ)
  | tapp _ _ ih => exact ih ξ
  | csp _ _ ih => exact ih ξ

private theorem erase_tsubst (θ : Nat → Trans) (M : Term) : erase (M.tsubst θ) = erase M := by
  induction M generalizing θ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tsubst, erase, ih]
  | app _ _ ih1 ih2 => simp [Term.tsubst, erase, ih1, ih2]
  | brk α _ ih => simp [Term.tsubst, erase, erase_mkBrk, ih]
  | esc α _ ih => simp [Term.tsubst, erase, erase_mkEsc, ih]
  | tlam _ ih => exact ih (upTSubst θ)
  | tapp _ _ ih => exact ih θ
  | csp α _ ih => simp [Term.tsubst, erase, erase_mkCsp, ih]

private theorem erase_ren (ξ : Nat → Nat) (M : Term) : erase (M.ren ξ) = (erase M).ren ξ := by
  induction M generalizing ξ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.ren, STerm.ren, erase, ih]
  | app _ _ ih1 ih2 => simp [Term.ren, STerm.ren, erase, ih1, ih2]
  | brk _ _ ih => exact ih ξ
  | esc _ _ ih => exact ih ξ
  | tlam _ ih => exact ih ξ
  | tapp _ _ ih => exact ih ξ
  | csp _ _ ih => exact ih ξ

private theorem erase_subst (σ : Nat → Term) (M : Term) :
    erase (M.subst σ) = (erase M).subst (fun x => erase (σ x)) := by
  induction M generalizing σ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.subst, STerm.subst, erase, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [upSubst, sUpSubst, erase_ren]
  | app _ _ ih1 ih2 => simp [Term.subst, STerm.subst, erase, ih1, ih2]
  | brk _ _ ih => exact ih σ
  | esc _ _ ih => exact ih σ
  | tlam _ ih =>
    simp only [Term.subst, erase, ih]
    congr 1; funext x
    exact erase_tren (· + 1) (σ x)
  | tapp _ _ ih => exact ih σ
  | csp _ _ ih => exact ih σ

private theorem erase_subst0 (M N : Term) :
    erase (M.subst0 N) = (erase M).subst0 (erase N) := by
  rw [Term.subst0, STerm.subst0, erase_subst]
  congr 1; funext x; cases x <;> rfl

private theorem eraseCtx_extend (Γ : Ctx) (τ : Ty) (A : Trans) :
    eraseCtx (Γ.extend τ A) = (eraseCtx Γ).extend (eraseTy τ) := by
  funext x; cases x <;> rfl

private theorem eraseCtx_shiftT (Γ : Ctx) : eraseCtx Γ.shiftT = eraseCtx Γ := by
  funext x
  simp only [eraseCtx, Ctx.shiftT, Ctx.tren]
  cases Γ x with
  | none => rfl
  | some p => simp [eraseTy_tren]

/-- Stage erasure preserves typeability into STLC. -/
private theorem typing_erase {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A M τ) :
    STyping (eraseCtx Γ) (erase M) (eraseTy τ) := by
  induction h with
  | var hx => exact .var (by simp [eraseCtx, hx])
  | abs _ ih =>
    rw [eraseCtx_extend] at ih
    exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | brk _ ih => exact ih
  | esc _ ih => exact ih
  | gen _ ih => rw [eraseCtx_shiftT] at ih; exact ih
  | ins _ ih => rw [Ty.tsubst0, eraseTy_tsubst]; exact ih
  | genE _ ih => rw [eraseCtx_shiftT] at ih; exact ih
  | insE _ _ ih => rw [Ty.tsubst0, eraseTy_tsubst]; exact ih
  | csp _ _ ih => exact ih
  | sub _ hsub ih => rw [← subty_eraseTy hsub]; exact ih

/-! ### Part 3: Measure for non-β steps and Theorem 2 (Strong Normalization) -/

/-- Number of transition applications `M A` in a term (strictly decreases on `β_Λ`
    and is invariant under transition substitution). -/
private def numTApp : Term → Nat
  | .var _ => 0
  | .lam _ M => numTApp M
  | .app M N => numTApp M + numTApp N
  | .brk _ M => numTApp M
  | .esc _ M => numTApp M
  | .tlam M => numTApp M
  | .tapp M _ => numTApp M + 1
  | .csp _ M => numTApp M

/-- Syntactic size of a term (strictly decreases on `◀ ▶`). -/
private def termSize : Term → Nat
  | .var _ => 1
  | .lam _ M => termSize M + 1
  | .app M N => termSize M + termSize N + 1
  | .brk _ M => termSize M + 1
  | .esc _ M => termSize M + 1
  | .tlam M => termSize M + 1
  | .tapp M _ => termSize M + 1
  | .csp _ M => termSize M + 1

private theorem numTApp_mkBrk (A : Trans) (M : Term) : numTApp (mkBrk A M) = numTApp M := by
  induction A with
  | nil => rfl
  | cons _ A ih => exact ih

private theorem numTApp_mkEsc (A : Trans) (M : Term) : numTApp (mkEsc A M) = numTApp M := by
  induction A generalizing M with
  | nil => rfl
  | cons _ A ih => exact ih _

private theorem numTApp_mkCsp (A : Trans) (M : Term) : numTApp (mkCsp A M) = numTApp M := by
  induction A generalizing M with
  | nil => rfl
  | cons _ A ih => exact ih _

private theorem numTApp_tsubst (θ : Nat → Trans) (M : Term) :
    numTApp (M.tsubst θ) = numTApp M := by
  induction M generalizing θ with
  | var _ => rfl
  | lam _ _ ih => exact ih θ
  | app _ _ ih1 ih2 => simp [Term.tsubst, numTApp, ih1, ih2]
  | brk α _ ih => simp [Term.tsubst, numTApp, numTApp_mkBrk, ih]
  | esc α _ ih => simp [Term.tsubst, numTApp, numTApp_mkEsc, ih]
  | tlam _ ih => exact ih (upTSubst θ)
  | tapp _ _ ih => simp [Term.tsubst, numTApp, ih]
  | csp α _ ih => simp [Term.tsubst, numTApp, numTApp_mkCsp, ih]

/-- Every full reduction step either maps to a β-step in STLC, or preserves erasure while
    strictly decreasing `(numTApp M, termSize M)` lexicographically. -/
private theorem step_erase_or_measure {M M' : Term} (h : Step M M') :
    SStep (erase M) (erase M') ∨
    (erase M' = erase M ∧ numTApp M' < numTApp M) ∨
    (erase M' = erase M ∧ numTApp M' = numTApp M ∧ termSize M' < termSize M) := by
  induction h with
  | beta _ M N =>
    left
    rw [erase_subst0]
    exact .beta (erase M) (erase N)
  | esc_brk _ M =>
    right; right
    refine ⟨rfl, rfl, ?_⟩
    simp [termSize]; omega
  | beta_tlam M A =>
    right; left
    refine ⟨erase_tsubst _ M, ?_⟩
    simp [Term.tsubst0, numTApp, numTApp_tsubst]
  | lam _ _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl (.lam hS)
    · exact Or.inr (Or.inl ⟨by simp [erase, hE], hT⟩)
    · exact Or.inr (Or.inr ⟨by simp [erase, hE], hT, by simp [termSize]; omega⟩)
  | appL N _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl (.appL (erase N) hS)
    · exact Or.inr (Or.inl ⟨by simp [erase, hE], by simp [numTApp]; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [erase, hE], by simp [numTApp, hT], by simp [termSize]; omega⟩)
  | appR M _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl (.appR (erase M) hS)
    · exact Or.inr (Or.inl ⟨by simp [erase, hE], by simp [numTApp]; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [erase, hE], by simp [numTApp, hT], by simp [termSize]; omega⟩)
  | brk _ _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl hS
    · exact Or.inr (Or.inl ⟨hE, hT⟩)
    · exact Or.inr (Or.inr ⟨hE, hT, by simp [termSize]; omega⟩)
  | esc _ _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl hS
    · exact Or.inr (Or.inl ⟨hE, hT⟩)
    · exact Or.inr (Or.inr ⟨hE, hT, by simp [termSize]; omega⟩)
  | tlam _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl hS
    · exact Or.inr (Or.inl ⟨hE, hT⟩)
    · exact Or.inr (Or.inr ⟨hE, hT, by simp [termSize]; omega⟩)
  | tapp _ _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl hS
    · exact Or.inr (Or.inl ⟨hE, by simp [numTApp]; omega⟩)
    · exact Or.inr (Or.inr ⟨hE, by simp [numTApp, hT], by simp [termSize]; omega⟩)
  | csp _ _ ih =>
    rcases ih with hS | ⟨hE, hT⟩ | ⟨hE, hT, hSz⟩
    · exact Or.inl hS
    · exact Or.inr (Or.inl ⟨hE, hT⟩)
    · exact Or.inr (Or.inr ⟨hE, hT, by simp [termSize]; omega⟩)

/-- Strong normalization predicate for full reduction of λ▷%:
    every reduction sequence starting from `M` terminates. -/
def SN (M : Term) : Prop :=
  Acc (fun M' M => Step M M') M

/-- Lift STLC strong normalization of `erase M` back to λ▷% strong normalization of `M`. -/
private theorem sn_of_erase_sn {M : Term} (hSN : SSN (erase M)) : SN M := by
  generalize he : erase M = e at hSN
  induction hSN generalizing M with
  | intro e _ ihE =>
    -- Strong induction on `numTApp M`, then `termSize M`.
    have hLex : ∀ k s M, erase M = e → numTApp M = k → termSize M = s → SN M := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihK =>
        intro s
        induction s using Nat.strongRecOn with
        | ind s ihS =>
          intro M hErase hK hS
          refine Acc.intro M fun M' hStep => ?_
          rcases step_erase_or_measure hStep with hBeta | ⟨hEq, hLtK⟩ | ⟨hEq, hEqK, hLtS⟩
          · rw [hErase] at hBeta
            exact ihE (erase M') hBeta rfl
          · exact ihK (numTApp M') (hK ▸ hLtK) (termSize M') M' (hEq.trans hErase) rfl rfl
          · exact ihS (termSize M') (hS ▸ hLtS) M' (hEq.trans hErase) (hEqK.trans hK) rfl
    exact hLex (numTApp M) (termSize M) M he rfl rfl

/-- **Theorem 2 (Strong Normalization, constructive `Acc` form)**:
    Every well-typed term in λ▷% is strongly normalizing under full reduction. -/
theorem strong_normalization {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (hTy : Typing Γ Δ A M τ) :
    SN M :=
  sn_of_erase_sn (stlc_sn (typing_erase hTy))

/-- **Theorem 2 (Strong Normalization, paper formulation)**:
    If a term `M` is typeable, there is no infinite reduction sequence
    `M ⟶ M₁ ⟶ M₂ ⟶ ⋯` starting with `M`. -/
theorem strong_normalization_no_inf {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (hTy : Typing Γ Δ A M τ) :
    ¬ ∃ f : Nat → Term, f 0 = M ∧ ∀ n, Step (f n) (f (n + 1)) := by
  intro ⟨f, h0, hStep⟩
  have hAcc : SN M := strong_normalization hTy
  have hContra : ∀ {N}, SN N → ∀ k, f k = N → False := by
    intro N hSN
    induction hSN with
    | intro N _ ih =>
      intro k hk
      exact ih (f (k + 1)) (hk ▸ hStep k) (k + 1) rfl
  exact hContra hAcc 0 h0

end LambdaCSP
