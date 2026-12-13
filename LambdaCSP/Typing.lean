/-
  Subtyping, typing rules, inversion lemmas, and Lemma 1 (Substitution Lemma) for λ▷%
  (Section 3.3–3.4, Figs. 2–3).
-/
import LambdaCSP.Syntax

namespace LambdaCSP

/-! ### Subtyping (Fig. 2) -/

/-- Subtyping relation `τ <: σ` (Definition 2, Fig. 2). -/
inductive Subty : Ty → Ty → Prop where
  | all_to_allE (τ : Ty) : Subty (.all τ) (.allE τ)
  | refl (τ : Ty) : Subty τ τ
  | trans {τ σ ϕ : Ty} : Subty τ σ → Subty σ ϕ → Subty τ ϕ
  | arr {τ₁ σ₁ τ₂ σ₂ : Ty} : Subty τ₁ σ₁ → Subty σ₂ τ₂ → Subty (.arr σ₁ σ₂) (.arr τ₁ τ₂)
  | code (α : Nat) {τ σ : Ty} : Subty τ σ → Subty (.code α τ) (.code α σ)
  | all {τ σ : Ty} : Subty τ σ → Subty (.all τ) (.all σ)
  | allE {τ σ : Ty} : Subty τ σ → Subty (.allE τ) (.allE σ)

/-- Syntax-directed (algorithmic) subtyping without an explicit transitivity rule,
    used to derive clean inversion lemmas for `Subty`. -/
private inductive AlgSubty : Ty → Ty → Prop where
  | base (b : Nat) : AlgSubty (.base b) (.base b)
  | arr {τ₁ σ₁ τ₂ σ₂ : Ty} :
      AlgSubty τ₁ σ₁ → AlgSubty σ₂ τ₂ → AlgSubty (.arr σ₁ σ₂) (.arr τ₁ τ₂)
  | code (α : Nat) {τ σ : Ty} : AlgSubty τ σ → AlgSubty (.code α τ) (.code α σ)
  | all {τ σ : Ty} : AlgSubty τ σ → AlgSubty (.all τ) (.all σ)
  | allE {τ σ : Ty} : AlgSubty τ σ → AlgSubty (.allE τ) (.allE σ)
  | all_allE {τ σ : Ty} : AlgSubty τ σ → AlgSubty (.all τ) (.allE σ)

private theorem AlgSubty.refl (τ : Ty) : AlgSubty τ τ := by
  induction τ with
  | base b => exact .base b
  | arr _ _ ih1 ih2 => exact .arr ih1 ih2
  | code α _ ih => exact .code α ih
  | all _ ih => exact .all ih
  | allE _ ih => exact .allE ih

private theorem AlgSubty.trans {τ σ ϕ : Ty} (h₁ : AlgSubty τ σ) (h₂ : AlgSubty σ ϕ) :
    AlgSubty τ ϕ := by
  induction σ generalizing τ ϕ with
  | base b =>
    cases h₁; cases h₂; exact .base b
  | arr σ₁ σ₂ ih1 ih2 =>
    cases h₁ with
    | arr h₁a h₁b =>
      cases h₂ with
      | arr h₂a h₂b => exact .arr (ih1 h₂a h₁a) (ih2 h₁b h₂b)
  | code α σ' ih =>
    cases h₁ with
    | code _ h₁' =>
      cases h₂ with
      | code _ h₂' => exact .code α (ih h₁' h₂')
  | all σ' ih =>
    cases h₁ with
    | all h₁' =>
      cases h₂ with
      | all h₂' => exact .all (ih h₁' h₂')
      | all_allE h₂' => exact .all_allE (ih h₁' h₂')
  | allE σ' ih =>
    cases h₁ with
    | allE h₁' =>
      cases h₂ with
      | allE h₂' => exact .allE (ih h₁' h₂')
    | all_allE h₁' =>
      cases h₂ with
      | allE h₂' => exact .all_allE (ih h₁' h₂')

private theorem Subty.toAlg {τ σ : Ty} (h : Subty τ σ) : AlgSubty τ σ := by
  induction h with
  | all_to_allE τ => exact .all_allE (.refl τ)
  | refl τ => exact .refl τ
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | arr _ _ ih1 ih2 => exact .arr ih1 ih2
  | code α _ ih => exact .code α ih
  | all _ ih => exact .all ih
  | allE _ ih => exact .allE ih

private theorem AlgSubty.toSubty {τ σ : Ty} (h : AlgSubty τ σ) : Subty τ σ := by
  induction h with
  | base b => exact .refl (.base b)
  | arr _ _ ih1 ih2 => exact .arr ih1 ih2
  | code α _ ih => exact .code α ih
  | all _ ih => exact .all ih
  | allE _ ih => exact .allE ih
  | all_allE _ ih => exact .trans (.all ih) (.all_to_allE _)

/-! ### Subtyping inversion and canonical-form lemmas -/

theorem Subty.inv_arr {τ₁ τ₂ σ₁ σ₂ : Ty} (h : Subty (.arr τ₁ τ₂) (.arr σ₁ σ₂)) :
    Subty σ₁ τ₁ ∧ Subty τ₂ σ₂ := by
  cases h.toAlg with
  | arr h₁ h₂ => exact ⟨h₁.toSubty, h₂.toSubty⟩

theorem Subty.inv_code {α β : Nat} {τ σ : Ty} (h : Subty (.code α τ) (.code β σ)) :
    α = β ∧ Subty τ σ := by
  cases h.toAlg with
  | code _ h₁ => exact ⟨rfl, h₁.toSubty⟩

theorem Subty.inv_all_all {τ σ : Ty} (h : Subty (.all τ) (.all σ)) : Subty τ σ := by
  cases h.toAlg with
  | all h₁ => exact h₁.toSubty

theorem Subty.inv_all_allE {τ σ : Ty} (h : Subty (.all τ) (.allE σ)) : Subty τ σ := by
  cases h.toAlg with
  | all_allE h₁ => exact h₁.toSubty

theorem Subty.inv_allE_allE {τ σ : Ty} (h : Subty (.allE τ) (.allE σ)) : Subty τ σ := by
  cases h.toAlg with
  | allE h₁ => exact h₁.toSubty

theorem Subty.not_allE_all {τ σ : Ty} (h : Subty (.allE τ) (.all σ)) : False := by
  cases h.toAlg

theorem Subty.arr_right {τ σ₁ σ₂ : Ty} (h : Subty τ (.arr σ₁ σ₂)) :
    ∃ τ₁ τ₂, τ = .arr τ₁ τ₂ ∧ Subty σ₁ τ₁ ∧ Subty τ₂ σ₂ := by
  cases h.toAlg with
  | arr h₁ h₂ => exact ⟨_, _, rfl, h₁.toSubty, h₂.toSubty⟩

theorem Subty.code_right {τ σ : Ty} {α : Nat} (h : Subty τ (.code α σ)) :
    ∃ τ', τ = .code α τ' ∧ Subty τ' σ := by
  cases h.toAlg with
  | code _ h₁ => exact ⟨_, rfl, h₁.toSubty⟩

theorem Subty.all_right {τ σ : Ty} (h : Subty τ (.all σ)) :
    ∃ τ', τ = .all τ' ∧ Subty τ' σ := by
  cases h.toAlg with
  | all h₁ => exact ⟨_, rfl, h₁.toSubty⟩

theorem Subty.allE_right {τ σ : Ty} (h : Subty τ (.allE σ)) :
    (∃ τ', τ = .all τ' ∧ Subty τ' σ) ∨ (∃ τ', τ = .allE τ' ∧ Subty τ' σ) := by
  cases h.toAlg with
  | all_allE h₁ => exact Or.inl ⟨_, rfl, h₁.toSubty⟩
  | allE h₁ => exact Or.inr ⟨_, rfl, h₁.toSubty⟩

/-! ### Subtyping under `mkCode` and transition substitution (Lemma 1(1)) -/

theorem Subty.mkCode (A : Trans) {τ σ : Ty} (h : Subty τ σ) :
    Subty (mkCode A τ) (mkCode A σ) := by
  induction A with
  | nil => exact h
  | cons α A ih => exact .code α ih

/-- Simultaneous transition substitution preserves subtyping. -/
theorem Subty.tsubst (θ : Nat → Trans) {τ σ : Ty} (h : Subty τ σ) :
    Subty (τ.tsubst θ) (σ.tsubst θ) := by
  induction h generalizing θ with
  | all_to_allE τ => exact .all_to_allE (τ.tsubst (upTSubst θ))
  | refl τ => exact .refl (τ.tsubst θ)
  | trans _ _ ih1 ih2 => exact .trans (ih1 θ) (ih2 θ)
  | arr _ _ ih1 ih2 => exact .arr (ih1 θ) (ih2 θ)
  | code α _ ih => exact .mkCode (θ α) (ih θ)
  | all _ ih => exact .all (ih (upTSubst θ))
  | allE _ ih => exact .allE (ih (upTSubst θ))

/-- **Lemma 1(1)**: If `τ <: σ`, then `τ[α := B] <: σ[α := B]`. -/
theorem Subty.tsubst0 (B : Trans) {τ σ : Ty} (h : Subty τ σ) :
    Subty (τ.tsubst0 B) (σ.tsubst0 B) :=
  h.tsubst (singleTSubst B)

/-! ### Functional typing contexts -/

/-- Typing context `Γ`: maps each term de Bruijn index to an optional `(type, stage)`. -/
abbrev Ctx := Nat → Option (Ty × Trans)

/-- Transition-variable kinding set `Δ`: holds of `∀ε`-bound transition variables. -/
abbrev TCtx := Nat → Prop

/-- Empty typing context. -/
def Ctx.empty : Ctx := fun _ => none

/-- Extend `Γ` with a new outermost term variable `0 : τ@A`. -/
def Ctx.extend (Γ : Ctx) (τ : Ty) (A : Trans) : Ctx
  | 0 => some (τ, A)
  | x + 1 => Γ x

@[simp] theorem Ctx.extend_zero (Γ : Ctx) (τ : Ty) (A : Trans) :
    Γ.extend τ A 0 = some (τ, A) := rfl

@[simp] theorem Ctx.extend_succ (Γ : Ctx) (τ : Ty) (A : Trans) (x : Nat) :
    Γ.extend τ A (x + 1) = Γ x := rfl

/-- Rename transition variables across a typing context. -/
def Ctx.tren (ξ : Nat → Nat) (Γ : Ctx) : Ctx :=
  fun x => (Γ x).map (fun (τ, A) => (τ.tren ξ, A.map ξ))

/-- Shift all transition variables in `Γ` by `+1` (when entering a `Λ`-binder). -/
abbrev Ctx.shiftT (Γ : Ctx) : Ctx := Γ.tren (· + 1)

/-- Apply a simultaneous transition substitution to every entry of `Γ`. -/
def Ctx.tsubst (θ : Nat → Trans) (Γ : Ctx) : Ctx :=
  fun x => (Γ x).map (fun (τ, A) => (τ.tsubst θ, A.flatMap θ))

/-- Empty `Δ` (no `∀ε`-bound transition variables). -/
def TCtx.empty : TCtx := fun _ => False

/-- Extend `Δ` with a fresh `∀`-bound transition variable `0 ∉ Δ`. -/
def TCtx.consF (Δ : TCtx) : TCtx
  | 0 => False
  | α + 1 => Δ α

/-- Extend `Δ` with a fresh `∀ε`-bound transition variable `0 ∈ Δ`. -/
def TCtx.consT (Δ : TCtx) : TCtx
  | 0 => True
  | α + 1 => Δ α

@[simp] theorem TCtx.consF_zero (Δ : TCtx) : Δ.consF 0 = False := rfl
@[simp] theorem TCtx.consF_succ (Δ : TCtx) (α : Nat) : Δ.consF (α + 1) = Δ α := rfl
@[simp] theorem TCtx.consT_zero (Δ : TCtx) : Δ.consT 0 = True := rfl
@[simp] theorem TCtx.consT_succ (Δ : TCtx) (α : Nat) : Δ.consT (α + 1) = Δ α := rfl

theorem Ctx.tsubst_extend (Γ : Ctx) (τ : Ty) (A : Trans) (θ : Nat → Trans) :
    (Γ.extend τ A).tsubst θ = (Γ.tsubst θ).extend (τ.tsubst θ) (A.flatMap θ) := by
  funext x
  cases x <;> rfl

theorem Ctx.tsubst_shiftT (Γ : Ctx) (θ : Nat → Trans) :
    Γ.shiftT.tsubst (upTSubst θ) = (Γ.tsubst θ).shiftT := by
  funext x
  simp only [Ctx.shiftT, Ctx.tren, Ctx.tsubst]
  cases Γ x with
  | none => rfl
  | some p =>
    rcases p with ⟨τ, A⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [Ty.tsubst_tren, Ty.tren_tsubst]; rfl
    · rw [trans_flatMap_map, trans_map_flatMap]; rfl

theorem Ctx.tsubst_singleTSubst_shiftT (Γ : Ctx) (B : Trans) :
    Γ.shiftT.tsubst (singleTSubst B) = Γ := by
  funext x
  simp only [Ctx.shiftT, Ctx.tren, Ctx.tsubst]
  cases Γ x with
  | none => rfl
  | some p =>
    rcases p with ⟨τ, A⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [Ty.tsubst_tren]; exact Ty.tsubst_id τ
    · rw [trans_flatMap_map]; exact trans_flatMap_tVar A

theorem trans_flatMap_singleton (A : Trans) (ξ : Nat → Nat) :
    A.flatMap (fun α => [ξ α]) = A.map ξ := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [ih]

theorem Ctx.tsubst_singleton (Γ : Ctx) (ξ : Nat → Nat) :
    Γ.tsubst (fun α => [ξ α]) = Γ.tren ξ := by
  funext x
  simp only [Ctx.tsubst, Ctx.tren]
  cases Γ x with
  | none => rfl
  | some p =>
    rcases p with ⟨τ, A⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨(Ty.tren_eq_tsubst τ ξ).symm, trans_flatMap_singleton A ξ⟩

theorem trans_flatMap_upTSubst_shift (A : Trans) (θ : Nat → Trans) :
    (A.map (· + 1)).flatMap (upTSubst θ) = (A.flatMap θ).map (· + 1) := by
  rw [trans_flatMap_map, trans_map_flatMap]; rfl

theorem trans_flatMap_singleTSubst_shift (A B : Trans) :
    (A.map (· + 1)).flatMap (singleTSubst B) = A := by
  rw [trans_flatMap_map]; exact trans_flatMap_tVar A

/-! ### Typing Relation (Definition 4, Fig. 3) -/

/-- Typing judgment `Γ; Δ ⊢^A M : τ` (Definition 4, Fig. 3). -/
inductive Typing : Ctx → TCtx → Trans → Term → Ty → Prop where
  | var {Γ : Ctx} {Δ : TCtx} {A : Trans} {x : Nat} {τ : Ty} :
      Γ x = some (τ, A) →
      Typing Γ Δ A (.var x) τ
  | abs {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ σ : Ty} :
      Typing (Γ.extend τ A) Δ A M σ →
      Typing Γ Δ A (.lam τ M) (.arr τ σ)
  | app {Γ : Ctx} {Δ : TCtx} {A : Trans} {M N : Term} {τ σ : Ty} :
      Typing Γ Δ A M (.arr τ σ) →
      Typing Γ Δ A N τ →
      Typing Γ Δ A (.app M N) σ
  | brk {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty} :
      Typing Γ Δ (A ++ [α]) M τ →
      Typing Γ Δ A (.brk α M) (.code α τ)
  | esc {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty} :
      Typing Γ Δ A M (.code α τ) →
      Typing Γ Δ (A ++ [α]) (.esc α M) τ
  | gen {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty} :
      Typing Γ.shiftT Δ.consF (A.map (· + 1)) M τ →
      Typing Γ Δ A (.tlam M) (.all τ)
  | ins {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ : Ty} :
      Typing Γ Δ A M (.all τ) →
      Typing Γ Δ A (.tapp M B) (τ.tsubst0 B)
  | genE {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty} :
      Typing Γ.shiftT Δ.consT (A.map (· + 1)) M τ →
      Typing Γ Δ A (.tlam M) (.allE τ)
  | insE {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ : Ty} :
      Typing Γ Δ A M (.allE τ) →
      (∀ β ∈ B, Δ β) →
      Typing Γ Δ A (.tapp M B) (τ.tsubst0 B)
  | csp {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty} :
      Typing Γ Δ A M τ →
      Δ α →
      Typing Γ Δ (A ++ [α]) (.csp α M) τ
  | sub {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ σ : Ty} :
      Typing Γ Δ A M τ →
      Subty τ σ →
      Typing Γ Δ A M σ

/-! ### Derived typing rules for iterated stage operators -/

theorem Typing.mkBrk {Γ : Ctx} {Δ : TCtx} {A : Trans} (B : Trans) {M : Term} {τ : Ty}
    (h : Typing Γ Δ (A ++ B) M τ) :
    Typing Γ Δ A (mkBrk B M) (mkCode B τ) := by
  induction B generalizing A with
  | nil => simpa using h
  | cons α B ih =>
    apply Typing.brk
    apply ih
    simpa [List.append_assoc] using h

theorem Typing.mkEsc {Γ : Ctx} {Δ : TCtx} {A : Trans} (B : Trans) {M : Term} {τ : Ty}
    (h : Typing Γ Δ A M (mkCode B τ)) :
    Typing Γ Δ (A ++ B) (mkEsc B M) τ := by
  induction B generalizing A M with
  | nil => simpa using h
  | cons α B ih =>
    have h1 : Typing Γ Δ (A ++ [α]) (.esc α M) (mkCode B τ) := Typing.esc h
    simpa [List.append_assoc] using ih h1

theorem Typing.mkCsp {Γ : Ctx} {Δ : TCtx} {A : Trans} (B : Trans) {M : Term} {τ : Ty}
    (h : Typing Γ Δ A M τ) (hB : ∀ β ∈ B, Δ β) :
    Typing Γ Δ (A ++ B) (mkCsp B M) τ := by
  induction B generalizing A M with
  | nil => simpa using h
  | cons α B ih =>
    have hα : Δ α := hB α (by simp)
    have hB' : ∀ β ∈ B, Δ β := fun β hβ => hB β (by simp [hβ])
    have h1 : Typing Γ Δ (A ++ [α]) (.csp α M) τ := Typing.csp h hα
    simpa [List.append_assoc] using ih h1 hB'

/-! ### Term-variable renaming and weakening -/

/-- Simultaneous term-variable renaming preserves typing. -/
theorem Typing.ren {Γ₁ Γ₂ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    {ξ : Nat → Nat}
    (h : Typing Γ₁ Δ A M τ)
    (hΓ : ∀ x σ B, Γ₁ x = some (σ, B) → Γ₂ (ξ x) = some (σ, B)) :
    Typing Γ₂ Δ A (M.ren ξ) τ := by
  induction h generalizing Γ₂ ξ with
  | var hx => exact .var (hΓ _ _ _ hx)
  | abs _ ih =>
    apply Typing.abs
    apply ih
    intro x σ B hx
    cases x with
    | zero => exact hx
    | succ x => exact hΓ x σ B hx
  | app _ _ ih1 ih2 => exact .app (ih1 hΓ) (ih2 hΓ)
  | brk _ ih => exact .brk (ih hΓ)
  | esc _ ih => exact .esc (ih hΓ)
  | gen _ ih =>
    apply Typing.gen
    apply ih
    intro x σ B hx
    simp only [Ctx.shiftT, Ctx.tren, Option.map_eq_some_iff] at hx ⊢
    rcases hx with ⟨⟨σ', B'⟩, hx', hEq⟩
    exact ⟨⟨σ', B'⟩, hΓ x σ' B' hx', hEq⟩
  | ins _ ih => exact .ins (ih hΓ)
  | genE _ ih =>
    apply Typing.genE
    apply ih
    intro x σ B hx
    simp only [Ctx.shiftT, Ctx.tren, Option.map_eq_some_iff] at hx ⊢
    rcases hx with ⟨⟨σ', B'⟩, hx', hEq⟩
    exact ⟨⟨σ', B'⟩, hΓ x σ' B' hx', hEq⟩
  | insE _ hB ih => exact .insE (ih hΓ) hB
  | csp _ hα ih => exact .csp (ih hΓ) hα
  | sub _ hsub ih => exact .sub (ih hΓ) hsub

/-- Weakening `Γ` by inserting a fresh variable `0 : σ@B`. -/
theorem Typing.weaken {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ σ : Ty}
    (h : Typing Γ Δ A M τ) :
    Typing (Γ.extend σ B) Δ A (M.ren (· + 1)) τ :=
  h.ren (fun _ _ _ hx => hx)

/-! ### Transition substitution (unifies Lemma 1(3), Lemma 1(4), renaming, and Δ-weakening) -/

/-- Compatibility of a simultaneous transition substitution `θ` with `Δ₁` and `Δ₂`:
    every `∀ε`-bound variable in `Δ₁` must map to a transition consisting only of
    variables in `Δ₂`. -/
def TSubstOk (Δ₁ : TCtx) (θ : Nat → Trans) (Δ₂ : TCtx) : Prop :=
  ∀ α, Δ₁ α → ∀ β ∈ θ α, Δ₂ β

theorem TSubstOk.up_consF {Δ₁ Δ₂ : TCtx} {θ : Nat → Trans} (h : TSubstOk Δ₁ θ Δ₂) :
    TSubstOk Δ₁.consF (upTSubst θ) Δ₂.consF := by
  intro α hα β hβ
  cases α with
  | zero => exact False.elim hα
  | succ α =>
    simp only [upTSubst, List.mem_map] at hβ
    rcases hβ with ⟨γ, hγ, rfl⟩
    exact h α hα γ hγ

theorem TSubstOk.up_consT {Δ₁ Δ₂ : TCtx} {θ : Nat → Trans} (h : TSubstOk Δ₁ θ Δ₂) :
    TSubstOk Δ₁.consT (upTSubst θ) Δ₂.consT := by
  intro α hα β hβ
  cases α with
  | zero =>
    simp only [upTSubst, List.mem_singleton] at hβ
    subst hβ; trivial
  | succ α =>
    simp only [upTSubst, List.mem_map] at hβ
    rcases hβ with ⟨γ, hγ, rfl⟩
    exact h α hα γ hγ

/-- Simultaneous transition substitution preserves typing. -/
theorem Typing.tsubst {Γ : Ctx} {Δ₁ Δ₂ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    {θ : Nat → Trans}
    (h : Typing Γ Δ₁ A M τ)
    (hθ : TSubstOk Δ₁ θ Δ₂) :
    Typing (Γ.tsubst θ) Δ₂ (A.flatMap θ) (M.tsubst θ) (τ.tsubst θ) := by
  induction h generalizing Δ₂ θ with
  | var hx =>
    apply Typing.var
    simp [Ctx.tsubst, hx]
  | abs _ ih =>
    apply Typing.abs
    rw [← Ctx.tsubst_extend]
    exact ih hθ
  | app _ _ ih1 ih2 => exact .app (ih1 hθ) (ih2 hθ)
  | brk _ ih =>
    apply Typing.mkBrk (θ _)
    simpa [Term.tsubst, List.flatMap_append] using ih hθ
  | esc _ ih =>
    have h1 := ih hθ
    simpa [Term.tsubst, List.flatMap_append] using Typing.mkEsc (θ _) h1
  | gen _ ih =>
    apply Typing.gen
    have h1 := ih hθ.up_consF
    rw [Ctx.tsubst_shiftT, trans_flatMap_upTSubst_shift] at h1
    exact h1
  | ins _ ih =>
    rw [Ty.tsubst_tsubst0]
    exact .ins (ih hθ)
  | genE _ ih =>
    apply Typing.genE
    have h1 := ih hθ.up_consT
    rw [Ctx.tsubst_shiftT, trans_flatMap_upTSubst_shift] at h1
    exact h1
  | insE _ hB ih =>
    rw [Ty.tsubst_tsubst0]
    apply Typing.insE (ih hθ)
    intro γ hγ
    simp only [List.mem_flatMap] at hγ
    rcases hγ with ⟨β, hβ, hγ'⟩
    exact hθ β (hB β hβ) γ hγ'
  | csp _ hα ih =>
    have h1 := ih hθ
    have hθa : ∀ β ∈ θ _, Δ₂ β := hθ _ hα
    simpa [Term.tsubst, List.flatMap_append] using Typing.mkCsp (θ _) h1 hθa
  | sub _ hsub ih => exact .sub (ih hθ) (hsub.tsubst θ)

/-- Shift all transition variables by `+1` under a `∀`-binder (`consF`). -/
theorem Typing.shiftT_consF {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A M τ) :
    Typing Γ.shiftT Δ.consF (A.map (· + 1)) (M.tren (· + 1)) (τ.tren (· + 1)) := by
  have hθ : TSubstOk Δ (fun α => [α + 1]) Δ.consF := by
    intro α hα β hβ
    simp only [List.mem_singleton] at hβ
    subst hβ; exact hα
  have h1 := h.tsubst hθ
  rw [Ctx.tsubst_singleton, trans_flatMap_singleton, ← Term.tren_eq_tsubst, ← Ty.tren_eq_tsubst] at h1
  exact h1

/-- Shift all transition variables by `+1` under a `∀ε`-binder (`consT`). -/
theorem Typing.shiftT_consT {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A M τ) :
    Typing Γ.shiftT Δ.consT (A.map (· + 1)) (M.tren (· + 1)) (τ.tren (· + 1)) := by
  have hθ : TSubstOk Δ (fun α => [α + 1]) Δ.consT := by
    intro α hα β hβ
    simp only [List.mem_singleton] at hβ
    subst hβ; exact hα
  have h1 := h.tsubst hθ
  rw [Ctx.tsubst_singleton, trans_flatMap_singleton, ← Term.tren_eq_tsubst, ← Ty.tren_eq_tsubst] at h1
  exact h1

/-- **Lemma 1(3)** (bound-variable form for `β_Λ` on `∀`):
    substituting any transition `B` for a `∀`-bound variable `0 ∉ Δ` preserves typing. -/
theorem Typing.tsubst0_gen {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ.shiftT Δ.consF (A.map (· + 1)) M τ) :
    Typing Γ Δ A (M.tsubst0 B) (τ.tsubst0 B) := by
  have hθ : TSubstOk Δ.consF (singleTSubst B) Δ := by
    intro α hα β hβ
    cases α with
    | zero => exact False.elim hα
    | succ α =>
      simp only [singleTSubst, List.mem_singleton] at hβ
      subst hβ; exact hα
  have h1 := h.tsubst hθ
  rw [Ctx.tsubst_singleTSubst_shiftT, trans_flatMap_singleTSubst_shift] at h1
  exact h1

/-- **Lemma 1(4)** (bound-variable form for `β_Λ` on `∀ε`):
    substituting a `Δ`-only transition `B` for a `∀ε`-bound variable `0 ∈ Δ` preserves typing. -/
theorem Typing.tsubst0_genE {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ.shiftT Δ.consT (A.map (· + 1)) M τ)
    (hB : ∀ β ∈ B, Δ β) :
    Typing Γ Δ A (M.tsubst0 B) (τ.tsubst0 B) := by
  have hθ : TSubstOk Δ.consT (singleTSubst B) Δ := by
    intro α hα β hβ
    cases α with
    | zero => exact hB β hβ
    | succ α =>
      simp only [singleTSubst, List.mem_singleton] at hβ
      subst hβ; exact hα
  have h1 := h.tsubst hθ
  rw [Ctx.tsubst_singleTSubst_shiftT, trans_flatMap_singleTSubst_shift] at h1
  exact h1

/-! ### Simultaneous term substitution & Lemma 1(2) -/

/-- Simultaneous term substitution preserves typing. -/
theorem Typing.subst {Γ₁ Γ₂ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    {σ_env : Nat → Term}
    (h : Typing Γ₁ Δ A M τ)
    (hσ : ∀ x σ B, Γ₁ x = some (σ, B) → Typing Γ₂ Δ B (σ_env x) σ) :
    Typing Γ₂ Δ A (M.subst σ_env) τ := by
  induction h generalizing Γ₂ σ_env with
  | var hx => exact hσ _ _ _ hx
  | abs _ ih =>
    apply Typing.abs
    apply ih
    intro x σ B hx
    cases x with
    | zero =>
      simp only [Ctx.extend_zero, Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩
      exact Typing.var rfl
    | succ x =>
      exact (hσ x σ B hx).weaken
  | app _ _ ih1 ih2 => exact .app (ih1 hσ) (ih2 hσ)
  | brk _ ih => exact .brk (ih hσ)
  | esc _ ih => exact .esc (ih hσ)
  | gen _ ih =>
    apply Typing.gen
    apply ih
    intro x σ B hx
    simp only [Ctx.shiftT, Ctx.tren, Option.map_eq_some_iff] at hx
    rcases hx with ⟨⟨σ', B'⟩, hx', hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact (hσ x σ' B' hx').shiftT_consF
  | ins _ ih => exact .ins (ih hσ)
  | genE _ ih =>
    apply Typing.genE
    apply ih
    intro x σ B hx
    simp only [Ctx.shiftT, Ctx.tren, Option.map_eq_some_iff] at hx
    rcases hx with ⟨⟨σ', B'⟩, hx', hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact (hσ x σ' B' hx').shiftT_consT
  | insE _ hB ih => exact .insE (ih hσ) hB
  | csp _ hα ih => exact .csp (ih hσ) hα
  | sub _ hsub ih => exact .sub (ih hσ) hsub

/-- **Lemma 1(2)**: If `Γ, x : τ₁@B; Δ ⊢^A M : τ₂` and `Γ; Δ ⊢^B N : τ₁`,
    then `Γ; Δ ⊢^A M[x := N] : τ₂`. -/
theorem Typing.subst0 {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M N : Term} {τ₁ τ₂ : Ty}
    (hM : Typing (Γ.extend τ₁ B) Δ A M τ₂)
    (hN : Typing Γ Δ B N τ₁) :
    Typing Γ Δ A (M.subst0 N) τ₂ := by
  apply hM.subst
  intro x σ C hx
  cases x with
  | zero =>
    simp only [Ctx.extend_zero, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    exact hN
  | succ x =>
    exact Typing.var hx

/-! ### Typing inversion lemmas (modulo subsumption) -/

theorem Typing.inv_var {Γ : Ctx} {Δ : TCtx} {A : Trans} {x : Nat} {τ : Ty}
    (h : Typing Γ Δ A (.var x) τ) :
    ∃ σ, Γ x = some (σ, A) ∧ Subty σ τ := by
  generalize hM : Term.var x = M at h
  induction h with
  | var hx => cases hM; exact ⟨_, hx, .refl _⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨σ, hx, hsub'⟩
    exact ⟨σ, hx, hsub'.trans hsub⟩
  | _ => cases hM

theorem Typing.inv_lam {Γ : Ctx} {Δ : TCtx} {A : Trans} {τ₁ τ : Ty} {M : Term}
    (h : Typing Γ Δ A (.lam τ₁ M) τ) :
    ∃ τ₂, Subty (.arr τ₁ τ₂) τ ∧ Typing (Γ.extend τ₁ A) Δ A M τ₂ := by
  generalize hM : Term.lam τ₁ M = t at h
  induction h with
  | abs hbody => cases hM; exact ⟨_, .refl _, hbody⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨τ₂, hsub', hbody⟩
    exact ⟨τ₂, hsub'.trans hsub, hbody⟩
  | _ => cases hM

theorem Typing.inv_app {Γ : Ctx} {Δ : TCtx} {A : Trans} {M N : Term} {τ : Ty}
    (h : Typing Γ Δ A (.app M N) τ) :
    ∃ σ₁ σ₂, Subty σ₂ τ ∧ Typing Γ Δ A M (.arr σ₁ σ₂) ∧ Typing Γ Δ A N σ₁ := by
  generalize hM : Term.app M N = t at h
  induction h with
  | app h₁ h₂ => cases hM; exact ⟨_, _, .refl _, h₁, h₂⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨σ₁, σ₂, hsub', h₁, h₂⟩
    exact ⟨σ₁, σ₂, hsub'.trans hsub, h₁, h₂⟩
  | _ => cases hM

theorem Typing.inv_brk {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A (.brk α M) τ) :
    ∃ σ, Subty (.code α σ) τ ∧ Typing Γ Δ (A ++ [α]) M σ := by
  generalize hM : Term.brk α M = t at h
  induction h with
  | brk hbody => cases hM; exact ⟨_, .refl _, hbody⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨σ, hsub', hbody⟩
    exact ⟨σ, hsub'.trans hsub, hbody⟩
  | _ => cases hM

theorem Typing.inv_esc {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A (.esc α M) τ) :
    ∃ A' σ, A = A' ++ [α] ∧ Subty σ τ ∧ Typing Γ Δ A' M (.code α σ) := by
  generalize hM : Term.esc α M = t at h
  induction h with
  | esc hbody => cases hM; exact ⟨_, _, rfl, .refl _, hbody⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨A', σ, hA, hsub', hbody⟩
    exact ⟨A', σ, hA, hsub'.trans hsub, hbody⟩
  | _ => cases hM

theorem Typing.inv_tlam {Γ : Ctx} {Δ : TCtx} {A : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A (.tlam M) τ) :
    (∃ σ, Subty (.all σ) τ ∧ Typing Γ.shiftT Δ.consF (A.map (· + 1)) M σ) ∨
    (∃ σ, Subty (.allE σ) τ ∧ Typing Γ.shiftT Δ.consT (A.map (· + 1)) M σ) := by
  generalize hM : Term.tlam M = t at h
  induction h with
  | gen hbody => cases hM; exact Or.inl ⟨_, .refl _, hbody⟩
  | genE hbody => cases hM; exact Or.inr ⟨_, .refl _, hbody⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨σ, hsub', hbody⟩ | ⟨σ, hsub', hbody⟩
    · exact Or.inl ⟨σ, hsub'.trans hsub, hbody⟩
    · exact Or.inr ⟨σ, hsub'.trans hsub, hbody⟩
  | _ => cases hM

theorem Typing.inv_tapp {Γ : Ctx} {Δ : TCtx} {A B : Trans} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A (.tapp M B) τ) :
    (∃ σ, Subty (σ.tsubst0 B) τ ∧ Typing Γ Δ A M (.all σ)) ∨
    (∃ σ, Subty (σ.tsubst0 B) τ ∧ Typing Γ Δ A M (.allE σ) ∧ (∀ β ∈ B, Δ β)) := by
  generalize hM : Term.tapp M B = t at h
  induction h with
  | ins hbody => cases hM; exact Or.inl ⟨_, .refl _, hbody⟩
  | insE hbody hB => cases hM; exact Or.inr ⟨_, .refl _, hbody, hB⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨σ, hsub', hbody⟩ | ⟨σ, hsub', hbody, hB⟩
    · exact Or.inl ⟨σ, hsub'.trans hsub, hbody⟩
    · exact Or.inr ⟨σ, hsub'.trans hsub, hbody, hB⟩
  | _ => cases hM

theorem Typing.inv_csp {Γ : Ctx} {Δ : TCtx} {A : Trans} {α : Nat} {M : Term} {τ : Ty}
    (h : Typing Γ Δ A (.csp α M) τ) :
    ∃ A' σ, A = A' ++ [α] ∧ Δ α ∧ Subty σ τ ∧ Typing Γ Δ A' M σ := by
  generalize hM : Term.csp α M = t at h
  induction h with
  | csp hbody hα => cases hM; exact ⟨_, _, rfl, hα, .refl _, hbody⟩
  | sub _ hsub ih =>
    rcases ih hM with ⟨A', σ, hA, hα, hsub', hbody⟩
    exact ⟨A', σ, hA, hα, hsub'.trans hsub, hbody⟩
  | _ => cases hM

end LambdaCSP
