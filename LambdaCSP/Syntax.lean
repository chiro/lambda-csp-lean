/-
  Syntax and two-sorted simultaneous substitution algebra for λ▷%
  ("On Cross-Stage Persistence in Multi-Stage Programming", Hanada & Igarashi, FLOPS 2014).

  Representation:
  - Term variables: unscoped de Bruijn indices (`Nat`), bound by `Term.lam`.
  - Transition variables: unscoped de Bruijn indices (`Nat`), bound by `Ty.all`, `Ty.allE`,
    and `Term.tlam`.
  - Transitions: finite lists of transition variables (`Trans := List Nat`).
-/

namespace LambdaCSP

/-- A transition `A, B ∈ Σ*` is a finite sequence of transition variables. -/
abbrev Trans := List Nat

/-- Types of λ▷% (Section 3.1). -/
inductive Ty where
  | base (b : Nat)
  | arr  (τ σ : Ty)
  | code (α : Nat) (τ : Ty)
  | all  (τ : Ty)
  | allE (τ : Ty)
  deriving DecidableEq, Repr

/-- Terms of λ▷% (Section 3.1). -/
inductive Term where
  | var  (x : Nat)
  | lam  (τ : Ty) (M : Term)
  | app  (M N : Term)
  | brk  (α : Nat) (M : Term)
  | esc  (α : Nat) (M : Term)
  | tlam (M : Term)
  | tapp (M : Term) (A : Trans)
  | csp  (α : Nat) (M : Term)
  deriving DecidableEq, Repr

/-! ### Iterated stage operators (Fig. 1) -/

/-- `▷_A τ = ▷_{α₁} ⋯ ▷_{αₙ} τ`. -/
def mkCode (A : Trans) (τ : Ty) : Ty :=
  A.foldr Ty.code τ

/-- `▶_A M = ▶_{α₁} ⋯ ▶_{αₙ} M`. -/
def mkBrk (A : Trans) (M : Term) : Term :=
  A.foldr Term.brk M

/-- `◀_A M = ◀_{αₙ} ⋯ ◀_{α₁} M` (note the reversed order). -/
def mkEsc (A : Trans) (M : Term) : Term :=
  A.foldl (fun acc α => Term.esc α acc) M

/-- `%_A M = %_{αₙ} ⋯ %_{α₁} M` (note the reversed order). -/
def mkCsp (A : Trans) (M : Term) : Term :=
  A.foldl (fun acc α => Term.csp α acc) M

@[simp] theorem mkCode_nil (τ : Ty) : mkCode [] τ = τ := rfl
@[simp] theorem mkCode_cons (α : Nat) (A : Trans) (τ : Ty) :
    mkCode (α :: A) τ = .code α (mkCode A τ) := rfl
@[simp] theorem mkCode_append (A B : Trans) (τ : Ty) :
    mkCode (A ++ B) τ = mkCode A (mkCode B τ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [ih]

@[simp] theorem mkBrk_nil (M : Term) : mkBrk [] M = M := rfl
@[simp] theorem mkBrk_cons (α : Nat) (A : Trans) (M : Term) :
    mkBrk (α :: A) M = .brk α (mkBrk A M) := rfl
@[simp] theorem mkBrk_append (A B : Trans) (M : Term) :
    mkBrk (A ++ B) M = mkBrk A (mkBrk B M) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [ih]

@[simp] theorem mkEsc_nil (M : Term) : mkEsc [] M = M := rfl
@[simp] theorem mkEsc_cons (α : Nat) (A : Trans) (M : Term) :
    mkEsc (α :: A) M = mkEsc A (.esc α M) := rfl
@[simp] theorem mkEsc_append (A B : Trans) (M : Term) :
    mkEsc (A ++ B) M = mkEsc B (mkEsc A M) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [ih]
@[simp] theorem mkEsc_singleton (α : Nat) (M : Term) :
    mkEsc [α] M = .esc α M := rfl

@[simp] theorem mkCsp_nil (M : Term) : mkCsp [] M = M := rfl
@[simp] theorem mkCsp_cons (α : Nat) (A : Trans) (M : Term) :
    mkCsp (α :: A) M = mkCsp A (.csp α M) := rfl
@[simp] theorem mkCsp_append (A B : Trans) (M : Term) :
    mkCsp (A ++ B) M = mkCsp B (mkCsp A M) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [ih]
@[simp] theorem mkCsp_singleton (α : Nat) (M : Term) :
    mkCsp [α] M = .csp α M := rfl

/-! ### Renaming and substitution lifting helpers -/

/-- Lift a variable renaming under one binder. -/
def upRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

@[simp] theorem upRen_zero (ξ : Nat → Nat) : upRen ξ 0 = 0 := rfl
@[simp] theorem upRen_succ (ξ : Nat → Nat) (n : Nat) : upRen ξ (n + 1) = ξ n + 1 := rfl

theorem upRen_id : upRen id = id := by
  funext n; cases n <;> rfl

theorem upRen_comp (ξ₁ ξ₂ : Nat → Nat) : upRen (ξ₂ ∘ ξ₁) = upRen ξ₂ ∘ upRen ξ₁ := by
  funext n; cases n <;> rfl

/-- Lift a simultaneous transition substitution under one transition binder (`∀`, `∀ε`, `Λ`). -/
def upTSubst (θ : Nat → Trans) : Nat → Trans
  | 0 => [0]
  | α + 1 => (θ α).map (· + 1)

@[simp] theorem upTSubst_zero (θ : Nat → Trans) : upTSubst θ 0 = [0] := rfl
@[simp] theorem upTSubst_succ (θ : Nat → Trans) (α : Nat) :
    upTSubst θ (α + 1) = (θ α).map (· + 1) := rfl

/-- Identity transition substitution. -/
abbrev tVar : Nat → Trans := fun α => [α]

theorem upTSubst_tVar : upTSubst tVar = tVar := by
  funext α; cases α <;> rfl

/-- Single-variable transition substitution environment `[0 := A]`. -/
def singleTSubst (A : Trans) : Nat → Trans
  | 0 => A
  | α + 1 => [α]

@[simp] theorem singleTSubst_zero (A : Trans) : singleTSubst A 0 = A := rfl
@[simp] theorem singleTSubst_succ (A : Trans) (α : Nat) : singleTSubst A (α + 1) = [α] := rfl

/-! ### Transition renaming and simultaneous substitution on `Trans` -/

theorem trans_flatMap_tVar (A : Trans) : A.flatMap tVar = A := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [tVar, ih]

theorem trans_flatMap_map (A : Trans) (ξ : Nat → Nat) (θ : Nat → Trans) :
    (A.map ξ).flatMap θ = A.flatMap (fun α => θ (ξ α)) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [ih]

theorem trans_map_flatMap (A : Trans) (θ : Nat → Trans) (ξ : Nat → Nat) :
    (A.flatMap θ).map ξ = A.flatMap (fun α => (θ α).map ξ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [List.map_append, ih]

theorem trans_flatMap_flatMap (A : Trans) (θ₁ θ₂ : Nat → Trans) :
    (A.flatMap θ₁).flatMap θ₂ = A.flatMap (fun α => (θ₁ α).flatMap θ₂) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [List.flatMap_append, ih]

/-! ### Transition renaming and simultaneous substitution on `Ty` -/

/-- Rename transition variables in a type. -/
def Ty.tren (ξ : Nat → Nat) : Ty → Ty
  | .base b => .base b
  | .arr τ σ => .arr (τ.tren ξ) (σ.tren ξ)
  | .code α τ => .code (ξ α) (τ.tren ξ)
  | .all τ => .all (τ.tren (upRen ξ))
  | .allE τ => .allE (τ.tren (upRen ξ))

/-- Simultaneous substitution of transition variables in a type (Fig. 1). -/
def Ty.tsubst (θ : Nat → Trans) : Ty → Ty
  | .base b => .base b
  | .arr τ σ => .arr (τ.tsubst θ) (σ.tsubst θ)
  | .code α τ => mkCode (θ α) (τ.tsubst θ)
  | .all τ => .all (τ.tsubst (upTSubst θ))
  | .allE τ => .allE (τ.tsubst (upTSubst θ))

/-- Substitute transition `A` for the outermost transition variable `0` in `τ`. -/
abbrev Ty.tsubst0 (τ : Ty) (A : Trans) : Ty := τ.tsubst (singleTSubst A)

theorem Ty.tren_mkCode (ξ : Nat → Nat) (A : Trans) (τ : Ty) :
    (mkCode A τ).tren ξ = mkCode (A.map ξ) (τ.tren ξ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Ty.tren, ih]

theorem Ty.tsubst_mkCode (θ : Nat → Trans) (A : Trans) (τ : Ty) :
    (mkCode A τ).tsubst θ = mkCode (A.flatMap θ) (τ.tsubst θ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Ty.tsubst, ih]

theorem Ty.tren_id (τ : Ty) : τ.tren id = τ := by
  induction τ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, ih1, ih2]
  | code _ _ ih => simp [Ty.tren, ih]
  | all _ ih => simp [Ty.tren, upRen_id, ih]
  | allE _ ih => simp [Ty.tren, upRen_id, ih]

theorem Ty.tren_comp (τ : Ty) (ξ₁ ξ₂ : Nat → Nat) :
    (τ.tren ξ₁).tren ξ₂ = τ.tren (ξ₂ ∘ ξ₁) := by
  induction τ generalizing ξ₁ ξ₂ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, ih1, ih2]
  | code _ _ ih => simp [Ty.tren, ih]
  | all _ ih => simp [Ty.tren, upRen_comp, ih]
  | allE _ ih => simp [Ty.tren, upRen_comp, ih]

theorem Ty.tren_eq_tsubst (τ : Ty) (ξ : Nat → Nat) :
    τ.tren ξ = τ.tsubst (fun α => [ξ α]) := by
  induction τ generalizing ξ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, Ty.tsubst, ih1, ih2]
  | code _ _ ih => simp [Ty.tren, Ty.tsubst, ih]
  | all _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α; cases α <;> rfl
  | allE _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α; cases α <;> rfl

theorem Ty.tsubst_id (τ : Ty) : τ.tsubst tVar = τ := by
  change τ.tsubst (fun α => [id α]) = τ
  rw [← Ty.tren_eq_tsubst, Ty.tren_id]

theorem Ty.tren_tsubst (τ : Ty) (θ : Nat → Trans) (ξ : Nat → Nat) :
    (τ.tsubst θ).tren ξ = τ.tsubst (fun α => (θ α).map ξ) := by
  induction τ generalizing θ ξ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, Ty.tsubst, ih1, ih2]
  | code α _ ih => simp [Ty.tsubst, Ty.tren_mkCode, ih]
  | all _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => rfl
    | succ α => simp [upTSubst, upRen, List.map_map]
  | allE _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => rfl
    | succ α => simp [upTSubst, upRen, List.map_map]

theorem Ty.tsubst_tren (τ : Ty) (ξ : Nat → Nat) (θ : Nat → Trans) :
    (τ.tren ξ).tsubst θ = τ.tsubst (fun α => θ (ξ α)) := by
  induction τ generalizing ξ θ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tren, Ty.tsubst, ih1, ih2]
  | code _ _ ih => simp [Ty.tren, Ty.tsubst, ih]
  | all _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α; cases α <;> rfl
  | allE _ ih =>
    simp only [Ty.tren, Ty.tsubst, ih]
    congr 2; funext α; cases α <;> rfl

theorem Ty.tsubst_comp (τ : Ty) (θ₁ θ₂ : Nat → Trans) :
    (τ.tsubst θ₁).tsubst θ₂ = τ.tsubst (fun α => (θ₁ α).flatMap θ₂) := by
  induction τ generalizing θ₁ θ₂ with
  | base _ => rfl
  | arr _ _ ih1 ih2 => simp [Ty.tsubst, ih1, ih2]
  | code _ _ ih => simp [Ty.tsubst, Ty.tsubst_mkCode, ih]
  | all _ ih =>
    simp only [Ty.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => simp [upTSubst]
    | succ α => simp [upTSubst, trans_flatMap_map, trans_map_flatMap]
  | allE _ ih =>
    simp only [Ty.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => simp [upTSubst]
    | succ α => simp [upTSubst, trans_flatMap_map, trans_map_flatMap]

theorem Ty.tsubst_tsubst0 (τ : Ty) (B : Trans) (θ : Nat → Trans) :
    (τ.tsubst0 B).tsubst θ = (τ.tsubst (upTSubst θ)).tsubst0 (B.flatMap θ) := by
  simp only [Ty.tsubst0, Ty.tsubst_comp]
  congr 1; funext α
  cases α with
  | zero => simp [singleTSubst, upTSubst]
  | succ α => simp [singleTSubst, upTSubst, trans_flatMap_map]

/-! ### Transition renaming and simultaneous substitution on `Term` -/

/-- Rename transition variables in a term. -/
def Term.tren (ξ : Nat → Nat) : Term → Term
  | .var x => .var x
  | .lam τ M => .lam (τ.tren ξ) (M.tren ξ)
  | .app M N => .app (M.tren ξ) (N.tren ξ)
  | .brk α M => .brk (ξ α) (M.tren ξ)
  | .esc α M => .esc (ξ α) (M.tren ξ)
  | .tlam M => .tlam (M.tren (upRen ξ))
  | .tapp M A => .tapp (M.tren ξ) (A.map ξ)
  | .csp α M => .csp (ξ α) (M.tren ξ)

/-- Simultaneous substitution of transition variables in a term (Fig. 1). -/
def Term.tsubst (θ : Nat → Trans) : Term → Term
  | .var x => .var x
  | .lam τ M => .lam (τ.tsubst θ) (M.tsubst θ)
  | .app M N => .app (M.tsubst θ) (N.tsubst θ)
  | .brk α M => mkBrk (θ α) (M.tsubst θ)
  | .esc α M => mkEsc (θ α) (M.tsubst θ)
  | .tlam M => .tlam (M.tsubst (upTSubst θ))
  | .tapp M A => .tapp (M.tsubst θ) (A.flatMap θ)
  | .csp α M => mkCsp (θ α) (M.tsubst θ)

/-- Substitute transition `A` for the outermost transition variable `0` in `M`. -/
abbrev Term.tsubst0 (M : Term) (A : Trans) : Term := M.tsubst (singleTSubst A)

theorem Term.tren_mkBrk (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkBrk A M).tren ξ = mkBrk (A.map ξ) (M.tren ξ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Term.tren, ih]

theorem Term.tren_mkEsc (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkEsc A M).tren ξ = mkEsc (A.map ξ) (M.tren ξ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.tren, ih]

theorem Term.tren_mkCsp (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkCsp A M).tren ξ = mkCsp (A.map ξ) (M.tren ξ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.tren, ih]

theorem Term.tsubst_mkBrk (θ : Nat → Trans) (A : Trans) (M : Term) :
    (mkBrk A M).tsubst θ = mkBrk (A.flatMap θ) (M.tsubst θ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Term.tsubst, ih]

theorem Term.tsubst_mkEsc (θ : Nat → Trans) (A : Trans) (M : Term) :
    (mkEsc A M).tsubst θ = mkEsc (A.flatMap θ) (M.tsubst θ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.tsubst, ih]

theorem Term.tsubst_mkCsp (θ : Nat → Trans) (A : Trans) (M : Term) :
    (mkCsp A M).tsubst θ = mkCsp (A.flatMap θ) (M.tsubst θ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.tsubst, ih]

theorem Term.tren_id (M : Term) : M.tren id = M := by
  induction M with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, Ty.tren_id, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, ih1, ih2]
  | brk _ _ ih => simp [Term.tren, ih]
  | esc _ _ ih => simp [Term.tren, ih]
  | tlam _ ih => simp [Term.tren, upRen_id, ih]
  | tapp _ _ ih => simp [Term.tren, ih]
  | csp _ _ ih => simp [Term.tren, ih]

theorem Term.tren_comp (M : Term) (ξ₁ ξ₂ : Nat → Nat) :
    (M.tren ξ₁).tren ξ₂ = M.tren (ξ₂ ∘ ξ₁) := by
  induction M generalizing ξ₁ ξ₂ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, Ty.tren_comp, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, ih1, ih2]
  | brk _ _ ih => simp [Term.tren, ih]
  | esc _ _ ih => simp [Term.tren, ih]
  | tlam _ ih => simp [Term.tren, upRen_comp, ih]
  | tapp _ _ ih => simp [Term.tren, List.map_map, ih]
  | csp _ _ ih => simp [Term.tren, ih]

theorem Term.tren_eq_tsubst (M : Term) (ξ : Nat → Nat) :
    M.tren ξ = M.tsubst (fun α => [ξ α]) := by
  induction M generalizing ξ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, Term.tsubst, Ty.tren_eq_tsubst, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.tren, Term.tsubst, ih]
  | esc _ _ ih => simp [Term.tren, Term.tsubst, ih]
  | tlam _ ih =>
    simp only [Term.tren, Term.tsubst, ih]
    congr 2; funext α; cases α <;> rfl
  | tapp _ A ih =>
    simp only [Term.tren, Term.tsubst, ih]
    congr 1
    induction A with
    | nil => rfl
    | cons α A ihA => simp [ihA]
  | csp _ _ ih => simp [Term.tren, Term.tsubst, ih]

theorem Term.tsubst_id (M : Term) : M.tsubst tVar = M := by
  change M.tsubst (fun α => [id α]) = M
  rw [← Term.tren_eq_tsubst, Term.tren_id]

theorem Term.tren_tsubst (M : Term) (θ : Nat → Trans) (ξ : Nat → Nat) :
    (M.tsubst θ).tren ξ = M.tsubst (fun α => (θ α).map ξ) := by
  induction M generalizing θ ξ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, Term.tsubst, Ty.tren_tsubst, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.tsubst, Term.tren_mkBrk, ih]
  | esc _ _ ih => simp [Term.tsubst, Term.tren_mkEsc, ih]
  | tlam _ ih =>
    simp only [Term.tren, Term.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => rfl
    | succ α => simp [upTSubst, upRen, List.map_map]
  | tapp _ _ ih => simp [Term.tren, Term.tsubst, trans_map_flatMap, ih]
  | csp _ _ ih => simp [Term.tsubst, Term.tren_mkCsp, ih]

theorem Term.tsubst_tren (M : Term) (ξ : Nat → Nat) (θ : Nat → Trans) :
    (M.tren ξ).tsubst θ = M.tsubst (fun α => θ (ξ α)) := by
  induction M generalizing ξ θ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tren, Term.tsubst, Ty.tsubst_tren, ih]
  | app _ _ ih1 ih2 => simp [Term.tren, Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.tren, Term.tsubst, ih]
  | esc _ _ ih => simp [Term.tren, Term.tsubst, ih]
  | tlam _ ih =>
    simp only [Term.tren, Term.tsubst, ih]
    congr 2; funext α; cases α <;> rfl
  | tapp _ _ ih => simp [Term.tren, Term.tsubst, trans_flatMap_map, ih]
  | csp _ _ ih => simp [Term.tren, Term.tsubst, ih]

theorem Term.tsubst_comp (M : Term) (θ₁ θ₂ : Nat → Trans) :
    (M.tsubst θ₁).tsubst θ₂ = M.tsubst (fun α => (θ₁ α).flatMap θ₂) := by
  induction M generalizing θ₁ θ₂ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.tsubst, Ty.tsubst_comp, ih]
  | app _ _ ih1 ih2 => simp [Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.tsubst, Term.tsubst_mkBrk, ih]
  | esc _ _ ih => simp [Term.tsubst, Term.tsubst_mkEsc, ih]
  | tlam _ ih =>
    simp only [Term.tsubst, ih]
    congr 2; funext α
    cases α with
    | zero => simp [upTSubst]
    | succ α => simp [upTSubst, trans_flatMap_map, trans_map_flatMap]
  | tapp _ _ ih => simp [Term.tsubst, trans_flatMap_flatMap, ih]
  | csp _ _ ih => simp [Term.tsubst, Term.tsubst_mkCsp, ih]

theorem Term.tsubst_tsubst0 (M : Term) (A : Trans) (θ : Nat → Trans) :
    (M.tsubst0 A).tsubst θ = (M.tsubst (upTSubst θ)).tsubst0 (A.flatMap θ) := by
  simp only [Term.tsubst0, Term.tsubst_comp]
  congr 1; funext α
  cases α with
  | zero => simp [singleTSubst, upTSubst]
  | succ α => simp [singleTSubst, upTSubst, trans_flatMap_map]

/-! ### Term-variable renaming and simultaneous substitution on `Term` -/

/-- Rename term variables in a term. -/
def Term.ren (ξ : Nat → Nat) : Term → Term
  | .var x => .var (ξ x)
  | .lam τ M => .lam τ (M.ren (upRen ξ))
  | .app M N => .app (M.ren ξ) (N.ren ξ)
  | .brk α M => .brk α (M.ren ξ)
  | .esc α M => .esc α (M.ren ξ)
  | .tlam M => .tlam (M.ren ξ)
  | .tapp M A => .tapp (M.ren ξ) A
  | .csp α M => .csp α (M.ren ξ)

/-- Lift a term substitution under one term binder (`λ`). -/
def upSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | x + 1 => (σ x).ren (· + 1)

@[simp] theorem upSubst_zero (σ : Nat → Term) : upSubst σ 0 = .var 0 := rfl
@[simp] theorem upSubst_succ (σ : Nat → Term) (x : Nat) :
    upSubst σ (x + 1) = (σ x).ren (· + 1) := rfl

/-- Shift free transition variables in a term substitution under one transition binder (`Λ`). -/
def shiftTSubst (σ : Nat → Term) : Nat → Term :=
  fun x => (σ x).tren (· + 1)

/-- Simultaneous substitution of term variables in a term. -/
def Term.subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .lam τ M => .lam τ (M.subst (upSubst σ))
  | .app M N => .app (M.subst σ) (N.subst σ)
  | .brk α M => .brk α (M.subst σ)
  | .esc α M => .esc α (M.subst σ)
  | .tlam M => .tlam (M.subst (shiftTSubst σ))
  | .tapp M A => .tapp (M.subst σ) A
  | .csp α M => .csp α (M.subst σ)

/-- Single-variable term substitution environment `[0 := N]`. -/
def singleSubst (N : Term) : Nat → Term
  | 0 => N
  | x + 1 => .var x

@[simp] theorem singleSubst_zero (N : Term) : singleSubst N 0 = N := rfl
@[simp] theorem singleSubst_succ (N : Term) (x : Nat) : singleSubst N (x + 1) = .var x := rfl

/-- Substitute term `N` for the outermost term variable `0` in `M`. -/
abbrev Term.subst0 (M N : Term) : Term := M.subst (singleSubst N)

theorem Term.ren_mkBrk (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkBrk A M).ren ξ = mkBrk A (M.ren ξ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Term.ren, ih]

theorem Term.ren_mkEsc (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkEsc A M).ren ξ = mkEsc A (M.ren ξ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.ren, ih]

theorem Term.ren_mkCsp (ξ : Nat → Nat) (A : Trans) (M : Term) :
    (mkCsp A M).ren ξ = mkCsp A (M.ren ξ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.ren, ih]

theorem Term.subst_mkBrk (σ : Nat → Term) (A : Trans) (M : Term) :
    (mkBrk A M).subst σ = mkBrk A (M.subst σ) := by
  induction A with
  | nil => rfl
  | cons α A ih => simp [Term.subst, ih]

theorem Term.subst_mkEsc (σ : Nat → Term) (A : Trans) (M : Term) :
    (mkEsc A M).subst σ = mkEsc A (M.subst σ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.subst, ih]

theorem Term.subst_mkCsp (σ : Nat → Term) (A : Trans) (M : Term) :
    (mkCsp A M).subst σ = mkCsp A (M.subst σ) := by
  induction A generalizing M with
  | nil => rfl
  | cons α A ih => simp [Term.subst, ih]

theorem Term.ren_id (M : Term) : M.ren id = M := by
  induction M with
  | var _ => rfl
  | lam _ _ ih => simp [Term.ren, upRen_id, ih]
  | app _ _ ih1 ih2 => simp [Term.ren, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, ih]
  | esc _ _ ih => simp [Term.ren, ih]
  | tlam _ ih => simp [Term.ren, ih]
  | tapp _ _ ih => simp [Term.ren, ih]
  | csp _ _ ih => simp [Term.ren, ih]

theorem Term.ren_comp (M : Term) (ξ₁ ξ₂ : Nat → Nat) :
    (M.ren ξ₁).ren ξ₂ = M.ren (ξ₂ ∘ ξ₁) := by
  induction M generalizing ξ₁ ξ₂ with
  | var _ => rfl
  | lam _ _ ih => simp [Term.ren, upRen_comp, ih]
  | app _ _ ih1 ih2 => simp [Term.ren, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, ih]
  | esc _ _ ih => simp [Term.ren, ih]
  | tlam _ ih => simp [Term.ren, ih]
  | tapp _ _ ih => simp [Term.ren, ih]
  | csp _ _ ih => simp [Term.ren, ih]

/-! ### Cross-sort commutation laws -/

theorem Term.ren_tren (M : Term) (ξt ξv : Nat → Nat) :
    (M.tren ξt).ren ξv = (M.ren ξv).tren ξt := by
  induction M generalizing ξt ξv with
  | var _ => rfl
  | lam _ _ ih => simp [Term.ren, Term.tren, ih]
  | app _ _ ih1 ih2 => simp [Term.ren, Term.tren, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, Term.tren, ih]
  | esc _ _ ih => simp [Term.ren, Term.tren, ih]
  | tlam _ ih => simp [Term.ren, Term.tren, ih]
  | tapp _ _ ih => simp [Term.ren, Term.tren, ih]
  | csp _ _ ih => simp [Term.ren, Term.tren, ih]

theorem Term.ren_tsubst (M : Term) (θ : Nat → Trans) (ξv : Nat → Nat) :
    (M.tsubst θ).ren ξv = (M.ren ξv).tsubst θ := by
  induction M generalizing θ ξv with
  | var _ => rfl
  | lam _ _ ih => simp [Term.ren, Term.tsubst, ih]
  | app _ _ ih1 ih2 => simp [Term.ren, Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, Term.tsubst, Term.ren_mkBrk, ih]
  | esc _ _ ih => simp [Term.ren, Term.tsubst, Term.ren_mkEsc, ih]
  | tlam _ ih => simp [Term.ren, Term.tsubst, ih]
  | tapp _ _ ih => simp [Term.ren, Term.tsubst, ih]
  | csp _ _ ih => simp [Term.ren, Term.tsubst, Term.ren_mkCsp, ih]

theorem Term.ren_eq_subst (M : Term) (ξ : Nat → Nat) :
    M.ren ξ = M.subst (fun x => .var (ξ x)) := by
  induction M generalizing ξ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.ren, Term.subst, ih]
    congr 2; funext x; cases x <;> rfl
  | app _ _ ih1 ih2 => simp [Term.ren, Term.subst, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, Term.subst, ih]
  | esc _ _ ih => simp [Term.ren, Term.subst, ih]
  | tlam _ ih =>
    simp only [Term.ren, Term.subst, ih]
    rfl
  | tapp _ _ ih => simp [Term.ren, Term.subst, ih]
  | csp _ _ ih => simp [Term.ren, Term.subst, ih]

theorem Term.subst_id (M : Term) : M.subst Term.var = M := by
  change M.subst (fun x => .var (id x)) = M
  rw [← Term.ren_eq_subst, Term.ren_id]

theorem Term.ren_subst (M : Term) (σ : Nat → Term) (ξ : Nat → Nat) :
    (M.subst σ).ren ξ = M.subst (fun x => (σ x).ren ξ) := by
  induction M generalizing σ ξ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.ren, Term.subst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [upSubst, Term.ren_comp]; rfl
  | app _ _ ih1 ih2 => simp [Term.ren, Term.subst, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, Term.subst, ih]
  | esc _ _ ih => simp [Term.ren, Term.subst, ih]
  | tlam _ ih =>
    simp only [Term.ren, Term.subst, ih]
    congr 2; funext x
    simp [shiftTSubst, Term.ren_tren]
  | tapp _ _ ih => simp [Term.ren, Term.subst, ih]
  | csp _ _ ih => simp [Term.ren, Term.subst, ih]

theorem Term.subst_ren (M : Term) (ξ : Nat → Nat) (σ : Nat → Term) :
    (M.ren ξ).subst σ = M.subst (fun x => σ (ξ x)) := by
  induction M generalizing ξ σ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.ren, Term.subst, ih]
    congr 2; funext x; cases x <;> rfl
  | app _ _ ih1 ih2 => simp [Term.ren, Term.subst, ih1, ih2]
  | brk _ _ ih => simp [Term.ren, Term.subst, ih]
  | esc _ _ ih => simp [Term.ren, Term.subst, ih]
  | tlam _ ih =>
    simp only [Term.ren, Term.subst, ih]
    rfl
  | tapp _ _ ih => simp [Term.ren, Term.subst, ih]
  | csp _ _ ih => simp [Term.ren, Term.subst, ih]

theorem Term.tren_subst (M : Term) (σ : Nat → Term) (ξt : Nat → Nat) :
    (M.subst σ).tren ξt = (M.tren ξt).subst (fun x => (σ x).tren ξt) := by
  induction M generalizing σ ξt with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.tren, Term.subst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [upSubst, Term.ren_tren]
  | app _ _ ih1 ih2 => simp [Term.tren, Term.subst, ih1, ih2]
  | brk _ _ ih => simp [Term.tren, Term.subst, ih]
  | esc _ _ ih => simp [Term.tren, Term.subst, ih]
  | tlam _ ih =>
    simp only [Term.tren, Term.subst, ih]
    congr 2; funext x
    simp [shiftTSubst, Term.tren_comp]; rfl
  | tapp _ _ ih => simp [Term.tren, Term.subst, ih]
  | csp _ _ ih => simp [Term.tren, Term.subst, ih]

theorem Term.subst_comp (M : Term) (σ₁ σ₂ : Nat → Term) :
    (M.subst σ₁).subst σ₂ = M.subst (fun x => (σ₁ x).subst σ₂) := by
  induction M generalizing σ₁ σ₂ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.subst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [upSubst, Term.subst_ren, Term.ren_subst]
  | app _ _ ih1 ih2 => simp [Term.subst, ih1, ih2]
  | brk _ _ ih => simp [Term.subst, ih]
  | esc _ _ ih => simp [Term.subst, ih]
  | tlam _ ih =>
    simp only [Term.subst, ih]
    congr 2; funext x
    simp [shiftTSubst, Term.tren_subst]
    rfl
  | tapp _ _ ih => simp [Term.subst, ih]
  | csp _ _ ih => simp [Term.subst, ih]

theorem Term.tsubst_subst (M : Term) (σ : Nat → Term) (θ : Nat → Trans) :
    (M.subst σ).tsubst θ = (M.tsubst θ).subst (fun x => (σ x).tsubst θ) := by
  induction M generalizing σ θ with
  | var _ => rfl
  | lam _ _ ih =>
    simp only [Term.subst, Term.tsubst, ih]
    congr 2; funext x
    cases x with
    | zero => rfl
    | succ x => simp [upSubst, Term.ren_tsubst]
  | app _ _ ih1 ih2 => simp [Term.subst, Term.tsubst, ih1, ih2]
  | brk _ _ ih => simp [Term.subst, Term.tsubst, Term.subst_mkBrk, ih]
  | esc _ _ ih => simp [Term.subst, Term.tsubst, Term.subst_mkEsc, ih]
  | tlam _ ih =>
    simp only [Term.subst, Term.tsubst, ih]
    congr 2; funext x
    simp [shiftTSubst, Term.tsubst_tren, Term.tren_tsubst, upTSubst]
  | tapp _ _ ih => simp [Term.subst, Term.tsubst, ih]
  | csp _ _ ih => simp [Term.subst, Term.tsubst, Term.subst_mkCsp, ih]

theorem Term.subst_subst0 (M N : Term) (σ : Nat → Term) :
    (M.subst0 N).subst σ = (M.subst (upSubst σ)).subst0 (N.subst σ) := by
  simp only [Term.subst0, Term.subst_comp]
  congr 1; funext x
  cases x with
  | zero => rfl
  | succ x => simp [singleSubst, upSubst, Term.subst_ren, Term.subst_id, Term.subst]

theorem Term.tsubst_subst0 (M N : Term) (θ : Nat → Trans) :
    (M.subst0 N).tsubst θ = (M.tsubst θ).subst0 (N.tsubst θ) := by
  simp only [Term.subst0, Term.tsubst_subst]
  congr 1; funext x
  cases x <;> rfl

theorem Term.subst_tsubst0 (M : Term) (A : Trans) (σ : Nat → Term) :
    (M.tsubst0 A).subst σ = (M.subst (shiftTSubst σ)).tsubst0 A := by
  rw [Term.tsubst0, Term.tsubst0, Term.tsubst_subst]
  congr 1; funext x
  simp [shiftTSubst, Term.tsubst_tren, singleTSubst, Term.tsubst_id]

end LambdaCSP
