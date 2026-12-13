# lambda-csp-lean

A standalone [Lean 4](https://lean-lang.org/) formalization of the typed multi-stage calculus $`\lambda^{\triangleright\%}`$ from:

> Yuichiro Hanada and Atsushi Igarashi.
> **On Cross-Stage Persistence in Multi-Stage Programming.**
> *International Symposium on Functional and Logic Programming (FLOPS 2014)*, revised May 2019.
> ([PDF](https://www.fos.kuis.kyoto-u.ac.jp/~igarashi/papers/pdf/csp-flops2014.pdf))

## Overview

$`\lambda^{\triangleright\%}`$ extends Tsukada and Igarashi's modal multi-stage calculus $`\lambda^{\triangleright}`$ with an explicit cross-stage persistence (CSP) construct $`\%_\alpha M`$ and distinguishes two kinds of transition variables ($`\forall\alpha.\tau`$ vs. $`\forall^\varepsilon\alpha.\tau`$) so that the type system statically guarantees **Type-Safe Residualization** alongside standard type safety, strong normalization, and confluence.

All main metatheoretic results in the paper (**Lemma 1** and **Theorems 1–7**, plus determinism of staged reduction) are mechanized with **zero `sorry`s** and **no external Lean dependencies** (pure Lean 4 core).

## Theorem Index

| Paper Result | Lean 4 Declaration | Module |
| --- | --- | --- |
| Lemma 1(1) (Subtyping Substitution) | `LambdaCSP.Subty.tsubst0` | [`LambdaCSP/Typing.lean`](LambdaCSP/Typing.lean) |
| Lemma 1(2) (Term Substitution) | `LambdaCSP.Typing.subst0` | [`LambdaCSP/Typing.lean`](LambdaCSP/Typing.lean) |
| Lemma 1(3) (Transition Substitution, $`\alpha \notin \Delta`$) | `LambdaCSP.Typing.tsubst0_gen` | [`LambdaCSP/Typing.lean`](LambdaCSP/Typing.lean) |
| Lemma 1(4) (Transition Substitution, $`\alpha \in \Delta`$) | `LambdaCSP.Typing.tsubst0_genE` | [`LambdaCSP/Typing.lean`](LambdaCSP/Typing.lean) |
| Theorem 1 (Subject Reduction) | `LambdaCSP.subject_reduction` | [`LambdaCSP/Reduction.lean`](LambdaCSP/Reduction.lean) |
| Theorem 2 (Strong Normalization) | `LambdaCSP.strong_normalization`, `LambdaCSP.strong_normalization_no_inf` | [`LambdaCSP/StrongNorm.lean`](LambdaCSP/StrongNorm.lean) |
| Theorem 3 (Confluence) | `LambdaCSP.confluence` | [`LambdaCSP/Confluence.lean`](LambdaCSP/Confluence.lean) |
| Theorem 4 ($`\longrightarrow_s \subseteq \longrightarrow`$) | `LambdaCSP.stagedStep_to_step` | [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) |
| Determinism of Staged Reduction | `LambdaCSP.stagedStep_deterministic` | [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) |
| Theorem 5 (Unique Decomposition) | `LambdaCSP.unique_decomposition` | [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) |
| Theorem 6 (Progress) | `LambdaCSP.progress` | [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) |
| Theorem 7 (Type-Safe Residualization) | `LambdaCSP.type_safe_residualization` | [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) |

## Formalization Design

- **Binding representation:** Two-sorted unscoped de Bruijn indices (`Nat` for term variables bound by $`\lambda`$, and a separate `Nat` namespace for transition variables bound by $`\forall`$, $`\forall^\varepsilon`$, and $`\Lambda`$).
- **Simultaneous substitution:** Both sorts use parallel renaming and simultaneous substitution in the $`\sigma`$-calculus / Autosubst style. Transitions are represented as `Trans := List Nat`, so transition substitution on transitions is `List.flatMap`, and iterated stage operators ($`\triangleright_A`$, $`\blacktriangleright_A`$, $`\blacktriangleleft_A`$, $`\%_A`$) are defined via `foldr` / `foldl` to capture the forward and reversed expansions in Fig. 1.
- **Functional contexts:** Typing contexts $`\Gamma`$ and $`\forall^\varepsilon`$-variable sets $`\Delta`$ are represented as functions (`Ctx := Nat → Option (Ty × Trans)` and `TCtx := Nat → Prop`). This eliminates freshness side conditions, unifies Lemma 1(3)–(4) and transition renaming/weakening into a single `Typing.tsubst` lemma, and lets `Ctx.dropStage` ($`\Gamma^{-\alpha}`$) filter entries without shifting de Bruijn indices.

### Notable Mechanization Details

- **Confluence (Theorem 3):** Because transition substitution $`[\alpha := A]`$ expands a single $`\blacktriangleleft_\alpha\blacktriangleright_\alpha`$ redex into an iterated cancellation $`\blacktriangleleft_A\blacktriangleright_A`$, `Confluence.lean` uses a Hindley-Rosen decomposition into orthogonal escape-bracket cancellation (`StepEB`) and parallel $`\beta/\beta_\Lambda`$ reduction (`Par₂`, proved confluent via Takahashi's complete development `cd₂`), then proves commutation between `StepsEB` and `Par₂s`.
- **Strong Normalization (Theorem 2):** Following the paper, `StrongNorm.lean` proves SN for a self-contained STLC via Tait's reducibility candidates, erases all staging annotations to STLC, and proves termination of non-$`\beta`$ steps ($`\beta_\Lambda`$ and $`\blacktriangleleft\blacktriangleright`$) via the lexicographic measure `(numTApp M, termSize M)`.
- **Staged Semantics (Theorems 4–7):** Following Fig. 4, the $`\alpha`$-redex is restricted to $`\blacktriangleleft_\alpha\blacktriangleright_\alpha v^\alpha`$ (so Unique Decomposition holds strictly), and `StagedStep A` is indexed by the outer stage `A` (so determinism holds unconditionally). For Type-Safe Residualization, the stage-dropping lemma `typing_dropStage` is generalized to arbitrary values $`N \in V^{\alpha A}`$ under any $`\Delta`$ with $`\alpha \notin \Delta`$.

## Module Structure

| Module | Paper Reference | Contents |
| --- | --- | --- |
| [`LambdaCSP/Syntax.lean`](LambdaCSP/Syntax.lean) | §3.1–3.2, Fig. 1 | Types, terms, transitions, iterated stage operators, two-sorted renaming & simultaneous substitution, algebraic laws |
| [`LambdaCSP/Typing.lean`](LambdaCSP/Typing.lean) | §3.3–3.4, Fig. 2–3 | Subtyping (`<:`), syntax-directed inversion, typing (`Γ; Δ ⊢^A M : τ`), **Lemma 1** |
| [`LambdaCSP/Reduction.lean`](LambdaCSP/Reduction.lean) | §3.2, §3.4 | Full reduction (`Step`, `Steps`), **Theorem 1** |
| [`LambdaCSP/Confluence.lean`](LambdaCSP/Confluence.lean) | §3.4 | Hindley-Rosen split (`StepEB` + `Par₂`), complete development, **Theorem 3** |
| [`LambdaCSP/StrongNorm.lean`](LambdaCSP/StrongNorm.lean) | §3.4 | Self-contained STLC SN, erasure translation, non-$`\beta`$ measure, **Theorem 2** |
| [`LambdaCSP/Staged.lean`](LambdaCSP/Staged.lean) | §4, Fig. 4 | Staged values, redexes, evaluation contexts, staged reduction, **Theorems 4–7** |

## Building

Requires [elan](https://github.com/leanprover/elan) (the Lean version is pinned in `lean-toolchain`):

```sh
lake build
```

## License

MIT License. See [LICENSE](LICENSE).
