# lambda-csp-lean

A standalone [Lean 4](https://lean-lang.org/) formalization of the typed multi-stage calculus $\lambda^{\triangleright\%}$ from:

> Yuichiro Hanada and Atsushi Igarashi.
> **On Cross-Stage Persistence in Multi-Stage Programming.**
> *International Symposium on Functional and Logic Programming (FLOPS 2014)*, revised May 2019.
> ([PDF](https://www.fos.kuis.kyoto-u.ac.jp/~igarashi/papers/pdf/csp-flops2014.pdf))

## Overview

$\lambda^{\triangleright\%}$ extends Tsukada and Igarashi's modal multi-stage calculus $\lambda^{\triangleright}$ with an explicit cross-stage persistence (CSP) construct $\%_\alpha M$ and distinguishes two kinds of transition variables ($\forall\alpha.\tau$ vs. $\forall^\varepsilon\alpha.\tau$) so that the type system statically guarantees **Type-Safe Residualization** alongside standard type safety, strong normalization, and confluence.

This formalization has no external Lean dependencies (pure Lean 4 core).

## Formalization Design

- **Binding representation:** Two-sorted unscoped de Bruijn indices (`Nat` for term variables bound by $\lambda$, and a separate `Nat` namespace for transition variables bound by $\forall$, $\forall^\varepsilon$, and $\Lambda$).
- **Simultaneous substitution:** Both sorts use parallel renaming and simultaneous substitution in the $\sigma$-calculus / Autosubst style. Transitions are represented as `Trans := List Nat`, so transition substitution on transitions is `List.flatMap`, and iterated stage operators ($\triangleright_A$, $\blacktriangleright_A$, $\blacktriangleleft_A$, $\%_A$) are defined via `foldr` / `foldl` to capture the forward and reversed expansions in Fig. 1.
- **Functional contexts:** Typing contexts $\Gamma$ and $\forall^\varepsilon$-variable sets $\Delta$ will be represented as functions (`Nat → Option (Ty × Trans)` and `Nat → Prop`), eliminating freshness side conditions and allowing $\Gamma^{-\alpha}$ in Type-Safe Residualization to filter entries without shifting de Bruijn indices.

## Structure & Progress

| Module | Paper Reference | Contents / Theorems | Status |
| --- | --- | --- | --- |
| `LambdaCSP/Syntax.lean` | §3.1–3.2, Fig. 1 | Types, terms, transitions, iterated stage operators, two-sorted renaming & simultaneous substitution, algebraic laws | Done |
| `LambdaCSP/Typing.lean` | §3.3–3.4, Fig. 2–3 | Subtyping (`<:`), typing (`Γ; Δ ⊢^A M : τ`), **Lemma 1** (Substitution Lemma) | Planned |
| `LambdaCSP/Reduction.lean` | §3.2, §3.4 | Full reduction (`→`), **Theorem 1** (Subject Reduction) | Planned |
| `LambdaCSP/Confluence.lean` | §3.4 | Parallel reduction & complete development, **Theorem 3** (Confluence) | Planned |
| `LambdaCSP/StrongNorm.lean` | §3.4 | Erasure to STLC, non-$\beta$ termination, STLC strong normalization, **Theorem 2** (Strong Normalization) | Planned |
| `LambdaCSP/Staged.lean` | §4, Fig. 4 | Staged values, redexes, evaluation contexts, staged reduction (`→_s`), **Theorem 4** (`→_s ⊆ →`), **Theorem 5** (Unique Decomposition), **Theorem 6** (Progress), **Theorem 7** (Type-Safe Residualization) | Planned |

## Building

Requires [elan](https://github.com/leanprover/elan) (the Lean version is pinned in `lean-toolchain`):

```sh
lake build
```

## License

MIT License. See [LICENSE](LICENSE).
