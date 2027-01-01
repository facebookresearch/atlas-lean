/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.RE
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Super pr-sparse sets

For a computable set `A ⊆ ℕ` and a computable function `f` that is strictly increasing, `A` is
super pr-sparse via `f` when `A` is not primitive recursive, the graph of `f` is primitive
recursive, `A` lies in the range of `f` and some machine for the characteristic function of `A`
halts on the input `f x` within `f (x + 1)` steps, and `f (n + 1)` eventually exceeds `p (f n)` for
each primitive recursive `p`. The machine model is Mathlib's multi-stack Turing machines
(`Turing.TM2Computable`) on the binary encoding `Computability.encodeNat` of numbers, and a step
is one transition of the machine; the source fixes no machine model.

## Main definitions

* `MetaMathlibExt.IsSuperPrSparseVia A f`: `A` is super pr-sparse via `f`.
* `MetaMathlibExt.IsSuperPrSparse A`: `A` is super pr-sparse via some function.

## Main results

* `isSuperPrSparseVia_iff`, `isSuperPrSparse_iff`: the definitions unfolded.

## References

* B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
  primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074
  (not read; unverified); read in arXiv:2311.15253v1, titled there *A note on the degree
  structure of primitive recursive m-reducibility*: Section 3, Definition 3.1 (p. 3).
-/

public section

namespace MetaMathlibExt

/-- **Super pr-sparse sets via a function.** For a set `A ⊆ ℕ` and `f : ℕ → ℕ`, the set `A` is
super pr-sparse via `f` when `A` is computable, `f` is computable and strictly increasing, and:

1. `A` is not primitive recursive;
2. the graph `{(x, y) : f x = y}` of `f` is primitive recursive;
3. `A ⊆ range f`, and some multi-stack Turing machine `M` (`Turing.TM2Computable`, on the binary
   encoding `Computability.encodeNat` of numbers) computes the characteristic function `χ_A` of
   `A` and, for every `x`, halts on the input `f x` within `f (x + 1)` steps, the steps being
   the transitions of `M` in its run `M.outputsFun (f x)`;
4. for every primitive recursive function `p` there is `n₀` with `p (f n) < f (n + 1)` for all
   `n ≥ n₀`.

Here `χ_A n` is `1` for `n ∈ A` and `0` otherwise.

Source: the ATLAS roadmap page *Super pr-sparse sets*; B. S. Kalmurzayev, N. A. Bazhenov and
A. M. Iskakov, *Undecidability of the degree structure of primitive recursive m-reducibility*,
Journal of Logic and Computation 35(4) (2025), exae074 (not read; unverified); read in
arXiv:2311.15253v1, titled there *A note on the degree structure of primitive recursive
m-reducibility*: Section 3, Definition 3.1 (p. 3). -/
def IsSuperPrSparseVia (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ComputablePred (· ∈ A) ∧ Computable f ∧ StrictMono f ∧
    ¬ PrimrecPred (· ∈ A) ∧
    PrimrecRel (fun x y : ℕ ↦ f x = y) ∧
    (A ⊆ Set.range f ∧
      ∃ M : Turing.TM2Computable Computability.encodeNat Computability.encodeNat (A.indicator 1),
        ∀ x, (M.outputsFun (f x)).steps ≤ f (x + 1)) ∧
    ∀ p : ℕ → ℕ, Primrec p → ∃ n₀, ∀ n ≥ n₀, p (f n) < f (n + 1)

/-- **Super pr-sparse sets via a function, unfolded.** For `A ⊆ ℕ` and `f : ℕ → ℕ`, the set `A`
is super pr-sparse via `f` exactly when `A` is computable, `f` is computable and strictly
increasing, `A` is not primitive recursive, the graph of `f` is primitive recursive, `A ⊆ range f`
and some multi-stack Turing machine computing `χ_A` halts on the input `f x` within `f (x + 1)`
steps for every `x`, and every primitive recursive `p` has `p (f n) < f (n + 1)` for
all large `n`.

Source: derived here, from the definition. -/
theorem isSuperPrSparseVia_iff {A : Set ℕ} {f : ℕ → ℕ} :
    IsSuperPrSparseVia A f ↔
      ComputablePred (· ∈ A) ∧ Computable f ∧ StrictMono f ∧
        ¬ PrimrecPred (· ∈ A) ∧
        PrimrecRel (fun x y : ℕ ↦ f x = y) ∧
        (A ⊆ Set.range f ∧
          ∃ M : Turing.TM2Computable Computability.encodeNat Computability.encodeNat
              (A.indicator 1),
            ∀ x, (M.outputsFun (f x)).steps ≤ f (x + 1)) ∧
        ∀ p : ℕ → ℕ, Primrec p → ∃ n₀, ∀ n ≥ n₀, p (f n) < f (n + 1) := by
  rfl

/-- **Super pr-sparse sets.** A set `A ⊆ ℕ` is super pr-sparse when it is super pr-sparse via some
function `f : ℕ → ℕ`, in the sense of `MetaMathlibExt.IsSuperPrSparseVia`, which asks `f` to be
computable and strictly increasing.

Source: the ATLAS roadmap page *Super pr-sparse sets*; B. S. Kalmurzayev, N. A. Bazhenov and
A. M. Iskakov, *Undecidability of the degree structure of primitive recursive m-reducibility*,
Journal of Logic and Computation 35(4) (2025), exae074 (not read; unverified); read in
arXiv:2311.15253v1: Section 3, Definition 3.1 (p. 3). -/
def IsSuperPrSparse (A : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, IsSuperPrSparseVia A f

/-- **Super pr-sparse sets, unfolded.** A set `A ⊆ ℕ` is super pr-sparse exactly when it is super
pr-sparse via some function `f : ℕ → ℕ`.

Source: derived here, from the definition. -/
theorem isSuperPrSparse_iff {A : Set ℕ} :
    IsSuperPrSparse A ↔ ∃ f : ℕ → ℕ, IsSuperPrSparseVia A f := by
  rfl

end MetaMathlibExt
