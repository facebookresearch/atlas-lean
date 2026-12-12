/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LieMarkovClosure

@[expose] public section

open Matrix

/-!
# Multiplicatively closed Markov models form Lie algebras

A continuous-time Markov model on `k` states is a set of rate matrices: real `k × k` matrices
with zero column sums and nonnegative off-diagonal entries. Sumner's theorem says that, for a
model cut out by polynomial equations in a minimal way, closure under nonnegative scaling
together with closure of the scaled logarithms of products of its substitution matrices implies
that the polynomial locus `R` equals the real span of the rate matrices of the model, and that this
span is a Lie algebra of matrices. This is proved in
`Domains.Biology.Phylogenetics.LieMarkovClosure.multiplicativeClosure_lie`, whose closure condition
also covers products with a conditionally convergent logarithm series. Two statements are asked for
here:

* `multiplicative_closure_forces_lie_algebra`, the same conclusion from a weaker condition, which
  only speaks of products whose logarithm series converges unconditionally (the proof of
  `multiplicativeClosure_lie` applies its condition to such products only);
* `minimality_is_needed`, a two-state example showing that the equality of `R` and the span can fail
  without the minimality requirement. The span in the example is still a Lie algebra,
  one-dimensional and abelian.

The source states its Theorem 1 as an equivalence. Its argument for the converse applies the
Baker–Campbell–Hausdorff formula, which covers products near the identity, and the converse is false
for either closure condition: by `cycle_log_hasSum` and `cycle_log_not_mem_span` in the same module,
the logarithm series of a single `e^Q` of a three-state cycle model converges unconditionally to a
matrix outside the span, although that span is a commutative Lie algebra.

## Source

J. G. Sumner, "Multiplicatively closed Markov models must form Lie algebras", *ANZIAM Journal*
59 (2018), 240, doi:10.21914/anziamj.v59i0.12028; read in the preprint arXiv:1704.01418v2
(v1 has no minimality clause), Section 2, for the minimality requirement of Property 0 and the
definition of the scaled logarithms, and Theorem 1.
-/

namespace WantedExt.Biology.Phylogenetics.LieMarkovClosureWanted

open Domains.Biology.Phylogenetics.LieMarkovClosure

/-- **Multiplicative closure of a Markov model forces a Lie algebra** (Theorem 1 of the source, in
the direction its proof settles).

Let `R` be a set of real `k × k` matrices with zero column sums that is cut out by finitely many
polynomial equations in the entries, and let `C` be the set of rate matrices in `R`, those with
nonnegative off-diagonal entries. Let `R` be minimal: no smaller set cut out in this way contains
`C` (`MinimalRateModel`). Suppose that `C` is closed under multiplication by nonnegative reals.
Suppose also that, for every product `M` of matrices `e^Q` with `Q ∈ C` (the identity included, as
the empty product) whose logarithm series `∑_{n ≥ 1} (-1)^(n+1) (M - 1)^n / n` converges
unconditionally, with sum `L`, all multiples `s L` with `s ≥ 0` lie in `R`. Then `R` is the real
span of `C`, and that span is closed under the commutator `Q Q' - Q' Q`, so it is a real Lie algebra
of matrices. These are the Lie Markov models.

The condition on logarithms asks that the matrices `s L` satisfy the polynomial equations of the
model even when they are not rate matrices; it is not closure of `{e^Q : Q ∈ C}` under products. It
says nothing about products whose series converges only conditionally, whereas `LogClosed` in
`multiplicativeClosure_lie` covers these too. -/
theorem_wanted multiplicative_closure_forces_lie_algebra
    (k : ℕ) (C R : Set (Matrix (Fin k) (Fin k) ℝ)) (hm : MinimalRateModel C R)
    (scale : ∀ Q ∈ C, ∀ s : ℝ, 0 ≤ s → s • Q ∈ C)
    (hl : ∀ M ∈ Submonoid.closure (NormedSpace.exp '' C), ∀ L,
      HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • (M - 1) ^ n) L →
        ∀ s : ℝ, 0 ≤ s → s • L ∈ R) :
    R = (Submodule.span ℝ C : Set (Matrix (Fin k) (Fin k) ℝ)) ∧
      ∀ Q ∈ Submodule.span ℝ C, ∀ Q' ∈ Submodule.span ℝ C,
        Q * Q' - Q' * Q ∈ Submodule.span ℝ C

/-- **Minimality cannot be dropped** (the page's counterexample to the theorem without the
minimality clause). On two states take the matrices `M` with zero column sums and
`M₀₁² = M₁₀²` for `R`, cut out by one polynomial equation, and the rate matrices in `R` for `R⁺`.
Then `R⁺` is closed under nonnegative scaling and its scaled logarithms lie in `R`, yet `R` is not
the span of `R⁺`, which consists of the matrices with zero column sums and `M₀₁ = M₁₀`. Only the
minimality of `R` fails. The source does not prove this example; it gives the analogous planar one
(Section 2). -/
theorem_wanted minimality_is_needed :
    ∃ R Rplus : Set (Matrix (Fin 2) (Fin 2) ℝ),
      R = {M | (∀ j, ∑ i, M i j = 0) ∧ M 0 1 ^ 2 = M 1 0 ^ 2} ∧
        Rplus = R ∩ {M | ProbabilityTheory.IsRateMatrix M.transpose} ∧
        AlgebraicLocus R ∧
        (∀ Q ∈ Rplus, ∀ α : ℝ, 0 ≤ α → α • Q ∈ Rplus) ∧
        LogClosed Rplus R ∧
        (Submodule.span ℝ Rplus : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
          {M | (∀ j, ∑ i, M i j = 0) ∧ M 0 1 = M 1 0} ∧
        R ≠ (Submodule.span ℝ Rplus : Set (Matrix (Fin 2) (Fin 2) ℝ))

end WantedExt.Biology.Phylogenetics.LieMarkovClosureWanted
