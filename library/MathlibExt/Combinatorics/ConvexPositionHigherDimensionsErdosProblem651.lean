/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Convex position in higher dimensions (Erdős Problem 651)

Erdős Problem 651: let `f_k(n)` denote the smallest integer such that any `f_k(n)` points in general
position in `ℝᵏ` contain `n` which determine a convex polyhedron. Is it true that `f_k(n) > (1 +
c_k)^n` for some constant `c_k > 0`?
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.LinearAlgebra.GeneralPosition
import MathlibExt.Combinatorics.ConvexPosition3D.ConvexBlockBound
import MathlibExt.Combinatorics.ConvexPosition3D.SimultaneousCuts
import MathlibExt.Combinatorics.ConvexPosition3D.Subexponential

@[expose] public section

namespace MathlibExt.Combinatorics.ConvexPositionHigherDimensionsErdosProblem651Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #651, https://www.erdosproblems.com/651.
UnsolvedMath record UM-30006970 (`EP-651`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

General position is MathlibExt's `IsGeneralPosition ℝ k` (any at most `k + 1` of the points are
affinely independent); `n` points
determine a convex polyhedron when they are in convex position (`ConvexIndependent`: none lies in
the convex hull of the others). The question is for each dimension `k ≥ 2` (`k = 2` is the
Erdős-Szekeres setting), and `f_k(n) > (1 + c_k)^n` is required only for all large `n`, a weaker
claim whose refutation is stronger.
-/

/-- **Convex position threshold.** For natural numbers $k$ and $n$, $f_k(n)$ is the least natural
number $m$ such that every set of $m$ points of $\mathbb{R}^k$ in general position (any at most
$k + 1$ of them affinely independent) contains $n$ points in convex position (none of them in the
convex hull of the others). If there is no such $m$, then $f_k(n) = 0$.

For $k \ge 2$ such an $m$ exists by the Erdős-Szekeres theorem. -/
noncomputable def convexPositionThreshold (k n : ℕ) : ℕ :=
  sInf {m | ∀ P : Finset (EuclideanSpace ℝ (Fin k)), P.card = m →
    IsGeneralPosition ℝ k ((↑) : P → EuclideanSpace ℝ (Fin k)) →
    ∃ S ⊆ P, S.card = n ∧ ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin k))}

/-- **Erdős Problem 651: exponential growth of convex position thresholds.** For natural numbers
$k$ and $n$ let $f_k(n)$ be the least $m$ such that every set of $m$ points of $\mathbb{R}^k$ in
general position (any at most $k + 1$ of them affinely independent) contains $n$ points in convex
position (none of them in the convex hull of the others), with $f_k(n) = 0$ if there is no such
$m$. The claim is that for every $k \ge 2$ there is a real $c > 0$ with $(1 + c)^n < f_k(n)$ for
all sufficiently large $n$.

Erdős asked for a constant $c_k > 0$ with $f_k(n) > (1 + c_k)^n$; requiring this only for all
large $n$ makes the claim weaker and its refutation stronger. -/
def convexPositionThresholdExponential : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    (1 + c) ^ n < (convexPositionThreshold k n : ℝ)

/--
**Negation of Erdős Problem 651, as a statement to prove.**
For natural numbers $k$ and $n$ let $f_k(n)$ be the least $m$ such that every set of $m$ points of
$\mathbb{R}^k$ in general position (any at most $k + 1$ of them affinely independent) contains $n$
points in convex position (none of them in the convex hull of the others), with $f_k(n) = 0$ if
there is no such $m$. The statement that it is not the case that for every $k \ge 2$ there is a real
$c > 0$ with $(1 + c)^n < f_k(n)$ for all sufficiently large $n$.

Pohoata and Zakharov proved $f_d(n) = 2^{o(n)}$ for every $d \ge 3$.

The Erdős problem database (teorth/erdosproblems, `data/problems.yaml` at commit
`5b5a9d2e7a22f04d66590a1a666d89fa15043d7c`, entry 651) lists the status of Erdős Problem 651 as
"disproved (Lean)".

As of 7 December 2026, `convexPositionThresholdExponential_refuted` is proved in C. Pohoata and D.
Zakharov, Convex polytopes from fewer points, Duke Math. J. 174 (2025), no. 3, 449–471, Theorem 1.1
(read in arXiv:2208.04878v1); not proved here.

Source: T. F. Bloom, Erdős Problems, Problem #651, https://www.erdosproblems.com/651; resolution:
C. Pohoata and D. Zakharov, Convex polytopes from fewer points, Duke Math. J. 174 (2025), no. 3,
449–471, https://doi.org/10.1215/00127094-2024-0034, first posted as arXiv:2208.04878 (2022),
https://arxiv.org/abs/2208.04878, whose abstract states ES_d(n) = 2^{o(n)} for all d ≥ 3, ES_d(n)
being the least number such that any ES_d(n) points in general position in ℝ^d contain n points in
convex position; status:
https://github.com/teorth/erdosproblems/blob/5b5a9d2e7a22f04d66590a1a666d89fa15043d7c/data/problems.yaml.
-/
public theorem convexPositionThresholdExponential_refuted :
    ¬ convexPositionThresholdExponential := by
  intro h
  apply ConvexPosition3D.not_exponential_of_block_bounds (convexPositionThreshold 3) _
    (h 3 (by decide))
  intro L
  obtain ⟨C, _, hC⟩ := ConvexPosition3D.exists_convex_block_bound L
  refine ⟨C, fun m ↦ Nat.sInf_le ?_⟩
  intro P hP hgp
  let e := (Finset.equivFinOfCardEq hP).symm.toEmbedding
  let p := Subtype.val ∘ e
  obtain ⟨S, hs, hn, hc⟩ := hC m p (Subtype.val_injective.comp e.injective)
    (ConvexPosition3D.generalPosition_comp hgp e)
  refine ⟨S, ?_, hn, hc⟩
  intro z hz
  obtain ⟨i, rfl⟩ := hs hz
  exact (e i).property

end MathlibExt.Combinatorics.ConvexPositionHigherDimensionsErdosProblem651Wanted
