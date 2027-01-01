/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.Geometry.EndpointContractions

/-!
# Four-dimensional motion of planar centers

For planar endpoint configurations $p$ and $q$ with $q$ an endpoint contraction of $p$,
the cosine–sine interpolation through $\mathbb{R}^4$ is analytic, joins $(p_i, 0)$ to
$(q_i, 0)$, and keeps every pairwise distance nonincreasing.

## References

* K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
  plane*, §2, Lemma 1 and formula (3), https://doi.org/10.1515/crll.2002.101.
-/

@[expose] public section

open MathlibExt.Geometry.EndpointContractionsWanted

namespace WantedExt.Geometry.FourDimensionalMotionWanted

/-- **Four-dimensional motion of planar centers.** Let $p = (p_1, \dots, p_N)$ and
$q = (q_1, \dots, q_N)$ be configurations of $N$ labeled points in the plane such that $q$
is an endpoint contraction of $p$: every distance between matching labels in $q$ is at most
the corresponding distance in $p$. Regard the plane as $\mathbb{R}^2 \times \{0\}$ in
$\mathbb{R}^4$. With midpoints $m_i = (p_i + q_i)/2$ and half-differences
$d_i = (p_i - q_i)/2$, the paths $x_i(t) = (m_i + \cos(\pi t)\, d_i,\ \sin(\pi t)\, d_i)$
for $0 \le t \le 1$ are analytic, join $x_i(0) = (p_i, 0)$ to $x_i(1) = (q_i, 0)$, and every
pairwise distance $\|x_i(t) - x_j(t)\|$ is nonincreasing in $t$.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, §2, Lemma 1 and formula (3), specialized to planar endpoints,
https://doi.org/10.1515/crll.2002.101. -/
public theorem_wanted fourDimensionalMotionOfPlanarCenters
    {N : ℕ} (p q : Fin N → EuclideanSpace ℝ (Fin 2))
    (h : (endpointContraction N 2).val p q) :
    let m : Fin N → EuclideanSpace ℝ (Fin 2) := fun i => (2 : ℝ)⁻¹ • (p i + q i);
    let d : Fin N → EuclideanSpace ℝ (Fin 2) := fun i => (2 : ℝ)⁻¹ • (p i - q i);
    let x : Fin N → ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun i t => WithLp.toLp 2 (Fin.append (m i + Real.cos (Real.pi * t) • d i)
        (Real.sin (Real.pi * t) • d i));
    (∀ i, AnalyticOn ℝ (x i) (Set.Icc (0 : ℝ) 1))
      ∧ (∀ i, x i 0 = WithLp.toLp 2 (Fin.append (p i) (0 : EuclideanSpace ℝ (Fin 2))))
      ∧ (∀ i, x i 1 = WithLp.toLp 2 (Fin.append (q i) (0 : EuclideanSpace ℝ (Fin 2))))
      ∧ ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        s ≤ t → ‖x i t - x j t‖ ≤ ‖x i s - x j s‖

end WantedExt.Geometry.FourDimensionalMotionWanted
