/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.AlgebraicGeometry.ArakelovGromovInequality

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.LocalGromovWanted

open MeasureTheory MetaMathlibExt
open scoped BigOperators

/-- **Local Gromov inequality.** Let $n,l \in \mathbb{N}$ and $a>b>c>0$ be real numbers.
Let $U,V,W \subseteq \mathbb{C}^n$ be the open balls about the origin of radii $a,b,c$ for
the Euclidean norm $|z|=(\sum_{j=1}^n |z_j|^2)^{1/2}$. Present a family of holomorphic line
bundles $\bar H_1,\ldots,\bar H_l$ with smooth Hermitian metrics in a common finite
holomorphic coordinate cover of $U$, and let $\Omega$ be a smooth positive volume form on $U$.
For each $i$, fix a nowhere-vanishing holomorphic section $\omega_i$ of $H_i$ on $U$.
There is a constant $C>0$, depending only on these fixed data, such that for every $p>0$,
every nonnegative integer multidegree $(m_1,\ldots,m_l)$, and every holomorphic section
$s$ of $m_1H_1+\cdots+m_lH_l$ on $U$,
$$\sup_{x\in W}|s|_{(m_1,\ldots,m_l)}^p(x)
\le C\lceil p\rceil^{2n}(m_1+\cdots+m_l+1)^{2n}
\int_V |s|_{(m_1,\ldots,m_l)}^p\,\Omega.$$
Here the norm is that of the tensor product metric, and $\lceil p\rceil$ is the least integer
at least $p$.

Source: A. Moriwaki, *Continuity of volumes on arithmetic varieties*, J. Algebraic Geom.
18 (2009), 407–457, [arXiv:math/0612269v2](https://arxiv.org/abs/math/0612269v2),
Conventions and terminology 1–2 and Lemma 1.1.1, pp. 4–7. -/
theorem_wanted local_gromov_sup_pow_le_integral
    (n k l : ℕ) (a b c : ℝ) (hab : b < a) (hbc : c < b) (hc : 0 < c)
    (U : TopologicalSpace.Opens (Fin n → ℂ))
    (hU : (U : Set (Fin n → ℂ)) =
      {z | ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ < a})
    (𝒰 : Gromov.ChartCover n k U)
    (Ω : Gromov.PositiveVolume 𝒰) (H : Gromov.HermitianLines 𝒰 l)
    (ω : (i : Fin l) → Gromov.Section H (Pi.single i 1))
    (hω : ∀ (i : Fin l) (x : U), (ω i).pointwiseNorm x ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ), 0 < p →
      ∀ (m : Fin l → ℕ) (s : Gromov.Section H m),
        sSup ((fun x : U ↦ Real.rpow (s.pointwiseNorm x) p) ''
          {x : U | ‖(WithLp.toLp 2 (x : Fin n → ℂ) : EuclideanSpace ℂ (Fin n))‖ < c}) ≤
        C * (⌈p⌉ : ℝ) ^ (2 * n) * ((∑ i, (m i : ℝ)) + 1) ^ (2 * n) *
          ∫ x in {x : U |
            ‖(WithLp.toLp 2 (x : Fin n → ℂ) : EuclideanSpace ℂ (Fin n))‖ < b},
            Real.rpow (s.pointwiseNorm x) p ∂Ω.measure

end WantedExt.AlgebraicGeometry.LocalGromovWanted
