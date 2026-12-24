/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.LocalGlobalReducedTraceSets

/-!
# The Hasse principle for the reduced-trace sets

For $a, b \in \mathbb{Q}^\times$ with $a > 0$ or $b > 0$, the set $S_{a,b}$ of reduced traces of the
elements of reduced norm $1$ of the quaternion algebra $H_{a,b}$ is
$\mathbb{Q} \cap \bigcap_p S_{a,b}(\mathbb{Q}_p)$, the intersection running over all primes $p$
(`Rat.reducedTraceSet_eq_setOf_forall_padic`).
-/

public section

namespace Rat

open QuaternionAlgebra

-- The local-global principle `Rat.mem_reducedTraceSet_iff_forall_local` asks for the real place
-- as well, and there `S_{a,b}(ℝ) = ℝ` since `a > 0` or `b > 0`
-- (`QuaternionAlgebra.reducedTraceSet_real_eq_univ`).

/-- **Hasse principle for the reduced-trace sets.** Let $a, b \in \mathbb{Q}^\times$ with $a > 0$ or
$b > 0$. Then $S_{a,b} = \mathbb{Q} \cap \bigcap_p S_{a,b}(\mathbb{Q}_p)$, the intersection running
over all primes $p$, with $\mathbb{Q} \subseteq \mathbb{Q}_p$: a rational number $s$ lies in
$S_{a,b}$ if and only if $s \in S_{a,b}(\mathbb{Q}_p)$ for every prime $p$.

This is Rat.mem_reducedTraceSet_iff_forall_local with its real condition removed by
QuaternionAlgebra.reducedTraceSet_real_eq_univ, since $S_{a,b}(\mathbb{R}) = \mathbb{R}$ when
$a > 0$ or $b > 0$.

Source: as stated on the repository page
[Hasse principle for the reduced-trace sets](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Logic/model-theory/defining-the-integers-in-the-rationals/poonen-s-universal-existential-definition/hasse-principle-for-reduced-trace-sets.md),
which credits B. Poonen, *Characterizing integers among rational numbers with a
universal-existential formula*, Amer. J. Math. 131 (2009), no. 3, 675–682, author's version with
the corrections of April 15, 2019 (Lemma 2.2, p. 3) (not read; unverified). -/
theorem reducedTraceSet_eq_setOf_forall_padic {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : 0 < a ∨ 0 < b) :
    reducedTraceSet ℚ a b =
      {s : ℚ | ∀ (p : ℕ) [Fact p.Prime],
        (s : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p])} := by
  have hreal : reducedTraceSet ℝ (a : ℝ) (b : ℝ) = Set.univ :=
    reducedTraceSet_real_eq_univ (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab)
  refine Set.ext fun s => (mem_reducedTraceSet_iff_forall_local ha hb s).trans ?_
  rw [hreal]
  exact and_iff_right (Set.mem_univ _)

end Rat
