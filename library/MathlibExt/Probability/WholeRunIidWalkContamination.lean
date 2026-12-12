/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary traffic in a mixture with whole iid runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §2.3.1, independent draws, p. 24. Vadhan discusses
independent samples and finite walk transitions. The whole-trajectory mixture and its two- and
three-site identifiability criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.WholeRunIidWalkContamination

/-- **Two-site traffic in a mixture of whole walks and independent samples.** With
probability $r$ use the walk's stationary traffic $F$, otherwise draw each site from the
same marginal $p$ independently. The decision is made once for the whole observed run.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §2.3.1, independent draws, p. 24. Vadhan models
finite walks and independent sampling. Their whole-run mixture is defined here. -/
def pair {I : Type*} (p : I → ℝ) (F : I → I → ℝ) (r : ℝ) (i j : I) :=
  r*F i j+(1-r)*p i*p j

/-- **Three-site weight when the recording mode is shared by both steps.** In stationary
Markov walk mode with positive site masses, divide the product of the two adjacent
traffic entries by the middle mass. In iid mode the three masses multiply. This need
not be the triple law of the mixed two-site kernel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §2.3.1, independent draws, p. 24. Vadhan composes
walk transitions. The shared-mode three-site readout is defined here. -/
noncomputable def triple {I : Type*} (p : I → ℝ) (F : I → I → ℝ) (r : ℝ) (i j k : I) :=
  r*(F i j*F j k/p j)+(1-r)*p i*p j*p k

/-- **One informative adjacent pair of edges fixes the whole-run mixing fraction.**
Fix positive site masses and nonzero mixing fractions. In the probabilistic application
the traffic tables have those stationary marginals and the fractions are probabilities.
Two models match all pair and triple readings precisely when their departures from iid
traffic rescale inversely with their fractions, and either their fractions coincide or
no middle site has both a nonzero incoming and a nonzero outgoing departure. Consequently
one adjacent informative pair forces equality of both parameters and both traffic tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §2.3.1, independent draws, p. 24. Vadhan studies
finite walks. The rescaling and its exact exceptional support condition are proved here. -/
theorem fibers {I : Type*} (p : I → ℝ) (F G : I → I → ℝ) (r s : ℝ) (hp : ∀ j, 0 < p j)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    let D := fun i j ↦ F i j-p i*p j
    let same := (∀ i j,pair p F r i j=pair p G s i j) ∧
      ∀ i j k,triple p F r i j k=triple p G s i j k
    (same ↔ (∀ i j,G i j=p i*p j+(r/s)*D i j) ∧
      (r=s ∨ ∀ i j k,D i j=0 ∨ D j k=0)) ∧
      (same → ∀ i j k,D i j≠0 → D j k≠0 → r=s ∧ F=G) := by
  classical
  intro D same
  have edge i j : pair p F r i j=pair p G s i j ↔ G i j=p i*p j+(r/s)*D i j := by
    unfold pair; dsimp [D]; field_simp [hs]; constructor <;> intro h <;> linear_combination -h
  have path (fit : ∀ i j,G i j=p i*p j+(r/s)*D i j) i j k :
      triple p F r i j k=triple p G s i j k ↔ (s-r)*D i j*D j k=0 := by
    have eq : (triple p F r i j k-triple p G s i j k)*(s*p j)=r*((s-r)*D i j*D j k) := by
      dsimp only [triple]; rw [fit i j,fit j k]; dsimp only [D]
      field_simp [hs,(hp j).ne']; ring
    rw [← sub_eq_zero,← mul_eq_zero_iff_right (mul_ne_zero hs (hp j).ne'),eq,
      mul_eq_zero_iff_left hr]
  have fwd (same' : same) := fun i j ↦ (edge i j).mp (same'.1 i j)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; refine ⟨fwd h,?_⟩; by_cases z : r=s; · exact Or.inl z
    right; intro i j k; have eq := (path (fwd h) i j k).mp (h.2 i j k)
    rcases mul_eq_zero.mp eq with left|right
    · exact Or.inl ((mul_eq_zero.mp left).resolve_left (sub_ne_zero.mpr (Ne.symm z)))
    · exact Or.inr right
  · rintro ⟨fit,case⟩; refine ⟨fun i j ↦ (edge i j).mpr (fit i j),?_⟩
    intro i j k; apply (path fit i j k).mpr
    rcases case with z|h; · simp [z]
    rcases h i j k with z|z <;> simp [z]
  · intro h i j k a b; have eq := (path (fwd h) i j k).mp (h.2 i j k)
    have e := (mul_eq_zero.mp eq).resolve_right b
    have z := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right a)
    refine ⟨z.symm,?_⟩; funext i j; rw [fwd h i j,z,div_self hr,one_mul]
    dsimp only [D]; ring

end MathlibExt.Probability.WholeRunIidWalkContamination
