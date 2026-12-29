/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Set Finset

/-- **The exact composite testing risk is one minus the convex-hull variation distance.**
On a finite observation alphabet, let $A,B$ be nonempty finite families of probability laws.
A test chooses the second hypothesis with probability $t(x)\in[0,1]$. The least uniform
upper bound achievable for its sum of errors $E_p t+E_q(1-t)$ over $p\in A,q\in B$ is
$1-\operatorname{TV}(p_*,q_*)$. The pair $(p_*,q_*)$ minimizes total variation over the two
convex hulls, where total variation is half the sum of absolute mass differences. A single
randomized test attains the error bound simultaneously for all original pairs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.2.1, (32.28) and the paragraph after it, p. 612. The display gives the
minimax value $1-\operatorname{TV}$ between the convex hulls of the product laws, and the text
states that an optimal test attains it, built from a closest pair of mixtures attaining that
distance when such a pair exists. This is the case $n=1$ on a finite alphabet. That a closest pair
exists when both families are finite is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem composite_minimax_variation {X : Type*} [Fintype X] (A B : Set (X → ℝ))
    (af : A.Finite) (bf : B.Finite) (an : A.Nonempty) (bn : B.Nonempty)
    (ap : ∀ p ∈ A, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1)
    (bp : ∀ p ∈ B, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1) :
    let tv := fun (p q : X → ℝ) => (∑ x, |p x - q x|) / 2
    let risk := fun (t p q : X → ℝ) => ∑ x : X, (p x * t x + q x * (1 - t x))
    ∃ p ∈ convexHull ℝ A, ∃ q ∈ convexHull ℝ B,
      (∀ u ∈ convexHull ℝ A, ∀ v ∈ convexHull ℝ B, tv p q ≤ tv u v) ∧
      IsLeast {r | ∃ t ∈ Set.Icc (0 : X → ℝ) 1, ∀ u ∈ A, ∀ v ∈ B, risk t u v ≤ r}
        (1 - tv p q) := by
  classical
  intro tv risk
  let T := Set.Icc (0 : X → ℝ) 1
  let C := convexHull ℝ A ×ˢ convexHull ℝ B
  let F := fun (t : X → ℝ) (z : (X → ℝ) × (X → ℝ)) => ∑ i, t i*(z.1 i-z.2 i)
  have unitSum : Convex ℝ {p : X → ℝ | ∑ i, p i = 1} := by
    intro p hp q hq a b _ _ hab
    change (∑ i, (a*p i+b*q i)) = 1
    rw [sum_add_distrib,← mul_sum,← mul_sum,show (∑ i,p i)=1 from hp,
      show (∑ i,q i)=1 from hq]; linarith
  have na p (hp : p ∈ convexHull ℝ A) : ∑ i,p i=1 :=
    convexHull_min (fun p hp => (ap p hp).2) unitSum hp
  have nb p (hp : p ∈ convexHull ℝ B) : ∑ i,p i=1 :=
    convexHull_min (fun p hp => (bp p hp).2) unitSum hp
  have ca := convex_convexHull ℝ A; have cb := convex_convexHull ℝ B
  have ct : Convex ℝ T := convex_Icc _ _
  have cc : Convex ℝ C := ca.prod cb
  have cn : C.Nonempty := (an.mono (subset_convexHull ℝ A)).prod (bn.mono (subset_convexHull ℝ B))
  have f1 z (a b : ℝ) (t u : X → ℝ) : F (a • t+b • u) z = a*F t z+b*F u z := by
    dsimp [F]; simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have f2 t (a b : ℝ) (z v : (X → ℝ) × (X → ℝ)) :
      F t (a • z+b • v) = a*F t z+b*F t v := by
    dsimp [F]; simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have cx z : ConvexOn ℝ T (fun t => F t z) := ⟨ct,fun t _ u _ a b _ _ _ => (f1 z a b t u).le⟩
  have cy t : ConcaveOn ℝ C (F t) := ⟨cc,fun z _ v _ a b _ _ _ => (f2 t a b z v).ge⟩
  obtain ⟨t,ht,z,hz,saddle⟩ := Sion.exists_isSaddlePointOn (f := F)
    (show T.Nonempty from ⟨0,le_rfl,by intro i; exact zero_le_one⟩) ct isCompact_Icc
    (fun z _ => by
      have cont : Continuous (fun t => F t z) := by dsimp [F]; fun_prop
      exact cont.continuousOn.lowerSemicontinuousOn)
    (fun z _ => (cx z).quasiconvexOn) cc cn
    ((af.isCompact_convexHull ℝ).prod (bf.isCompact_convexHull ℝ))
    (fun t _ => (show Continuous (F t) by dsimp [F]; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun t _ => (cy t).quasiconcaveOn)
  have nh y (hy : y ∈ C) : ∑ i, (y.1 i - y.2 i) = 0 := by
    rw [sum_sub_distrib,na _ hy.1,
      nb _ hy.2,sub_self]
  let best := fun (y : (X → ℝ) × (X → ℝ)) i => if y.1 i ≤ y.2 i then (1:ℝ) else 0
  have valid y : best y ∈ T := ⟨fun i => by dsimp [best]; split <;> norm_num,
    fun i => by dsimp [best]; split <;> norm_num⟩
  have low u (hu : u ∈ T) y : F (best y) y ≤ F u y := by
    apply sum_le_sum; intro i _; dsimp [best]; split <;> rename_i h
    · exact mul_le_mul_of_nonpos_right (show u i ≤ 1 from hu.2 i) (sub_nonpos.mpr h)
    · exact (zero_mul _).trans_le (mul_nonneg (hu.1 i) (by linarith))
  have value y (hy : y ∈ C) : F (best y) y = -tv y.1 y.2 := by
    have e i : best y i*(y.1 i-y.2 i) = ((y.1 i-y.2 i)-|y.1 i-y.2 i|)/2 := by
      dsimp [best]; split <;> rename_i h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonneg (by linarith)]; ring
    dsimp only [F,tv]
    simp_rw [e,← sum_div,sum_sub_distrib]
    have h := nh y hy
    rw [sum_sub_distrib] at h
    linarith
  have eq : F t z = -tv z.1 z.2 := le_antisymm ((saddle _ (valid z) z hz).trans_eq (value z hz))
    ((value z hz).symm.trans_le (low _ ht _))
  have re t y (hy : y ∈ C) : risk t y.1 y.2=1+F t y := by
    have e i : y.1 i*t i+y.2 i*(1-t i)=y.2 i+t i*(y.1 i-y.2 i) := by ring
    dsimp [risk,F]; simp_rw [e,sum_add_distrib,nb _ hy.2]
  refine ⟨z.1,hz.1,z.2,hz.2,?_,⟨⟨t,ht,?_⟩,?_⟩⟩
  · intro p hp q hq; have h1 := saddle t ht (p,q) ⟨hp,hq⟩; have h2 := low t ht (p,q)
    rw [eq] at h1; rw [value (p,q) ⟨hp,hq⟩] at h2; linarith
  · intro u hu v hv; have h : (u,v) ∈ C := ⟨subset_convexHull ℝ _ hu,subset_convexHull ℝ _ hv⟩
    rw [re t (u,v) h]; linarith [saddle t ht (u,v) h]
  · rintro r ⟨u,hu,h⟩
    have le : C ⊆ {y | F u y ≤ r-1} := by
      rw [show C=convexHull ℝ (A ×ˢ B) from (convexHull_prod (R := ℝ) _ _).symm]
      apply convexHull_min
      · intro y hy; have := h y.1 hy.1 y.2 hy.2
        rw [re u y ⟨subset_convexHull ℝ _ hy.1,subset_convexHull ℝ _ hy.2⟩] at this
        exact (le_sub_iff_add_le).mpr (by linarith)
      · intro z hz v hv a b ha hb hab; change F u _ ≤ _; rw [f2]
        exact (add_le_add (mul_le_mul_of_nonneg_left hz ha)
          (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,hab,one_mul])
    have h' := saddle u hu z hz; have h'' : F u z ≤ r-1 := le hz; linarith

end InformationTheory
