/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real ProbabilityTheory MeasureTheory Metric Filter Set
open scoped Topology

private lemma tube (E : Finset ℝ) :
    Tendsto (fun e : ℝ => (gaussianReal 0 1).real (⋃ x ∈ E, ball x (e/2))/e)
      (𝓝[>] 0) (𝓝 (∑ x ∈ E,gaussianPDFReal 0 1 x)) := by
  let μ := gaussianReal 0 1
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  let F := fun x : ℝ => cdf μ x
  have one x : Tendsto (fun e : ℝ => μ.real (ball x (e/2))/e) (𝓝[>] 0)
      (𝓝 (gaussianPDFReal 0 1 x)) := by
    let g := fun e : ℝ => F (x+e/2)-F (x-e/2)
    have d : HasDerivAt g (gaussianPDFReal 0 1 x) 0 := by
      have plus := ((hasDerivAt_id (0:ℝ)).div_const 2).const_add x
      have minus := ((hasDerivAt_id (0:ℝ)).div_const 2).const_sub x
      have h := ((hasDerivAt_stdNormal_cdf _).comp 0 plus).sub
        ((hasDerivAt_stdNormal_cdf _).comp 0 minus)
      convert h using 1
      · rfl
      · simp; ring
    have l := d.tendsto_slope_zero_right
    apply l.congr'; filter_upwards [self_mem_nhdsWithin] with e (he : 0<e)
    have h : x-e/2≤x+e/2 := by linarith
    rw [Real.ball_eq_Ioo,measureReal_congr Ioo_ae_eq_Ioc, ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]
    simp [g,F,cdf_eq_real,div_eq_mul_inv]; ring
  have pair : ∀ᶠ e : ℝ in 𝓝[>] 0, (↑E : Set ℝ).PairwiseDisjoint (fun x => ball x (e/2)) := by
    have h (x y : E) : ∀ᶠ e : ℝ in 𝓝[>] 0, x≠y →
        Disjoint (ball x.val (e/2)) (ball y.val (e/2)) := by
      by_cases ne : x=y
      · simp [ne]
      · have pos : 0<dist x.val y.val := dist_pos.mpr (fun q => ne (Subtype.ext q))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with e he _
        apply ball_disjoint_ball; linarith
    filter_upwards [eventually_all.mpr (fun x => eventually_all.mpr (h x))] with e he
    intro x hx y hy ne; apply he ⟨x,hx⟩ ⟨y,hy⟩; exact fun q => ne (congrArg Subtype.val q)
  apply (tendsto_finsetSum E fun x _ => one x).congr'; filter_upwards [pair] with e h
  rw [measureReal_biUnion_finset h (fun _ _ => measurableSet_ball),Finset.sum_div]

/-- **The Gaussian boundary-tube limit for an interval test counts its endpoints.**
Take the union of a finite family of pairwise disjoint closed intervals of positive
length on the real line. Under the standard normal law, the mass within distance less
than $\varepsilon/2$ of the topological boundary, divided by $\varepsilon$, tends to the
sum of the normal densities at the endpoints as $\varepsilon$ decreases to zero. The
endpoint set is empty when no intervals are used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 11.50, p. 345, and Exercise 11.16, p. 372, which asks to justify
the sum of endpoint densities for Gaussian interval unions. The symmetric boundary-tube limit
(11.13), p. 344, is proved here; the general equivalence with the rotation-sensitivity
definition is not reproved. -/
theorem gaussian_interval_boundaries {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (len : ∀ i ∈ s, a i < b i) (dis : (↑s : Set ι).PairwiseDisjoint fun i => Icc (a i) (b i)) :
    let U := ⋃ i ∈ s, Icc (a i) (b i)
    let E := s.biUnion (fun i => {a i,b i})
    frontier U = (↑E : Set ℝ) ∧
      Tendsto (fun e : ℝ => (gaussianReal 0 1).real (⋃ x ∈ frontier U, ball x (e / 2)) / e)
        (𝓝[>] 0) (𝓝 (∑ x ∈ E, gaussianPDFReal 0 1 x)) := by
  classical
  intro U E
  have bd (t : Finset ι) (sub : t⊆s) : frontier (⋃ j∈t,Icc (a j) (b j))=
      (↑(t.biUnion fun i => {a i,b i}) : Set ℝ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have ti : i∈s := sub (Finset.mem_insert_self ..)
      have ts : t⊆s := (Finset.subset_insert i t).trans sub
      let V := ⋃ j∈t,Icc (a j) (b j)
      have closed : IsClosed V := t.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc)
      have sep : Disjoint (Icc (a i) (b i)) V := by
        apply Set.disjoint_left.mpr; intro x hx h; obtain ⟨j,hj⟩ := mem_iUnion.mp h
        obtain ⟨jt,hh⟩ := mem_iUnion.mp hj
        exact Set.disjoint_left.mp (dis ti (ts jt) (fun eq => hi (eq ▸ jt))) hx hh
      have front : frontier (Icc (a i) (b i) ∪ V)=frontier (Icc (a i) (b i)) ∪ frontier V := by
        rw [(isClosed_Icc.union closed).frontier_eq,isClosed_Icc.frontier_eq,closed.frontier_eq,
          interior_union_of_disjoint_closure (by
            simpa [isClosed_Icc.closure_eq,closed.closure_eq] using sep)]
        have hv : interior V ⊆ V := interior_subset
        have ha : interior (Icc (a i) (b i)) ⊆ Icc (a i) (b i) := interior_subset
        have ne := Set.disjoint_left.mp sep; ext x; simp only [Set.mem_sdiff,Set.mem_union]; grind
      simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left,Finset.biUnion_insert,Finset.coe_union]
      rw [front,frontier_Icc (len i ti).le,ih ts]; simp
  have h : frontier U=(↑E : Set ℝ) := bd s (Finset.Subset.rfl); exact ⟨h,by rw [h]; exact tube E⟩

end MathlibExt.Complexity
