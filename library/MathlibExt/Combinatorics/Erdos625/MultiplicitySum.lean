/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

/-- **Summing factorial weights of multiplicities.** Let $U$ be a finite set of types and
$L$ any finite collection of distinct multisets supported on $U$. For rates $z_u\ge0$ on $U$,
$\sum_{l\in L}\prod_{u\in U} z_u^{l_u}/l_u!\le\exp(\sum_{u\in U}z_u)$, where $l_u$ is the
multiplicity of $u$ in $l$. The empty multiset has weight one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem sum_multiplicity_weights {K : Type*} [DecidableEq K] (U : Finset K)
    (L : Finset (Multiset K)) (z : K → ℝ) (hz : ∀ u ∈ U, 0 ≤ z u)
    (hs : ∀ l ∈ L, l.toFinset ⊆ U) :
    (∑ l ∈ L, ∏ u ∈ U, z u ^ l.count u / (l.count u).factorial) ≤ exp (∑ u ∈ U, z u) := by
  classical
  let d := L.sup Multiset.card
  let f (l : Multiset K) (i : U) := l.count i.val
  let w (i : U) (t : ℕ) := z i.val ^ t / (t.factorial : ℝ)
  let T := Fintype.piFinset (fun _ : U => range (d + 1))
  have hi : Set.InjOn f L := by
    intro l hl r hr he; apply Multiset.ext.mpr; intro u
    by_cases hu : u ∈ U
    · exact congrFun he ⟨u, hu⟩
    · rw [Multiset.count_eq_zero_of_notMem (fun h => hu (hs l hl (Multiset.mem_toFinset.mpr h))),
        Multiset.count_eq_zero_of_notMem (fun h => hu (hs r hr (Multiset.mem_toFinset.mpr h)))]
  have ht : L.image f ⊆ T := by
    intro g hg; obtain ⟨l, hl, rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr; intro i
    exact mem_range.mpr (Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (le_sup hl)))
  have hw (i : U) (t : ℕ) : 0 ≤ w i t :=
    div_nonneg (pow_nonneg (hz _ i.property) _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ g ∈ T, ∏ i : U, w i (g i) := sum_le_sum_of_injOn f hi ht (fun l _ => by
      rw [prod_coe_sort U (fun i => z i ^ l.count i / (l.count i).factorial)])
      (fun g _ _ => prod_nonneg fun i _ => hw i (g i))
    _ = ∏ i : U, ∑ t ∈ range (d + 1), w i t := (prod_univ_sum _ _).symm
    _ ≤ ∏ i : U, exp (z i.val) := prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => hw i t)
      (fun i _ => sum_le_exp_of_nonneg (hz _ i.property) (d + 1))
    _ = _ := by rw [prod_coe_sort U (fun i => exp (z i)), exp_sum]

end SimpleGraph.BoundedColoring
