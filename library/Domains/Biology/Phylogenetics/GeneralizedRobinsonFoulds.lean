/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The generalized Robinson–Foulds distance

The Robinson–Foulds distance counts the clusters that only one of two trees has. The generalized
Robinson–Foulds distance weighs them: a cluster of one tree that the other tree does not have
contributes the average size of its symmetric difference with the clusters of the other tree. The
sum of these averages is divided by the number of clusters that at least one of the trees has. The
two trees need not have the same taxa.

As in `Domains.Biology.Phylogenetics.RobinsonFouldsLCA`, a rooted phylogenetic tree with no unary
node is encoded by its clusters, a hierarchy on its set of taxa
(`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`). The taxa of each tree form a finite set
of elements of a common type.

## Main definitions

* `grfDist`: the generalized Robinson–Foulds distance of two families of clusters.

## Main results

* `grfDist_metric`: the generalized Robinson–Foulds distance is a metric on rooted phylogenetic
  trees.

## Implementation notes

The private lemmas prove the metric axioms for the finite nonempty sets of points of any metric.
Here the points are clusters, and the distance of two clusters is the size of their symmetric
difference.

## References

* M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for phylogenetic
  trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.1,
  <https://doi.org/10.1089/cmb.2021.0342>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.GeneralizedRobinsonFoulds

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open scoped symmDiff

section AverageDistance

variable {β : Type*} [DecidableEq β] {d : β → β → ℝ} {f g : β → ℝ} {A B C W : Finset β}

-- The sum defining `grfDist`, for any distance `d` between points.
private noncomputable def avgDist (d : β → β → ℝ) (A B : Finset β) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B \ A, d x y / (#(A ∪ B) * #A)) +
    ∑ x ∈ A \ B, ∑ y ∈ B, d x y / (#(A ∪ B) * #B)

private theorem avgDist_nonneg (hd : ∀ x y, 0 ≤ d x y) (A B : Finset β) : 0 ≤ avgDist d A B :=
  add_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => div_nonneg (hd x y) (by positivity))
    (sum_nonneg fun x _ => sum_nonneg fun y _ => div_nonneg (hd x y) (by positivity))

private theorem avgDist_comm (hcomm : ∀ x y, d x y = d y x) (A B : Finset β) :
    avgDist d A B = avgDist d B A := by
  rw [avgDist, avgDist, add_comm, union_comm B A]
  congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hcomm]

private theorem eq_zero_of_avgDist_eq_zero (hd : ∀ x y, 0 ≤ d x y) (h : avgDist d A B = 0)
    {x y : β} (hx : x ∈ A) (hxB : x ∉ B) (hy : y ∈ B) : d x y = 0 := by
  have hnonneg (s : Finset β) (x y : β) : 0 ≤ d x y / (#(A ∪ B) * #s : ℝ) :=
    div_nonneg (hd x y) (by positivity)
  have hsum := ((add_eq_zero_iff_of_nonneg
    (sum_nonneg fun x _ => sum_nonneg fun y _ => hnonneg A x y)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => hnonneg B x y)).1 h).2
  have hterm := (sum_eq_zero_iff_of_nonneg fun y _ => hnonneg B x y).1
    ((sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hnonneg B x y).1 hsum x
      (mem_sdiff.2 ⟨hx, hxB⟩)) y hy
  have hu : (#(A ∪ B) : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero_of_mem (mem_union_left B hx)
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero_of_mem hy
  exact (div_eq_zero_iff.1 hterm).resolve_right (mul_ne_zero hu hb)

private theorem avgDist_eq_zero_iff (hd : ∀ x y, 0 ≤ d x y) (hcomm : ∀ x y, d x y = d y x)
    (heq : ∀ x y, d x y = 0 → x = y) (hA : A.Nonempty) (hB : B.Nonempty) :
    avgDist d A B = 0 ↔ A = B := by
  refine ⟨fun h => Subset.antisymm (fun x hx => ?_) (fun y hy => ?_), fun h => by
    simp [h, avgDist]⟩
  · by_contra hxB
    obtain ⟨y, hy⟩ := hB
    exact hxB (heq x y (eq_zero_of_avgDist_eq_zero hd h hx hxB hy) ▸ hy)
  · by_contra hyA
    obtain ⟨x, hx⟩ := hA
    rw [avgDist_comm hcomm] at h
    exact hyA (heq y x (eq_zero_of_avgDist_eq_zero hd h hy hyA hx) ▸ hx)

-- The average of `f x + g y`, completed by the common points of `A` and `B`, is the sum of the
-- average of `f` over `A` and that of `g` over `B`.
private theorem avgDist_add (f g : β → ℝ) (hA : A.Nonempty) (hB : B.Nonempty) :
    avgDist (fun x y => f x + g y) A B + (∑ x ∈ A ∩ B, (f x + g x)) / #(A ∪ B) =
      (∑ x ∈ A, f x) / #A + (∑ y ∈ B, g y) / #B := by
  have ha : (#A : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  have hu : (#(A ∪ B) : ℝ) ≠ 0 := by exact_mod_cast hA.inl.card_ne_zero
  have hf : ∑ x ∈ A \ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
    rw [add_comm]; exact sum_inter_add_sum_sdiff A B f
  have hg : ∑ x ∈ B \ A, g x + ∑ x ∈ A ∩ B, g x = ∑ x ∈ B, g x := by
    rw [add_comm, inter_comm]; exact sum_inter_add_sum_sdiff B A g
  have hAB : (#(A \ B) : ℝ) = #(A ∪ B) - #B := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast card_sdiff_add_card A B
  have hBA : (#(B \ A) : ℝ) = #(A ∪ B) - #A := by
    rw [eq_sub_iff_add_eq, union_comm]; exact_mod_cast card_sdiff_add_card B A
  have h₁ : ∑ x ∈ A, ∑ y ∈ B \ A, (f x + g y) / (#(A ∪ B) * #A : ℝ) =
      (#(B \ A) * (∑ x ∈ A, f x) + #A * ∑ y ∈ B \ A, g y) / (#(A ∪ B) * #A) := by
    simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have h₂ : ∑ x ∈ A \ B, ∑ y ∈ B, (f x + g y) / (#(A ∪ B) * #B : ℝ) =
      (#B * (∑ x ∈ A \ B, f x) + #(A \ B) * ∑ y ∈ B, g y) / (#(A ∪ B) * #B) := by
    simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [avgDist, h₁, h₂, sum_add_distrib, ← hf, ← hg, hAB, hBA]
  field_simp
  ring

private theorem avgDist_mono {e : β → β → ℝ} (h : ∀ x y, d x y ≤ e x y) :
    avgDist d A B ≤ avgDist e A B := by
  unfold avgDist
  gcongr <;> exact h _ _

private theorem add_le_avgDist (hself : ∀ x, d x x = 0) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x y, f x + g y ≤ d x y) :
    (∑ x ∈ A, f x) / #A + (∑ y ∈ B, g y) / #B ≤ avgDist d A B := by
  have hdiag : (∑ x ∈ A ∩ B, (f x + g x)) / (#(A ∪ B) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun x _ => (h x x).trans_eq (hself x))
      (Nat.cast_nonneg _)
  linarith [avgDist_add f g hA hB, avgDist_mono (A := A) (B := B) h]

private theorem avgDist_le_add (hself : ∀ x, d x x = 0) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x y, d x y ≤ f x + g y) :
    avgDist d A B ≤ (∑ x ∈ A, f x) / #A + (∑ y ∈ B, g y) / #B := by
  have hdiag : 0 ≤ (∑ x ∈ A ∩ B, (f x + g x)) / (#(A ∪ B) : ℝ) :=
    div_nonneg (sum_nonneg fun x _ => (hself x).symm.trans_le (h x x)) (Nat.cast_nonneg _)
  linarith [avgDist_add f g hA hB, avgDist_mono (A := A) (B := B) h]

-- The average distance of a point of `A` and a point of `B` when each of the two sets that contains
-- the point `w` uses `w` itself.
private noncomputable def distAt (d : β → β → ℝ) (A B : Finset β) (w : β) : ℝ :=
  if w ∈ A then if w ∈ B then 0 else (∑ y ∈ B, d w y) / #B
  else if w ∈ B then (∑ x ∈ A, d x w) / #A else avgDist d A B

private theorem sum_distAt (d : β → β → ℝ) (hA : A.Nonempty) (hW : A ∪ B ⊆ W) :
    ∑ w ∈ W, distAt d A B w = #W * avgDist d A B := by
  have hu : (#(A ∪ B) : ℝ) ≠ 0 := by exact_mod_cast hA.inl.card_ne_zero
  have h₁ : ∑ w ∈ A ∩ B, distAt d A B w = 0 := sum_eq_zero fun w hw => by
    rw [mem_inter] at hw
    rw [distAt, ite_eq_left hw.1, ite_eq_left hw.2]
  have h₂ : ∑ w ∈ A \ B, distAt d A B w = ∑ x ∈ A \ B, (∑ y ∈ B, d x y) / #B :=
    sum_congr rfl fun w hw => by
      rw [mem_sdiff] at hw
      rw [distAt, ite_eq_left hw.1, ite_eq_right hw.2]
  have h₃ : ∑ w ∈ B \ A, distAt d A B w = ∑ y ∈ B \ A, (∑ x ∈ A, d x y) / #A :=
    sum_congr rfl fun w hw => by
      rw [mem_sdiff] at hw
      rw [distAt, ite_eq_right hw.2, ite_eq_left hw.1]
  have h₄ : ∑ w ∈ W \ (A ∪ B), distAt d A B w = (#W - #(A ∪ B)) * avgDist d A B := by
    rw [← Nat.cast_sub (card_le_card hW), ← card_sdiff_of_subset hW, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_sdiff, mem_union, not_or] at hw
    rw [distAt, ite_eq_right hw.2.1, ite_eq_right hw.2.2]
  have h₅ : ∑ x ∈ A \ B, (∑ y ∈ B, d x y) / #B + ∑ y ∈ B \ A, (∑ x ∈ A, d x y) / #A =
      #(A ∪ B) * avgDist d A B := by
    rw [avgDist, sum_comm (s := A)]
    simp only [← sum_div]
    field_simp
    ring
  rw [← sum_sdiff hW, h₄, ← sum_sdiff (subset_union_left : A ⊆ A ∪ B), union_sdiff_left, h₃,
    ← sum_inter_add_sum_sdiff A B, h₁, h₂]
  linarith

private theorem distAt_triangle (hd : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    {w : β} (hw : w ∈ A ∪ B ∪ C) : distAt d A C w ≤ distAt d A B w + distAt d B C w := by
  by_cases hwA : w ∈ A <;> by_cases hwB : w ∈ B <;> by_cases hwC : w ∈ C <;>
    simp only [distAt, hwA, hwB, hwC, ite_true, ite_false, add_zero, zero_add, le_refl]
  · exact add_nonneg (div_nonneg (sum_nonneg fun y _ => hd w y) (Nat.cast_nonneg _))
      (div_nonneg (sum_nonneg fun x _ => hd x w) (Nat.cast_nonneg _))
  · have h := add_le_avgDist hself hB hC (f := fun y => -d w y) (g := fun z => d w z)
      fun y z => by linarith [htri w y z]
    rw [sum_neg_distrib, neg_div] at h
    linarith
  · exact avgDist_le_add hself hA hC fun x z => htri x w z
  · have h := add_le_avgDist hself hA hB (f := fun x => d x w) (g := fun y => -d y w)
      fun x y => by linarith [htri x y w]
    rw [sum_neg_distrib, neg_div] at h
    linarith
  · simp [hwA, hwB, hwC] at hw

private theorem avgDist_triangle (hd : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) : avgDist d A C ≤ avgDist d A B + avgDist d B C := by
  have hW : (0 : ℝ) < #(A ∪ B ∪ C) := by exact_mod_cast hA.inl.inl.card_pos
  refine le_of_mul_le_mul_left ?_ hW
  rw [mul_add, ← sum_distAt d hA (by grind), ← sum_distAt d hA (by grind),
    ← sum_distAt d hB (by grind), ← sum_add_distrib]
  exact sum_le_sum fun w hw => distAt_triangle hd hself htri hA hB hC hw

end AverageDistance

variable {α : Type*} [DecidableEq α]

/-- **Generalized Robinson–Foulds distance.** Let $\mathcal C_1$ and $\mathcal C_2$ be finite
families of finite sets of taxa, meant as the sets of clusters of two rooted phylogenetic trees,
which may have different taxa. Write $x\oplus y$ for the symmetric difference of two sets and
$U=|\mathcal C_1\cup\mathcal C_2|$. The generalized Robinson–Foulds distance is the real number

$$
\sum_{x\in\mathcal C_1}\ \sum_{y\in\mathcal C_2\setminus\mathcal C_1}
\frac{|x\oplus y|}{U\,|\mathcal C_1|}+
\sum_{x\in\mathcal C_1\setminus\mathcal C_2}\ \sum_{y\in\mathcal C_2}
\frac{|x\oplus y|}{U\,|\mathcal C_2|}.
$$

It is $0$ when one of the two families is empty, which the set of clusters of a tree never is.

Source: M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for
phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.1,
Definition 1. -/
noncomputable def grfDist (C₁ C₂ : Finset (Finset α)) : ℝ :=
  (∑ x ∈ C₁, ∑ y ∈ C₂ \ C₁, (#(x ∆ y) : ℝ) / (#(C₁ ∪ C₂) * #C₁)) +
    ∑ x ∈ C₁ \ C₂, ∑ y ∈ C₂, (#(x ∆ y) : ℝ) / (#(C₁ ∪ C₂) * #C₂)

/-- **The generalized Robinson–Foulds distance is a metric.** Let $T_1$, $T_2$ and $T_3$ be rooted
phylogenetic trees with no unary node, whose taxa form finite sets $L_1$, $L_2$ and $L_3$ that may
differ. A tree is determined by its clusters and is given by them here: $T_i$ is a hierarchy on
$L_i$, that is, a family of nonempty subsets of $L_i$ that contains $L_i$ and every singleton, any
two of which are nested or disjoint. Then

* $GRF(T_1,T_2)\ge0$, and $GRF(T_1,T_2)=0$ if and only if $T_1=T_2$, that is, the two trees have
  the same clusters;
* $GRF(T_1,T_2)=GRF(T_2,T_1)$;
* $GRF(T_1,T_3)\le GRF(T_1,T_2)+GRF(T_2,T_3)$.

Source: M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for
phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Section 3.1, the
metric statement after Definition 1. -/
theorem grfDist_metric {L₁ L₂ L₃ : Finset α} {T₁ T₂ T₃ : Finset (Finset α)}
    (h₁ : IsHierarchy L₁ T₁) (h₂ : IsHierarchy L₂ T₂) (h₃ : IsHierarchy L₃ T₃) :
    0 ≤ grfDist T₁ T₂ ∧ (grfDist T₁ T₂ = 0 ↔ T₁ = T₂) ∧ grfDist T₁ T₂ = grfDist T₂ T₁ ∧
      grfDist T₁ T₃ ≤ grfDist T₁ T₂ + grfDist T₂ T₃ := by
  have hd (x y : Finset α) : 0 ≤ (#(x ∆ y) : ℝ) := Nat.cast_nonneg _
  have hcomm (x y : Finset α) : (#(x ∆ y) : ℝ) = #(y ∆ x) := by rw [symmDiff_comm]
  have hself (x : Finset α) : (#(x ∆ x) : ℝ) = 0 := by simp
  have heq (x y : Finset α) (h : (#(x ∆ y) : ℝ) = 0) : x = y := by simpa using h
  have htri (x y z : Finset α) : (#(x ∆ z) : ℝ) ≤ #(x ∆ y) + #(y ∆ z) := by
    exact_mod_cast (card_le_card (symmDiff_triangle x y z)).trans (card_union_le _ _)
  exact ⟨avgDist_nonneg hd T₁ T₂, avgDist_eq_zero_iff hd hcomm heq ⟨_, h₁.1⟩ ⟨_, h₂.1⟩,
    avgDist_comm hcomm T₁ T₂, avgDist_triangle hd hself htri ⟨_, h₁.1⟩ ⟨_, h₂.1⟩ ⟨_, h₃.1⟩⟩

end Domains.Biology.Phylogenetics.GeneralizedRobinsonFoulds
