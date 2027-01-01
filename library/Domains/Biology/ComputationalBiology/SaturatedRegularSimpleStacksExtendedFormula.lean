/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Series

/-!
# Enumeration of saturated extended 2-regular simple stacks

For natural numbers `n` and `k` with $n \ge 6$ and $k \ge 3$, the number $ELO(n, k)$ of
saturated extended 2-regular simple stacks on $[n]$ with $k$ arcs is the double sum of
Guo, Jin, Sun and Weng.

The proof identifies the stacks on $[n]$ with the class `ESatC` of saturated extended stacks on
the interval $[1, n + 1)$, classifies those by the degrees of the two terminal vertices and the
presence of the arc joining them into the six primary component types of Guo, Jin, Sun and Weng
and the reflections of three of them, computes the generating function of each type from the
generating functions `gf IsN` and `gf IsS` of ordinary stacks, and extracts the coefficient by
Lagrange inversion.

## Main results

* `extendedSaturatedCount_eq_extendedFormula` in the namespace
  `WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted`: $ELO(n, k)$ is
  the double sum of Theorem 1.

## References

* Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
  2-regular simple stacks*, arXiv:2112.13087 (2021), Theorem 1 and equation (1.3).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

private theorem mem_arcs {n : ℕ} {p : ℕ × ℕ} : p ∈ arcs n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n := by
  simp only [arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private theorem box_subset_arcs (n : ℕ) : box 1 (n + 1) ⊆ arcs n := by
  intro p hp
  have := mem_box.mp hp
  exact mem_arcs.mpr ⟨by omega, by omega, by omega⟩

/-- **The extended stacks of the base module are the arc sets of `box 1 (n + 1)` with no
crossing and the right degrees.** -/
private theorem isExtended_iff {n : ℕ} (D : Finset (ℕ × ℕ)) :
    IsExtendedRegularSimpleStack 2 n D ↔
      D ⊆ box 1 (n + 1) ∧ IsNoncrossing D ∧ ∀ v, degree D v ≤ capE 1 (n + 1) v := by
  constructor
  · rintro ⟨hsub, hnc, hlen, hdeg⟩
    have hbox : D ⊆ box 1 (n + 1) := by
      intro p hp
      have h1 := mem_arcs.mp (hsub hp)
      have h2 := hlen p hp
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
    refine ⟨hbox, hnc, fun v => ?_⟩
    by_cases hv : 1 ≤ v ∧ v ≤ n
    · have := hdeg v (Finset.mem_Icc.mpr ⟨hv.1, hv.2⟩)
      unfold capE
      by_cases hv2 : v = 1 ∨ v + 1 = n + 1
      · rw [ite_eq_left hv2]
        rwa [ite_eq_left (by omega)] at this
      · rw [ite_eq_right hv2]
        rwa [ite_eq_right (by omega)] at this
    · have hz : degree D v = 0 := by
        rw [degree_eq_zero_iff]
        intro p hp
        have := mem_box.mp (hbox hp)
        constructor <;> omega
      rw [hz]
      exact Nat.zero_le _
  · rintro ⟨hsub, hnc, hdeg⟩
    refine ⟨fun p hp => box_subset_arcs n (hsub hp), hnc, fun p hp => ?_, fun v hv => ?_⟩
    · have := mem_box.mp (hsub hp)
      omega
    · rw [Finset.mem_Icc] at hv
      have := hdeg v
      unfold capE at this
      by_cases hv2 : v = 1 ∨ v = n
      · rw [ite_eq_left hv2]
        rwa [ite_eq_left (by omega)] at this
      · rw [ite_eq_right hv2]
        rwa [ite_eq_right (by omega)] at this

/-- **Saturation of the base module is saturation of the class.** -/
private theorem isSaturated_iff {n : ℕ} {D : Finset (ℕ × ℕ)} (_hD : D ⊆ box 1 (n + 1)) :
    IsSaturated (IsExtendedRegularSimpleStack 2 n) n D ↔ ESatC 1 (n + 1) D := by
  constructor
  · rintro ⟨hP, hsat⟩
    obtain ⟨hsub, hnc, hdeg⟩ := (isExtended_iff D).mp hP
    refine ⟨hsub, hnc, hdeg, fun u v hu huv hvb hnot hdu hdv => ?_⟩
    by_contra hcon
    push Not at hcon
    refine hsat (u, v) (mem_arcs.mpr ⟨hu, by omega, by omega⟩) hnot ?_
    refine (isExtended_iff _).mpr ⟨?_, ?_, fun w => ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_box.mpr ⟨hu, by simp only; omega, by simp only; omega⟩
      · exact hsub hp
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | hp <;>
        rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      · have := hcon q hq
        unfold Cross at this
        simp only
        omega
      · have := hcon p hp
        unfold Cross at this
        simp only
        omega
      · exact hnc p hp q hq
    · by_cases hw : (u, v).1 = w ∨ (u, v).2 = w
      · rw [degree_insert_self hnot hw]
        simp only at hw
        rcases hw with rfl | rfl
        · omega
        · omega
      · rw [degree_insert_other hw]
        exact hdeg w
  · rintro ⟨hsub, hnc, hdeg, hadd⟩
    refine ⟨(isExtended_iff D).mpr ⟨hsub, hnc, hdeg⟩, fun p hp hpD hP => ?_⟩
    obtain ⟨hsub', hnc', hdeg'⟩ := (isExtended_iff _).mp hP
    have hpb := mem_box.mp (hsub' (Finset.mem_insert_self p D))
    have hdu : degree D p.1 < capE 1 (n + 1) p.1 := by
      have h1 := hdeg' p.1
      rw [degree_insert_self hpD (_root_.Or.inl rfl)] at h1
      omega
    have hdv : degree D p.2 < capE 1 (n + 1) p.2 := by
      have h1 := hdeg' p.2
      rw [degree_insert_self hpD (_root_.Or.inr rfl)] at h1
      omega
    obtain ⟨q, hq, hc⟩ := hadd p.1 p.2 hpb.1 hpb.2.1 hpb.2.2 (by
      intro hm
      exact hpD (by rwa [show (p.1, p.2) = p from rfl] at hm)) hdu hdv
    rcases hc.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hnc' q (Finset.mem_insert_of_mem hq) p (Finset.mem_insert_self p D) ⟨h1, h2, h3⟩
    · exact hnc' p (Finset.mem_insert_self p D) q (Finset.mem_insert_of_mem hq) ⟨h1, h2, h3⟩

open Classical in
/-- **The number of saturated extended stacks is the count of the class.**

Source: derived here. -/
theorem extendedSaturatedCount_eq_cnt (n k : ℕ) :
    extendedSaturatedCount n k = cnt ESatC 1 (n + 1) k := by
  unfold extendedSaturatedCount cnt
  congr 1
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hsat, hk⟩
    have hbox : D ⊆ box 1 (n + 1) := ((isExtended_iff D).mp hsat.1).1
    exact ⟨hbox, (isSaturated_iff hbox).mp hsat, hk⟩
  · rintro ⟨hsub, hsat, hk⟩
    exact ⟨fun p hp => box_subset_arcs n (hsub hp), (isSaturated_iff hsub).mpr hsat, hk⟩

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

/-- **Enumeration of saturated extended 2-regular simple stacks.** For natural numbers
`n` and `k` with $n \ge 6$ and $k \ge 3$, the number of saturated extended 2-regular simple stacks
on $[n]$ with $k$ arcs is

$$ELO(n, k) = \sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}
\binom{t}{n-2k-2-t+i}P_i(k,t),$$

with the rational functions $P_1, \dots, P_4$ of `extendedP1`, ..., `extendedP4` and
$\binom{t}{n-2k-2-t+i} = 0$ when $n - 2k - 2 - t + i < 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1, equation (1.3). -/
theorem extendedSaturatedCount_eq_extendedFormula (n k : ℕ) (hn : 6 ≤ n)
    (hk : 3 ≤ k) :
    (extendedSaturatedCount n k : ℚ) = extendedFormula n k := by
  rw [extendedSaturatedCount_eq_cnt]
  exact cnt_esatC_eq_extendedFormula hn hk

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
