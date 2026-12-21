/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.Data.Set.Density
import Mathlib.Analysis.SpecificLimits.Fibonacci
import MathlibExt.NumberTheory.ZeckendorfNewInformationZone


/-!
# Geometric negative tail of the Zeckendorf variation densities

This module proves that the natural densities of the variation of the Zeckendorf digit sum
satisfy an eventual geometric recurrence on the negative integers. The proof compares counts
below Fibonacci cutoffs and uses the shift of variation values on new-information zones.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2 (definitions read from arXiv:2309.14285v2), Corollary 1
(`jis-2024-24.3.2-cor-1`) and its restatement in Section 5
(`jis-2024-24.3.2-cor-unnumbered-1`).
-/

namespace MetaMathlibExt

@[expose] public section

open Nat (fib zeckendorf)

open scoped Topology

private def variation (r n : ℕ) : ℤ :=
  ((zeckendorf (n + r)).length : ℤ) - (zeckendorf n).length

private def count (r N : ℕ) (d : ℤ) : ℤ :=
  ∑ n ∈ Finset.range N, if variation r n = d then 1 else 0

private def window (r k : ℕ) (d : ℤ) : ℤ :=
  ∑ n ∈ Finset.range (fib k), if fib k ≤ n + r ∧ variation r n = d then 1 else 0

private theorem count_add (r A B : ℕ) (d : ℤ) :
    count r (A + B) d = count r A d +
      ∑ n ∈ Finset.range B, if variation r (A + n) = d then 1 else 0 := by
  simp only [count, Finset.sum_range_add]

private theorem variation_split (r k v : ℕ) (hk : 2 ≤ k) (hr : r < fib (k - 1))
    (hv : v < fib k) :
    variation r (fib (k + 1) + v) =
      if fib k ≤ v + r then variation r v - 1 else variation r v := by
  have len (j w : ℕ) (hw : w < fib j) :
      (zeckendorf (fib (j + 1) + w)).length = (zeckendorf w).length + 1 := by
    have hpos : 0 < fib (j + 1) + w :=
      lt_of_lt_of_le (Nat.fib_pos.2 (by omega)) (Nat.le_add_right _ _)
    have hg : Nat.greatestFib (fib (j + 1) + w) = j + 1 := by
      apply le_antisymm
      · apply Nat.lt_add_one_iff.mp
        apply Nat.greatestFib_lt.mpr
        rw [Nat.fib_add_two]
        omega
      · exact Nat.le_greatestFib.mpr (Nat.le_add_right _ _)
    rw [Nat.zeckendorf_of_pos hpos, hg, Nat.add_sub_cancel_left, List.length_cons]
  have hf : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  by_cases h : fib k ≤ v + r
  · rw [ite_eq_left h]
    let w := v + r - fib k
    have hw : w < fib k := by
      have hfmono := Nat.fib_mono (show k - 1 ≤ k by omega)
      dsimp [w]
      omega
    have hvr : v + r = fib k + w := by dsimp [w]; omega
    have hf' : fib (k - 1 + 1) = fib k := by congr 1; omega
    have hw' : w < fib (k - 1) := by
      omega
    have hnext : fib (k + 1) + v + r = fib (k + 2) + w := by omega
    simp only [variation, hnext, hvr, ← hf', len (k - 1) w hw',
      len (k + 1) w (hw.trans_le (Nat.fib_mono (by omega))), len k v hv]
    omega
  · rw [ite_eq_right h]
    have hvr : v + r < fib k := by omega
    simp only [variation, Nat.add_assoc, len k (v + r) hvr, len k v hv]
    omega

private theorem count_recurrence (r k : ℕ) (hk : 2 ≤ k) (hr : r < fib (k - 1))
    (d : ℤ) :
    count r (fib (k + 2)) d = count r (fib (k + 1)) d + count r (fib k) d +
      window r k (d + 1) - window r k d := by
  rw [Nat.fib_add_two, Nat.add_comm (fib k), count_add]
  unfold count window
  rw [add_assoc, add_sub_assoc, add_left_cancel_iff,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [variation_split r k v hk hr (Finset.mem_range.mp hv)]
  by_cases h : fib k ≤ v + r
  · simp only [h, true_and, ite_true]
    have he : variation r v - 1 = d ↔ variation r v = d + 1 := by omega
    simp only [he]
    split_ifs <;> omega
  · simp [h]

private theorem prefix_ofNat (k n : ℕ) (hn : n < fib (k + 2)) :
    zeckAdicPrefixValue k (zeckAdicOfNat n) = n := by
  classical
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun a b c hab hbc => by omega⟩
  have hp := Nat.isZeckendorfRep_zeckendorf n
  change (zeckendorf n ++ [0]).IsChain (fun a b => b + 2 ≤ a) at hp
  rw [List.isChain_iff_pairwise, List.pairwise_append] at hp
  have hnd : (zeckendorf n).Nodup := hp.1.imp fun h => by omega
  have hsub : (zeckendorf n).toFinset ⊆ Finset.Icc 2 (k + 1) := by
    intro i hi
    have him : i ∈ zeckendorf n := List.mem_toFinset.mp hi
    have hlo := hp.2.2 i him 0 (by simp)
    have hsum : fib i ≤ n := by
      simpa using List.le_sum_of_mem (List.mem_map_of_mem (f := fib) him)
    have hhi : i < k + 2 := by
      by_contra h
      have hmono := Nat.fib_mono (show k + 2 ≤ i by omega)
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [zeckAdicPrefixValue, zeckAdicOfNat, decide_eq_true_eq]
  simp only [← List.mem_toFinset]
  change (∑ i ∈ Finset.Icc 2 (k + 1),
    if i ∈ (zeckendorf n).toFinset then fib i else 0) = n
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
    List.sum_toFinset _ hnd, Nat.sum_zeckendorf_fib]

private theorem window_eq_niz (r ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hr : fib ℓ ≤ r)
    (hr' : r < fib (ℓ + 1)) (hk : ℓ + 1 < k) (d : ℤ) :
    window r k d = ({v | v < fib (k + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r k ∧
      zeckAdicVariation r (zeckAdicOfNat v) = d}.ncard : ℤ) := by
  classical
  have hset : {v | v < fib (k + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r k ∧
      zeckAdicVariation r (zeckAdicOfNat v) = d} =
      ↑((Finset.range (fib k)).filter fun v => fib k ≤ v + r ∧ variation r v = d) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hz := (zeckNIZ_levels hℓ hr hr' (zeckAdicOfNat_mem_zeckAdic v)).2.2.2 k hk
    constructor
    · rintro ⟨hv, hniz, hd⟩
      rw [prefix_ofNat k v hv] at hz
      exact ⟨(hz.mp hniz).2, (hz.mp hniz).1,
        by simpa only [zeckAdicVariation_zeckAdicOfNat, variation] using hd⟩
    · rintro ⟨hv, hv', hd⟩
      have hcut := hv.trans_le (Nat.fib_mono (show k ≤ k + 2 by omega))
      rw [prefix_ofNat k v hcut] at hz
      exact ⟨hcut, hz.mpr ⟨hv', hv⟩,
        by simpa only [zeckAdicVariation_zeckAdicOfNat, variation] using hd⟩
  rw [hset, Set.ncard_coe_finset]
  exact Finset.sum_boole _ _

private theorem window_shift (r ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hr : fib ℓ ≤ r)
    (hr' : r < fib (ℓ + 1)) (hk : ℓ + 4 ≤ k) (d : ℤ) :
    window r (k + 2) (d - 1) = window r k d := by
  rw [window_eq_niz r ℓ (k + 2) hℓ hr hr' (by omega),
    window_eq_niz r ℓ k hℓ hr hr' (by omega), zeckNIZ_values_shift hℓ hr hr' hk d]

private theorem count_shift (r ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hr : fib ℓ ≤ r)
    (hr' : r < fib (ℓ + 1)) :
    ∃ D : ℤ, ∀ d ≤ D, ∀ k, ℓ + 4 ≤ k →
      count r (fib (k + 2)) (d - 1) = count r (fib k) d := by
  let K := ℓ + 4
  let L := (Finset.range (fib (K + 3))).sup fun v => (zeckendorf v).length
  refine ⟨-(L : ℤ) - 1, ?_⟩
  intro d hd
  have zero (m : ℕ) (hm : m ≤ K + 3) (c : ℤ) (hc : c ≤ -(L : ℤ) - 1) :
      count r (fib m) c = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hv' : v ∈ Finset.range (fib (K + 3)) :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hv).trans_le (Nat.fib_mono hm))
    have hlen : (zeckendorf v).length ≤ L := Finset.le_sup (f := fun v => (zeckendorf v).length) hv'
    have hne : variation r v ≠ c := by
      unfold variation
      omega
    simp [hne]
  have hrk (k : ℕ) (hk : K ≤ k) : r < fib (k - 1) :=
    hr'.trans_le (Nat.fib_mono (by dsimp [K] at hk; omega))
  have hs : ∀ n : ℕ, count r (fib (K + n + 2)) (d - 1) = count r (fib (K + n)) d := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [zero _ (by omega) _ (by omega), zero _ (by omega) _ hd]
    | one => rw [zero _ (by omega) _ (by omega), zero _ (by omega) _ hd]
    | more n ih ih' =>
      have hleft := count_recurrence r (K + n + 2) (by dsimp [K]; omega)
        (hrk _ (by omega)) (d - 1)
      have hright := count_recurrence r (K + n) (by dsimp [K]; omega)
        (hrk _ (by omega)) d
      have hw := window_shift r ℓ (K + n) hℓ hr hr' (by dsimp [K]; omega) d
      have hw' := window_shift r ℓ (K + n) hℓ hr hr' (by dsimp [K]; omega) (d + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd, sub_add_cancel, add_sub_cancel_right] at *
      omega
  intro k hk
  have hK : K ≤ k := hk
  simpa only [Nat.add_sub_cancel' hK] using hs (k - K)

/-- **Geometric negative tail of the Zeckendorf variation densities.** For $n \in \mathbb{N}$ let
$s(n)$ be the number of terms in the Zeckendorf representation of $n$, and let $\varphi$ be the
golden ratio. Let $r \in \mathbb{N}$ and let $\mu : \mathbb{Z} \to \mathbb{R}$ be such that for
every $d \in \mathbb{Z}$ the set $\{n \in \mathbb{N} : s(n + r) - s(n) = d\}$ has natural density
$\mu(d)$. Then there is $D \in \mathbb{Z}$ such that $\mu(d - 1) = \mu(d)/\varphi^2$ for every
integer $d \le D$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Corollary 1 (`jis-2024-24.3.2-cor-1`) and its restatement in Section 5
(`jis-2024-24.3.2-cor-unnumbered-1`). -/
public theorem zeckendorf_variation_density_tail (r : ℕ) (μ : ℤ → ℝ)
    (hμ : ∀ d : ℤ, Set.HasDensity
        {n : ℕ | ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}
        (μ d)) :
    ∃ D : ℤ, ∀ d ≤ D, μ (d - 1) = μ d / Real.goldenRatio ^ 2
    := by
  by_cases hr0 : r = 0
  · subst r
    have hzero (d : ℤ) (hd : d < 0) : μ d = 0 := by
      have hset : {n : ℕ | ((zeckendorf (n + 0)).length : ℤ) -
          (zeckendorf n).length = d} = ∅ := by
        ext n
        simp [show (0 : ℤ) ≠ d by omega]
      have h := hμ d
      rw [hset] at h
      exact tendsto_nhds_unique h Set.HasDensity.empty
    refine ⟨-1, fun d hd => ?_⟩
    rw [hzero (d - 1) (by omega), hzero d (by omega), zero_div]
  · let ℓ := Nat.greatestFib r
    have hℓ : 2 ≤ ℓ := Nat.le_greatestFib.mpr (by change 1 ≤ r; omega)
    obtain ⟨D, hD⟩ := count_shift r ℓ hℓ (Nat.fib_greatestFib_le r)
      (Nat.lt_fib_greatestFib_add_one r)
    refine ⟨D, fun d hd => ?_⟩
    have htop : Filter.Tendsto fib Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_atTop.mpr
      intro N
      refine ⟨N + 1, fun k hk => ?_⟩
      have := Nat.le_fib_add_one k
      omega
    have hdensity (e : ℤ) : Filter.Tendsto
        (fun N : ℕ => (count r N e : ℝ) / N) Filter.atTop (𝓝 (μ e)) := by
      have hset (N : ℕ) : {n : ℕ | variation r n = e} ∩ Set.Iio N =
          ↑((Finset.range N).filter fun n => variation r n = e) := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_range]
        exact and_comm
      have hc (N : ℕ) : (({n : ℕ | variation r n = e} ∩ Set.Iio N).ncard : ℝ) =
          (count r N e : ℝ) := by
        rw [hset, Set.ncard_coe_finset, count, Finset.sum_boole, Int.cast_natCast]
      have h := Set.hasDensity_nat_iff.mp (hμ e)
      change Filter.Tendsto (fun N : ℕ =>
        (({n : ℕ | variation r n = e} ∩ Set.Iio N).ncard : ℝ) / N)
        Filter.atTop (𝓝 (μ e)) at h
      simpa only [hc] using h
    have hratio : Filter.Tendsto
        (fun k : ℕ => (fib (k + 2) : ℝ) / fib k) Filter.atTop
        (𝓝 (Real.goldenRatio ^ 2)) := by
      have h := (tendsto_fib_succ_div_fib_atTop.comp
        (Filter.tendsto_add_atTop_nat 1)).mul tendsto_fib_succ_div_fib_atTop
      rw [pow_two]
      apply Filter.Tendsto.congr' _ h
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      have hne : (fib (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
      dsimp
      field_simp
    have hleft := (hdensity (d - 1)).comp
      (htop.comp (Filter.tendsto_add_atTop_nat 2))
    have hright := ((hdensity d).comp htop).div hratio
      (pow_ne_zero 2 Real.goldenRatio_pos.ne')
    apply tendsto_nhds_unique hleft
    apply Filter.Tendsto.congr' _ hright
    filter_upwards [Filter.eventually_ge_atTop (ℓ + 4)] with k hk
    have hne : (fib k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    dsimp
    rw [hD d hd k hk]
    field_simp


end

end MetaMathlibExt
