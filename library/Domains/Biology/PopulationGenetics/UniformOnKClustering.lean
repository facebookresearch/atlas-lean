/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UniformOnKClusteringDefs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.Distributions.Dirichlet

import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Independence.Integration
import MathlibExt.Combinatorics.Enumerative.SetPartitionPeaks
import MathlibExt.Combinatorics.Enumerative.StirlingSecondExplicit

/-!
# Uniform-on-K Dirichlet clustering

* `WantedExt.Biology.UniformOnKClusteringWanted.uniformOnK_dirichlet_clustering`
  establishes the partition prior, integrated likelihood, posterior, and Stirling row shape.
-/

@[expose] public section

namespace WantedExt.Biology.UniformOnKClusteringWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Helpers

open Finset MetaMathlibExt.symmetricPeaks_derivative_generatingFunction

variable {n k L K : ℕ} {r : Fin L → ℕ}

private def blockMin (P : Partition n) (c : P.parts) : Fin n :=
  c.val.min' (P.nonempty_of_mem_parts c.property)

private theorem blockMin_mem (P : Partition n) (c : P.parts) : blockMin P c ∈ c.val :=
  min'_mem _ _

private theorem blockMin_injective (P : Partition n) : Function.Injective (blockMin P) := by
  intro c d h
  apply Subtype.ext
  exact P.eq_of_mem_parts c.property d.property (blockMin_mem P c) (h ▸ blockMin_mem P d)

private def blockMinima (P : Partition n) : Finset (Fin n) :=
  univ.image (blockMin P)

private theorem card_blockMinima (P : Partition n) (h : P.parts.card = k) :
    (blockMinima P).card = k := by
  rw [blockMinima, card_image_of_injective _ (blockMin_injective P), card_univ,
    Fintype.card_coe, h]

private def blockOf (P : Partition n) (i : Fin n) : P.parts :=
  ⟨P.part i, P.part_mem.mpr (mem_univ i)⟩

private def blockLabel (P : Partition n) (h : P.parts.card = k) (i : Fin n) : Fin k :=
  ((blockMinima P).orderIsoOfFin (card_blockMinima P h)).symm
    ⟨blockMin P (blockOf P i), mem_image_of_mem _ (mem_univ _)⟩

private theorem orderEmb_blockLabel (P : Partition n) (h : P.parts.card = k) (i : Fin n) :
    (blockMinima P).orderEmbOfFin (card_blockMinima P h) (blockLabel P h i) =
      blockMin P (blockOf P i) := by
  rw [← coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

private theorem blockLabel_eq_iff (P : Partition n) (h : P.parts.card = k) (i j : Fin n) :
    blockLabel P h i = blockLabel P h j ↔ i ∈ P.part j := by
  rw [blockLabel, blockLabel, EquivLike.apply_eq_iff_eq, Subtype.ext_iff,
    (blockMin_injective P).eq_iff, Subtype.ext_iff]
  exact (P.mem_part_iff_part_eq_part (mem_univ i) (mem_univ j)).symm

private theorem blockLabel_surjective (P : Partition n) (h : P.parts.card = k) :
    Function.Surjective (blockLabel P h) := by
  intro a
  obtain ⟨c, _, hc⟩ := mem_image.mp
    ((blockMinima P).orderEmbOfFin_mem (card_blockMinima P h) a)
  refine ⟨blockMin P c, ((blockMinima P).orderEmbOfFin (card_blockMinima P h)).injective ?_⟩
  rw [orderEmb_blockLabel, ← hc]
  congr 1
  exact Subtype.ext (P.part_eq_of_mem c.property (blockMin_mem P c))

private theorem blockLabel_mem_words (P : Partition n) (h : P.parts.card = k) :
    blockLabel P h ∈ partitionWords n k := by
  rw [partitionWords, mem_filter]
  refine ⟨mem_univ _, blockLabel_surjective P h, ?_⟩
  intro i a hai
  obtain ⟨j, hj⟩ := blockLabel_surjective P h a
  use blockMin P (blockOf P j)
  refine ⟨?_, ((blockLabel_eq_iff P h _ j).mpr (blockMin_mem P _)).trans hj⟩
  have hlt := ((blockMinima P).orderEmbOfFin (card_blockMinima P h)).strictMono
    (show blockLabel P h j < blockLabel P h i from hj.symm ▸ hai)
  rw [orderEmb_blockLabel, orderEmb_blockLabel] at hlt
  exact hlt.trans_le (min'_le _ _ (P.mem_part (mem_univ i)))

private theorem card_partitionsWith (n k : ℕ) :
    (partitionsWith n k).card = Nat.stirlingSecond n k := by
  classical
  rw [← card_partitionWords]
  refine card_bij (fun P h ↦ blockLabel P (mem_filter.mp h).2)
    (fun P h ↦ blockLabel_mem_words P (mem_filter.mp h).2) ?_ ?_
  · intro P hP Q hQ h
    have hpart (i : Fin n) : P.part i = Q.part i := by
      ext j
      rw [← blockLabel_eq_iff P (mem_filter.mp hP).2,
        ← blockLabel_eq_iff Q (mem_filter.mp hQ).2, h]
    apply Finpartition.ext
    ext c
    constructor
    · intro hc
      obtain ⟨i, _, hi⟩ := P.part_surjOn hc
      rw [← hi, hpart]
      exact Q.part_mem.mpr (mem_univ i)
    · intro hc
      obtain ⟨i, _, hi⟩ := Q.part_surjOn hc
      rw [← hi, ← hpart]
      exact P.part_mem.mpr (mem_univ i)
  · intro f hf
    obtain ⟨hsurj, hgrow⟩ := (mem_filter.mp hf).2
    let fiber (a : Fin k) := univ.filter fun i ↦ f i = a
    have mem_fiber (a : Fin k) (i : Fin n) : i ∈ fiber a ↔ f i = a := by simp [fiber]
    have hne (a : Fin k) : (fiber a).Nonempty := by
      obtain ⟨i, hi⟩ := hsurj a
      exact ⟨i, (mem_fiber a i).mpr hi⟩
    let P : Partition n := Finpartition.ofExistsUnique (univ.image fiber)
      (fun _ _ ↦ subset_univ _) (fun i _ ↦ by
        refine ⟨fiber (f i), ⟨mem_image_of_mem _ (mem_univ _), (mem_fiber _ _).mpr rfl⟩, ?_⟩
        rintro c ⟨hc, hi⟩
        obtain ⟨a, _, rfl⟩ := mem_image.mp hc
        rw [(mem_fiber a i).mp hi]) (by
          rintro hc
          obtain ⟨a, _, ha⟩ := mem_image.mp hc
          exact (hne a).ne_empty ha)
    have hcard : P.parts.card = k := by
      change (univ.image fiber).card = k
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b hab
      obtain ⟨i, hi⟩ := hne a
      exact ((mem_fiber a i).mp hi).symm.trans ((mem_fiber b i).mp (hab ▸ hi))
    let first (a : Fin k) := (fiber a).min' (hne a)
    have hfirst (a : Fin k) : f (first a) = a :=
      (mem_fiber a (first a)).mp (min'_mem _ _)
    have hp (a : Fin k) : fiber a ∈ P.parts := mem_image_of_mem _ (mem_univ a)
    have hmin (a : Fin k) : first a ∈ blockMinima P :=
      mem_image.mpr ⟨⟨fiber a, hp a⟩, mem_univ _, rfl⟩
    have hfirst_mono : StrictMono first := by
      intro a b hab
      obtain ⟨i, hi, hfi⟩ := hgrow (first b) a (by rw [hfirst]; exact hab)
      exact (min'_le _ _ ((mem_fiber a i).mpr hfi)).trans_lt hi
    have horder := orderEmbOfFin_unique (card_blockMinima P hcard) hmin hfirst_mono
    refine ⟨P, mem_filter.mpr ⟨mem_univ _, hcard⟩, ?_⟩
    funext i
    apply ((blockMinima P).orderEmbOfFin (card_blockMinima P hcard)).injective
    rw [orderEmb_blockLabel, ← horder]
    have hi := P.part_eq_of_mem (hp (f i)) ((mem_fiber (f i) i).mpr rfl)
    exact congrArg (blockMin P) (Subtype.ext hi : blockOf P i = ⟨fiber (f i), hp (f i)⟩)

private theorem stirling_explicit (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
      ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [← div_eq_inv_mul]
  have h := MetaMathlibExt.stirlingSecond_mul_factorial_eq_sum n k
  rw [← sum_range_reflect (fun i ↦ (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (i : ℝ) ^ n)
    (k + 1)] at h
  apply (eq_div_iff_mul_eq hk).mpr
  rw [h]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hik, Nat.choose_symm hik]

private theorem stirling_pos (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases heq : k = n + 1
    · simp [heq, Nat.stirlingSecond_self]
    · rw [Nat.stirlingSecond_succ_left n k (by omega)]
      have h := ih hk (by omega)
      positivity

private theorem stirling_two (n : ℕ) :
    Nat.stirlingSecond (n + 1) 2 = 2 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_one_right, pow_succ]
    have h : 0 < (2 : ℕ) ^ n := by positivity
    omega

private theorem stirling_logConcave (n j : ℕ) :
    (Nat.stirlingSecond n j : ℝ) * Nat.stirlingSecond n (j + 2) ≤
      (Nat.stirlingSecond n (j + 1) : ℝ) ^ 2 := by
  induction n generalizing j with
  | zero => simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases j with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ j =>
      let w : ℝ := Nat.stirlingSecond n j
      let x : ℝ := Nat.stirlingSecond n (j + 1)
      let y : ℝ := Nat.stirlingSecond n (j + 2)
      let z : ℝ := Nat.stirlingSecond n (j + 3)
      let t : ℝ := (j : ℝ) + 2
      have hx : 0 ≤ x := Nat.cast_nonneg _
      have hy : 0 ≤ y := Nat.cast_nonneg _
      have hz : 0 ≤ z := Nat.cast_nonneg _
      have h₁ : w * y ≤ x ^ 2 := ih j
      have h₂ : x * z ≤ y ^ 2 := ih (j + 1)
      have h₃ : w * z ≤ x * y := by
        by_cases hj : j + 3 ≤ n
        · have hx' : 0 < x := by
            dsimp [x]
            exact_mod_cast (stirling_pos (n := n) (k := j + 1) (by omega) (by omega))
          have hy' : 0 < y := by
            dsimp [y]
            exact_mod_cast (stirling_pos (n := n) (k := j + 2) (by omega) (by omega))
          apply le_of_mul_le_mul_right _ (mul_pos hx' hy')
          calc
            w * z * (x * y) = (w * y) * (x * z) := by ring
            _ ≤ x ^ 2 * y ^ 2 := mul_le_mul h₁ h₂ (mul_nonneg hx hz) (sq_nonneg x)
            _ = x * y * (x * y) := by ring
        · have hz' : z = 0 := by
            dsimp [z]
            simp [Nat.stirlingSecond_eq_zero_of_lt (show n < j + 3 by omega)]
          rw [hz', mul_zero]
          exact mul_nonneg hx hy
      have ht : 0 ≤ t ^ 2 - 1 := by
        dsimp [t]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have ht' : 0 ≤ t + 1 := by dsimp [t]; positivity
      have hrec (q : ℕ) : (Nat.stirlingSecond (n + 1) (q + 1) : ℝ) =
          ((q : ℝ) + 1) * Nat.stirlingSecond n (q + 1) + Nat.stirlingSecond n q := by
        exact_mod_cast Nat.stirlingSecond_succ_succ n q
      change (Nat.stirlingSecond (n + 1) (j + 1) : ℝ) *
        Nat.stirlingSecond (n + 1) (j + 3) ≤ (Nat.stirlingSecond (n + 1) (j + 2) : ℝ) ^ 2
      rw [hrec j, hrec (j + 2), hrec (j + 1)]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      change (((j : ℝ) + 1) * x + w) * ((t + 1) * z + y) ≤ (((j : ℝ) + 1 + 1) * y + x) ^ 2
      rw [show (j : ℝ) + 1 = t - 1 by dsimp [t]; ring,
        show t - 1 + 1 = t by ring]
      apply sub_nonneg.mp
      calc
        (t * y + x) ^ 2 - ((t - 1) * x + w) * ((t + 1) * z + y) =
          (t ^ 2 - 1) * (y ^ 2 - x * z) + y ^ 2 +
            (t + 1) * (x * y - w * z) + (x ^ 2 - w * y) := by ring
        _ ≥ 0 := add_nonneg (add_nonneg
          (add_nonneg (mul_nonneg ht (sub_nonneg.mpr h₂)) (sq_nonneg y))
          (mul_nonneg ht' (sub_nonneg.mpr h₃))) (sub_nonneg.mpr h₁)

private theorem stirling_nonincrease_step (hkj : k ≤ L) (hLn : L < n)
    (h : Nat.stirlingSecond n (k + 1) ≤ Nat.stirlingSecond n k) :
    Nat.stirlingSecond n (L + 1) ≤ Nat.stirlingSecond n L := by
  induction L, hkj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have ih' := ih (by omega)
    have hp : 0 < (Nat.stirlingSecond n (j + 1) : ℝ) := by
      exact_mod_cast (stirling_pos (n := n) (k := j + 1) (by omega) (by omega))
    have hc : (Nat.stirlingSecond n (j + 1) : ℝ) ≤ Nat.stirlingSecond n j := by
      exact_mod_cast ih'
    have hz : (0 : ℝ) ≤ Nat.stirlingSecond n (j + 2) := Nat.cast_nonneg _
    have hmul := (mul_le_mul_of_nonneg_right hc hz).trans (stirling_logConcave n j)
    rw [pow_two] at hmul
    exact_mod_cast (le_of_mul_le_mul_left hmul hp)

private theorem stirling_nonincrease (hkj : k ≤ L) (hLn : L ≤ n)
    (h : Nat.stirlingSecond n (k + 1) ≤ Nat.stirlingSecond n k) :
    Nat.stirlingSecond n L ≤ Nat.stirlingSecond n k := by
  induction L, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (stirling_nonincrease_step hj (by omega) h).trans (ih (by omega))

private theorem stirling_mode (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m) ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k = Nat.stirlingSecond n m → m ≤ k) ∧
      StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) ∧
      AntitoneOn (Nat.stirlingSecond n) (Set.Icc m n) := by
  classical
  let IsMode (m : ℕ) :=
    m ∈ Set.Icc 1 n ∧ ∀ j ∈ Set.Icc 1 n, Nat.stirlingSecond n j ≤ Nat.stirlingSecond n m
  have hex : ∃ m, IsMode m := by
    obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc 1 n) (Nat.stirlingSecond n)
      ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    exact ⟨m, mem_Icc.mp hm, fun j hj ↦ hmax j (mem_Icc.mpr hj)⟩
  obtain ⟨hm, hmax⟩ := Nat.find_spec hex
  have hleast (j : ℕ) (hj : j ∈ Set.Icc 1 n)
      (heq : Nat.stirlingSecond n j = Nat.stirlingSecond n (Nat.find hex)) :
      Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, fun i hi ↦ heq ▸ hmax i hi⟩
  refine ⟨Nat.find hex, hm.1, hm.2, hmax, hleast, ?_, ?_⟩
  · apply strictMonoOn_of_lt_add_one Set.ordConnected_Icc
    intro j _ hj hj'
    by_contra! h
    have hjm := Nat.lt_of_succ_le hj'.2
    have hle := stirling_nonincrease hjm.le hm.2 h
    have hjn : j ∈ Set.Icc 1 n := ⟨hj.1, hj.2.trans hm.2⟩
    exact (not_le_of_gt hjm) (hleast j hjn (le_antisymm (hmax j hjn) hle))
  · apply antitoneOn_of_add_one_le Set.ordConnected_Icc
    intro j _ hj hj'
    have hnext : Nat.find hex + 1 ≤ n := Nat.add_le_add_right hj.1 1 |>.trans hj'.2
    have hfall := hmax (Nat.find hex + 1) ⟨by omega, hnext⟩
    exact stirling_nonincrease_step hj.1 (Nat.lt_of_succ_le hj'.2) hfall

private theorem partition_bounds (hn : 1 ≤ n) (S : Partition n) :
    1 ≤ S.parts.card ∧ S.parts.card ≤ n := by
  have h : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  exact ⟨card_pos.mpr (S.parts_nonempty h.ne_empty), by simpa using S.card_parts_le_card⟩

private theorem total_siteCount (x : Alignment n L r) (c : Finset (Fin n)) (j : Fin L) :
    siteCount x c j = c.card := by
  simpa [siteCount, variantCount] using
    sum_card_fiberwise_eq_card_filter c (univ : Finset (Fin (r j + 1))) (fun i ↦ x i j)

private theorem prior_nonneg (K : ℕ) (S : Partition n) : 0 ≤ partitionPrior K S := by
  unfold partitionPrior
  split <;> positivity

private theorem prior_on_group (hk : k ∈ Icc 1 K) {S : Partition n}
    (hS : S ∈ partitionsWith n k) :
    partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n k : ℝ)⁻¹ := by
  unfold partitionPrior
  rw [(mem_filter.mp hS).2, ite_eq_left (mem_Icc.mp hk)]

private theorem prior_group_mass (hKn : K ≤ n) (hk : k ∈ Icc 1 K) :
    ∑ S ∈ partitionsWith n k, partitionPrior K S = (K : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < Nat.stirlingSecond n k := by
    exact_mod_cast stirling_pos (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans hKn)
  rw [sum_congr rfl (fun S hS ↦ prior_on_group hk hS), sum_const, card_partitionsWith, nsmul_eq_mul,
    mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one]

private theorem prior_total (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∑ S : Partition n, partitionPrior K S = 1 := by
  calc
    _ = ∑ S ∈ univ.filter (fun S : Partition n ↦ S.parts.card ∈ Icc 1 K), partitionPrior K S :=
      (sum_subset (filter_subset _ _) fun S _ hS ↦ by
        have h : ¬ (1 ≤ S.parts.card ∧ S.parts.card ≤ K) := by
          simpa only [mem_filter, mem_univ, true_and, mem_Icc] using hS
        exact ite_eq_right h).symm
    _ = ∑ k ∈ Icc 1 K, ∑ S ∈ partitionsWith n k, partitionPrior K S :=
      (sum_fiberwise_eq_sum_filter univ (Icc 1 K) (fun S : Partition n ↦ S.parts.card)
        (partitionPrior K)).symm
    _ = 1 := by
      rw [sum_congr rfl (fun k hk ↦ prior_group_mass hKn hk), sum_const, Nat.card_Icc]
      simp [nsmul_eq_mul, ne_of_gt (show (0 : ℝ) < K by exact_mod_cast hK)]

private theorem likelihood_by_counts (x : Alignment n L r) (S : Partition n)
    (θ : Frequencies r S) :
    sequenceLikelihood x S θ = ∏ c : S.parts, ∏ j : Fin L, ∏ a,
      ENNReal.ofReal (θ c j a) ^ variantCount x c.val j a := by
  unfold sequenceLikelihood
  refine prod_congr rfl fun c _ ↦ prod_congr rfl fun j _ ↦ ?_
  simp only [variantCount, ← prod_const]
  exact (prod_fiberwise' c.val (fun i ↦ x i j) (fun a ↦ ENNReal.ofReal (θ c j a))).symm

private theorem lintegral_pi_product {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : (i : ι) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : (i : ι) → Ω i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ θ, ∏ i, f i (θ i) ∂Measure.pi μ = ∏ i, ∫⁻ t, f i t ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _
    (iIndepFun_pi (fun i ↦ (hf i).aemeasurable))
    (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  exact prod_congr rfl fun i _ ↦ (measurePreserving_eval μ i).lintegral_comp (hf i)

private theorem gamma_factor_pos {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i)
    (b : Fin (d + 1) → ℕ) :
    0 < (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, (b i : ℝ))) *
      ∏ i, Real.Gamma (a i + b i) / Real.Gamma (a i) := by
  have hs : 0 < ∑ i, a i := sum_pos (fun i _ ↦ ha i) univ_nonempty
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos hs)
    (Real.Gamma_pos_of_pos (by positivity))) (prod_pos fun i _ ↦ ?_)
  exact div_pos (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)))
    (Real.Gamma_pos_of_pos (ha i))

private theorem dirichlet_monomial {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i)
    (b : Fin (d + 1) → ℕ) :
    ∫⁻ t, (∏ i, ENNReal.ofReal (t i) ^ b i) ∂dirichletMeasure a =
      ENNReal.ofReal ((Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, (b i : ℝ))) *
        ∏ i, Real.Gamma (a i + b i) / Real.Gamma (a i)) := by
  have hb (i : Fin (d + 1)) : 0 < a i + b i :=
    add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  rw [lintegral_dirichletMeasure a (measurable_prod_ofReal_pow b)]
  simp_rw [dirichletDensity_mul_prod_pow]
  rw [lintegral_dirichletDensity hb, ← ENNReal.ofReal_div_of_pos (multiBeta_pos ha (by omega))]
  congr 1
  rw [multiBeta, multiBeta, sum_add_distrib, prod_div_distrib, div_div_eq_mul_div, div_mul_div_comm]
  ring

private theorem gammaLikelihood_pos (x : Alignment n L r)
    {α : (j : Fin L) → Fin (r j + 1) → ℝ} (hα : ∀ j a, 0 < α j a) (S : Partition n) :
    0 < gammaLikelihood x α S := by
  unfold gammaLikelihood
  refine prod_pos fun c _ ↦ prod_pos fun j _ ↦ ?_
  simpa only [siteCount, Nat.cast_sum] using gamma_factor_pos (hα j) (variantCount x c.val j)

private theorem marginal_eq_gamma (x : Alignment n L r)
    {α : (j : Fin L) → Fin (r j + 1) → ℝ} (hα : ∀ j a, 0 < α j a) (S : Partition n) :
    marginalLikelihood x α S = ENNReal.ofReal (gammaLikelihood x α S) := by
  have (j : Fin L) : IsProbabilityMeasure (dirichletMeasure (α j)) :=
    isProbabilityMeasure_dirichletMeasure (hα j)
  let f (c : S.parts) (j : Fin L) (t : Fin (r j + 1) → ℝ) :=
    ∏ a, ENNReal.ofReal (t a) ^ variantCount x c.val j a
  have hf (c : S.parts) (j : Fin L) : Measurable (f c j) :=
    measurable_prod_ofReal_pow (variantCount x c.val j)
  unfold marginalLikelihood frequencyPrior gammaLikelihood
  simp_rw [likelihood_by_counts]
  change (∫⁻ θ, (∏ c : S.parts, ∏ j, f c j (θ c j)) ∂
      Measure.pi (fun _ : S.parts ↦ Measure.pi fun j ↦ dirichletMeasure (α j))) = _
  have hfBlock (c : S.parts) :
      Measurable (fun t : (j : Fin L) → Fin (r j + 1) → ℝ ↦ ∏ j, f c j (t j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hf c j).comp (measurable_pi_apply j)
  rw [lintegral_pi_product _ _ hfBlock]
  have hsite (c : S.parts) (j : Fin L) :
      ∫⁻ t, f c j t ∂dirichletMeasure (α j) =
        ENNReal.ofReal ((Real.Gamma (∑ a, α j a) /
          Real.Gamma ((∑ a, α j a) + ∑ a, (variantCount x c.val j a : ℝ))) *
          ∏ a, Real.Gamma (α j a + variantCount x c.val j a) / Real.Gamma (α j a)) :=
    dirichlet_monomial (hα j) (variantCount x c.val j)
  simp_rw [lintegral_pi_product _ (f _) (hf _), hsite]
  simp only [siteCount, Nat.cast_sum]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · refine prod_congr rfl fun c _ ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg]
    exact fun j _ ↦ (gamma_factor_pos (hα j) (variantCount x c.val j)).le
  · exact fun c _ ↦ prod_nonneg fun j _ ↦
      (gamma_factor_pos (hα j) (variantCount x c.val j)).le

private theorem posterior_normalized (hK : 1 ≤ K) (hKn : K ≤ n) (x : Alignment n L r)
    {α : (j : Fin L) → Fin (r j + 1) → ℝ} (hα : ∀ j a, 0 < α j a) :
    0 < evidence x α K ∧
      (∀ S : Partition n, 0 ≤ posterior x α K S) ∧
      (∑ S : Partition n, posterior x α K S) = 1 ∧
      ∀ S : Partition n, posterior x α K S =
        (evidence x α K)⁻¹ * (marginalLikelihood x α S).toReal * partitionPrior K S := by
  have hweight (S : Partition n) : 0 ≤ posteriorWeight x α K S :=
    mul_nonneg ENNReal.toReal_nonneg (prior_nonneg K S)
  have hcard : 0 < (partitionsWith n 1).card := by
    rw [card_partitionsWith]
    exact stirling_pos le_rfl (hK.trans hKn)
  obtain ⟨S, hS⟩ := card_pos.mp hcard
  have hprior : 0 < partitionPrior K S := by
    rw [prior_on_group (mem_Icc.mpr ⟨le_rfl, hK⟩) hS]
    have h : (0 : ℝ) < Nat.stirlingSecond n 1 := by
      exact_mod_cast stirling_pos le_rfl (hK.trans hKn)
    positivity
  have hSpos : 0 < posteriorWeight x α K S := by
    unfold posteriorWeight
    rw [marginal_eq_gamma x hα S, ENNReal.toReal_ofReal (gammaLikelihood_pos x hα S).le]
    exact mul_pos (gammaLikelihood_pos x hα S) hprior
  have hE : 0 < evidence x α K :=
    sum_pos' (fun T _ ↦ hweight T) ⟨S, mem_univ _, hSpos⟩
  refine ⟨hE, fun T ↦ div_nonneg (hweight T) hE.le, ?_, fun T ↦ ?_⟩
  · simp only [posterior, ← sum_div]
    exact div_self hE.ne'
  · unfold posterior posteriorWeight
    rw [div_eq_inv_mul, mul_assoc]

end Helpers

/-- The hierBAPS model for aligned sequences: the cluster count is uniform on `1,…,K`,
conditionally each unlabeled partition is uniform, and integrating independent Dirichlet
frequency vectors gives the displayed Gamma-product likelihood and a normalized posterior
proportional to likelihood times prior. Variant counts are derived from the observations;
the conditional likelihood is a product of individual categorical probabilities and contains
no multinomial count coefficients. The hypotheses require `1 ≤ K ≤ n`, nonempty site
alphabets (represented as `Fin (r j + 1)`), and strictly positive Dirichlet parameters.

The Stirling partition counts satisfy the alternating-sum formula and are strictly increasing
up to their least maximizer on `1,…,n`, then nonincreasing. Per-partition prior mass strictly
decreases with the number of blocks up to that least maximizer. Restricting to a first-stage block
cannot add polymorphic sites. The source describes improved resolution of nested lineages
and stochastic posterior maximization as biological and computational context; neither an
unconditional power improvement nor convergence of a search algorithm is asserted here.

Source: L. Cheng, T. R. Connor, J. Sirén, D. M. Aanensen, and J. Corander,
"Hierarchical and spatially explicit clustering of DNA sequences with BAPS software",
Molecular Biology and Evolution (2013), Materials and Methods and Results,
https://doi.org/10.1093/molbev/mst028. -/
public theorem uniformOnK_dirichlet_clustering (n L K : ℕ) (r : Fin L → ℕ)
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (hK : 1 ≤ K) (hKn : K ≤ n) (hα : ∀ j a, 0 < α j a) :
    (∀ k : ℕ, (partitionsWith n k).card = Nat.stirlingSecond n k ∧
      (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n) ∧
    (∀ S : Partition n, 1 ≤ S.parts.card ∧ S.parts.card ≤ n) ∧
    (∀ (c : Finset (Fin n)) (j : Fin L), siteCount x c j = c.card) ∧
    ((∀ S : Partition n, 0 ≤ partitionPrior K S) ∧
      (∑ S : Partition n, partitionPrior K S) = 1) ∧
    (∀ k ∈ Finset.Icc 1 K,
      (∑ S ∈ partitionsWith n k, partitionPrior K S) = (K : ℝ)⁻¹ ∧
      ∀ S ∈ partitionsWith n k,
        partitionPrior K S / (K : ℝ)⁻¹ = (Nat.stirlingSecond n k : ℝ)⁻¹) ∧
    (∀ S : Partition n, S.parts.card ≤ K →
      partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹) ∧
    (∀ (S : Partition n) (θ : Frequencies r S), sequenceLikelihood x S θ =
      ∏ c : S.parts, ∏ j : Fin L, ∏ a,
        ENNReal.ofReal (θ c j a) ^ variantCount x c.val j a) ∧
    (∀ S : Partition n, IsProbabilityMeasure (frequencyPrior α S)) ∧
    (∀ S : Partition n, marginalLikelihood x α S = ENNReal.ofReal (gammaLikelihood x α S)) ∧
    (0 < evidence x α K ∧
      (∀ S : Partition n, 0 ≤ posterior x α K S) ∧
      (∑ S : Partition n, posterior x α K S) = 1 ∧
      ∀ S : Partition n, posterior x α K S =
        (evidence x α K)⁻¹ * (marginalLikelihood x α S).toReal * partitionPrior K S) ∧
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m) ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k = Nat.stirlingSecond n m → m ≤ k) ∧
      StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) ∧
      AntitoneOn (Nat.stirlingSecond n) (Set.Icc m n) ∧
      ∀ S T : Partition n, S.parts.card < T.parts.card → T.parts.card ≤ K →
        T.parts.card ≤ m → partitionPrior K T < partitionPrior K S) ∧
    (Nat.stirlingSecond n 1 = 1 ∧ Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1) ∧
    (∀ c : Finset (Fin n),
      polymorphicSites x c ⊆ polymorphicSites x Finset.univ ∧
      (polymorphicSites x c).card ≤ (polymorphicSites x Finset.univ).card)
    := by
  classical
  have hn := hK.trans hKn
  have hbounds := partition_bounds hn
  have hmass (S : Partition n) (hS : S.parts.card ≤ K) :
      partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹ :=
    ite_eq_left ⟨(hbounds S).1, hS⟩
  refine ⟨fun k ↦ ⟨card_partitionsWith n k, stirling_explicit n k⟩, hbounds, total_siteCount x,
    ⟨prior_nonneg K, prior_total hK hKn⟩, ?_, hmass, likelihood_by_counts x, ?_,
    marginal_eq_gamma x hα, posterior_normalized hK hKn x hα, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨prior_group_mass hKn hk, fun S hS ↦ ?_⟩
    rw [prior_on_group hk hS, mul_comm, mul_div_cancel_right₀]
    positivity
  · intro S
    have (j : Fin L) : IsProbabilityMeasure (dirichletMeasure (α j)) :=
      isProbabilityMeasure_dirichletMeasure (hα j)
    unfold frequencyPrior
    infer_instance
  · obtain ⟨m, hm₁, hmn, hmax, hleast, hmono, hanti⟩ := stirling_mode hn
    refine ⟨m, hm₁, hmn, hmax, hleast, hmono, hanti, ?_⟩
    intro S T hST hTK hTm
    rw [hmass T hTK, hmass S (hST.le.trans hTK)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have hSpos := stirling_pos (hbounds S).1 (hbounds S).2
    have hTpos := stirling_pos (hbounds T).1 (hbounds T).2
    apply (inv_lt_inv₀ (by exact_mod_cast hTpos) (by exact_mod_cast hSpos)).mpr
    exact_mod_cast hmono ⟨(hbounds S).1, hST.le.trans hTm⟩ ⟨(hbounds T).1, hTm⟩ hST
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨Nat.stirlingSecond_one_right q, by simpa using stirling_two q⟩
  · intro c
    have hsub : polymorphicSites x c ⊆ polymorphicSites x Finset.univ := by
      intro j hj
      simp only [polymorphicSites, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨i, _, i', _, hne⟩ := hj
      exact ⟨i, i', hne⟩
    exact ⟨hsub, Finset.card_le_card hsub⟩

end WantedExt.Biology.UniformOnKClusteringWanted
