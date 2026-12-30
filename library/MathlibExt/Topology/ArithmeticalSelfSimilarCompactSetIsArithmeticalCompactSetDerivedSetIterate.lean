/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Iterate
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Derived sets of arithmetical compact sets

The `n`-th derived set of an arithmetical compact set is arithmetical.

## References

* J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24 (2024), Article A21,
  pp. 1–22, Proposition 2 (layer scaling, p. 3) and Proposition 7 (p. 6).
  https://doi.org/10.5281/zenodo.10680405
-/

namespace MetaMathlibExt

open Ordinal Filter Topology
open scoped Pointwise

/-- **Compactness of the iterated derived sets.** Every finite iterate of the derived set of a
self-similar compact set of module `μ` and ratio `ρ` is compact, including the zeroth iterate. -/
public theorem IsSelfSimilarCompactSet.isCompact_iterate_derivedSet {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) (m : ℕ) :
    IsCompact (derivedSet^[m] K) := by
  induction m with
  | zero => exact (isSelfSimilarCompactSet_iff.mp hK).2.2.1
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.of_isClosed_subset (isClosed_derivedSet _)
      ((isClosed_iff_derivedSet_subset _).mp ih.isClosed)

/-- **Shifting layers by iterating the derived set.** For every set $K \subseteq \mathbb{R}$ and
natural numbers $j$ and $w$, the $w$-th layer of the $j$-th derived set of $K$ is the
$(w + j)$-th layer of $K$. -/
public theorem selfSimilarLayer_iterate_derivedSet {K : Set ℝ} (j w : ℕ) :
    selfSimilarLayer (derivedSet^[j] K) w = selfSimilarLayer K (w + j) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← selfSimilarLayer_succ, ih]
    congr 1
    omega

namespace isArithmeticalCompactSet_derivedSet_iterate

private theorem image_derivedSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) (s : Set X) :
    derivedSet (f '' s) = f '' derivedSet s := by
  apply Set.Subset.antisymm _ (hf.continuous.image_derivedSet hf.injective)
  intro y hy
  have hy_range : y ∈ Set.range f :=
    hf.isClosed_range.closure_subset
      (closure_mono (Set.image_subset_range f s) (derivedSet_subset_closure _ hy))
  obtain ⟨x, rfl⟩ := hy_range
  refine ⟨x, ?_, rfl⟩
  simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hy ⊢
  rwa [← Set.image_singleton, ← Set.image_sdiff hf.injective, hf.closure_image_eq,
    hf.injective.mem_set_image] at hy

private theorem derivedSet_smul {c : ℝ} (hc : c ≠ 0) (A : Set ℝ) :
    derivedSet (c • A) = c • derivedSet A := by
  let e := Homeomorph.mulLeft₀ c hc
  have h := image_derivedSet e.isClosedEmbedding A
  change derivedSet (e '' A) = e '' derivedSet A at h ⊢
  exact h

private theorem smul_iterate {c : ℝ} (hc : c ≠ 0) (A : Set ℝ) (m : ℕ) :
    c • derivedSet^[m] A = derivedSet^[m] (c • A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivedSet_smul hc, ih]

private theorem isClosed_of_isSelfSimilar {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) : IsClosed K :=
  (isSelfSimilarCompactSet_iff.mp hK).2.2.1.isClosed

private theorem antitone_iterate {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) :
    Antitone fun m => derivedSet^[m] K := by
  apply Monotone.antitone_iterate_of_map_le (fun _ _ h => derivedSet_mono _ _ h)
  exact (isClosed_iff_derivedSet_subset K).mp (isClosed_of_isSelfSimilar hK)

private theorem subset_iterate {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) (m : ℕ) :
    derivedSet^[m] K ⊆ K := by
  simpa using antitone_iterate hK (Nat.zero_le m)

/-- If `K` is a self-similar compact set of module `μ` and ratio `ρ`, then `ρ * y` lies in the
`i`-th derived set of `K` exactly when `y` lies in the `(i + μ)`-th. -/
private theorem mul_mem_iterate_iff {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) (i : ℕ) (y : ℝ) :
    ρ * y ∈ derivedSet^[i] K ↔ y ∈ derivedSet^[i + μ] K := by
  have hρ : ρ ≠ 0 := (zero_lt_one.trans (isSelfSimilarCompactSet_iff.mp hK).1).ne'
  rw [Function.iterate_add_apply, ← Set.smul_mem_smul_set_iff₀ hρ (derivedSet^[i] _) y,
    smul_iterate hρ, hK.smul_derivedSet_iterate, smul_eq_mul]

/-- If `K` is a self-similar compact set of module `μ` and ratio `ρ`, and `A` is a subset of `K`
such that `ρ * x ∈ A` for every `x ∈ A`, then `A` contains no point other than `0`. Indeed `K` is
bounded and has no negative point, while the points `ρ ^ j * x` are unbounded for `x > 0`. -/
private theorem subset_singleton_of_mul_mem {K A : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) (hA : A ⊆ K) (hmul : ∀ x ∈ A, ρ * x ∈ A) :
    A ⊆ {0} := by
  intro x hx
  by_contra hne
  obtain ⟨hρ, -, hcompact, hnonneg, -⟩ := isSelfSimilarCompactSet_iff.mp hK
  have hpow (j : ℕ) : ρ ^ j * x ∈ A := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact hmul _ ih
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const
    (lt_of_le_of_ne (hnonneg (hA hx)) (Ne.symm hne))).eventually_gt_atTop M).exists
  exact hj.not_ge (hM (hA (hpow j)))

private theorem scalar_pos {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) : (1 : ℝ) < ρ := by
  have h2 : 2 ≤ ρ := hK.1
  exact_mod_cast (by omega : 1 < ρ)

private theorem scalar_ne_zero {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) : (ρ : ℝ) ≠ 0 :=
  (zero_lt_one.trans (scalar_pos hK)).ne'

private theorem not_dvd_one {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) : ¬ ρ ∣ 1 := by
  intro h
  have h2 : 2 ≤ ρ := hK.1
  have hle := Nat.le_of_dvd (by norm_num) h
  omega

private theorem mem_of_mem_diff {K : Set ℝ} {ρ : ℕ} {κ : ℕ → ℕ}
    (hκ : K \ {0} = {x | ∃ n k : ℕ, ¬ ρ ∣ n ∧ κ n ≤ k ∧ x = n / (ρ : ℝ) ^ k})
    {n k : ℕ} (hn : ¬ ρ ∣ n) (hk : κ n ≤ k) :
    (n : ℝ) / (ρ : ℝ) ^ k ∈ K \ {0} := by
  rw [hκ]
  exact ⟨n, k, hn, hk, rfl⟩

private theorem module_pos {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) : 0 < μ := by
  by_contra h
  obtain rfl : μ = 0 := Nat.eq_zero_of_not_pos h
  have hS := hK.isSelfSimilarCompactSet
  obtain ⟨κ, hκ⟩ := hK.2.2
  have hx := mem_of_mem_diff hκ (not_dvd_one hK) le_rfl
  exact hx.2 (subset_singleton_of_mul_mem hS subset_rfl
    (fun x => (mul_mem_iterate_iff hS 0 x).mpr) hx.1)

/-- If `K` is a quasi-arithmetical compact set of module `μ` and ratio `ρ`, and `x` lies in the
`j`-th derived set of `K`, then `x / ρ ^ i` lies in the `(j + i)`-th derived set of `K`. -/
private theorem div_pow_mem_iterate {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) {j : ℕ} {x : ℝ} (hx : x ∈ derivedSet^[j] K)
    (i : ℕ) : x / (ρ : ℝ) ^ i ∈ derivedSet^[j + i] K := by
  have hS := hK.isSelfSimilarCompactSet
  have hμ := module_pos hK
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    refine antitone_iterate hS (by omega : j + (i + 1) ≤ j + i + μ) ?_
    rw [← mul_mem_iterate_iff hS, pow_succ, ← div_div, mul_div_cancel₀ _ (scalar_ne_zero hK)]
    exact ih

private theorem layer_mem_smul_iff {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) (v : ℕ) (y : ℝ) :
    ρ * y ∈ selfSimilarLayer K v ↔ y ∈ selfSimilarLayer K (v + μ) := by
  simp only [selfSimilarLayer, Set.mem_sdiff, mul_mem_iterate_iff hK, Nat.add_right_comm v 1 μ]

private theorem mem_layer_div_pow {K : Set ℝ} {μ : ℕ} {ρ x : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {v : ℕ} (hx : x ∈ selfSimilarLayer K v) (j : ℕ) :
    x / ρ ^ j ∈ selfSimilarLayer K (v + j * μ) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hρ : ρ ≠ 0 := (zero_lt_one.trans (isSelfSimilarCompactSet_iff.mp hK).1).ne'
    have h1 : x / ρ ^ (j + 1) ∈ selfSimilarLayer K (v + j * μ + μ) := by
      refine (layer_mem_smul_iff hK (v + j * μ) (x / ρ ^ (j + 1))).mp ?_
      have e : ρ * (x / ρ ^ (j + 1)) = x / ρ ^ j := by
        rw [pow_succ]
        field_simp
      rw [e]
      exact ih
    have hidx : v + (j + 1) * μ = v + j * μ + μ := by rw [Nat.succ_mul]; omega
    rw [hidx]
    exact h1

private theorem iInter_subset_singleton {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) :
    ⋂ m, derivedSet^[m] K ⊆ {0} := by
  have hS := hK.isSelfSimilarCompactSet
  refine subset_singleton_of_mul_mem hS (Set.iInter_subset _ 0) fun x hx => ?_
  rw [Set.mem_iInter] at hx ⊢
  exact fun m => (mul_mem_iterate_iff hS m x).mpr (hx (m + μ))

private theorem exists_layer {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) {x : ℝ} (hx : x ∈ K) (hx0 : x ≠ 0) :
    ∃ u, x ∈ selfSimilarLayer K u := by
  by_contra! h
  refine hx0 (iInter_subset_singleton hK (Set.mem_iInter.mpr fun m => ?_))
  induction m with
  | zero => exact hx
  | succ m ih => exact not_not.mp fun hm => h m ⟨ih, hm⟩

private theorem zero_mem_iterate {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) (m : ℕ) :
    0 ∈ derivedSet^[m] K := by
  have hS := hK.isSelfSimilarCompactSet
  obtain ⟨κ, hκ⟩ := hK.2.2
  have hx := (mem_of_mem_diff hκ (not_dvd_one hK) le_rfl).1
  have hlim := (tendsto_const_nhds (x := ((1 : ℕ) : ℝ) / (ρ : ℝ) ^ κ 1)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (scalar_pos hK))
  refine (hS.isCompact_iterate_derivedSet m).isClosed.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  exact antitone_iterate hS (by omega : m ≤ 0 + i) (div_pow_mem_iterate hK hx i)

private theorem selfSimilar_transfer {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) (j : ℕ) :
    IsSelfSimilarCompactSet (derivedSet^[j] K) μ (ρ : ℝ) := by
  have hS := hK.isSelfSimilarCompactSet
  have hρ0 : (ρ : ℝ) ≠ 0 := scalar_ne_zero hK
  refine isSelfSimilarCompactSet_iff.mpr
    ⟨scalar_pos hK, ⟨0, zero_mem_iterate hK j⟩, hS.isCompact_iterate_derivedSet j, ?_, ?_, ?_⟩
  · exact (subset_iterate hS j).trans (isSelfSimilarCompactSet_iff.mp hS).2.2.2.1
  · exact (isSelfSimilarCompactSet_iff.mp hS).2.2.2.2.1.mono le_rfl (subset_iterate hS j)
  · have e1 : derivedSet^[μ + j] K = derivedSet^[μ] (derivedSet^[j] K) :=
      Function.iterate_add_apply _ _ _ _
    have e2 : derivedSet^[μ + j] K = derivedSet^[j] (derivedSet^[μ] K) := by
      rw [add_comm μ j]
      exact Function.iterate_add_apply _ _ _ _
    rw [← e1, e2, smul_iterate hρ0 _ j, hS.smul_derivedSet_iterate]

private theorem quasi_transfer {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) (j : ℕ) :
    IsQuasiArithmeticalCompactSet (derivedSet^[j] K) μ ρ := by
  have hS := hK.isSelfSimilarCompactSet
  obtain ⟨κ, hκ⟩ := hK.2.2
  let S (n : ℕ) : Set ℕ := {k | κ n ≤ k ∧ (n : ℝ) / (ρ : ℝ) ^ k ∈ derivedSet^[j] K}
  refine ⟨hK.1, selfSimilar_transfer hK j, fun n => sInf (S n), ?_⟩
  ext x
  constructor
  · rintro ⟨hxD, hx0⟩
    obtain ⟨n, k, hn, hk, rfl⟩ := hκ.subset ⟨subset_iterate hS j hxD, hx0⟩
    exact ⟨n, k, hn, Nat.sInf_le ⟨hk, hxD⟩, rfl⟩
  · rintro ⟨n, k, hn, hk, rfl⟩
    have hne : (S n).Nonempty := by
      have h := div_pow_mem_iterate hK (j := 0) (mem_of_mem_diff hκ hn le_rfl).1 j
      rw [div_div, ← pow_add, Nat.zero_add] at h
      exact ⟨κ n + j, Nat.le_add_right _ _, h⟩
    obtain ⟨hκn, hmem⟩ := Nat.sInf_mem hne
    have h := div_pow_mem_iterate hK hmem (k - sInf (S n))
    rw [div_div, ← pow_add, Nat.add_sub_cancel' hk] at h
    exact ⟨antitone_iterate hS (Nat.le_add_right _ _) h,
      (mem_of_mem_diff hκ hn (hκn.trans hk)).2⟩

/-- If `K` is a quasi-arithmetical compact set of module `μ` and ratio `ρ`, and `m` is positive,
then the un-normalized stability gauge of `m` is `ℓ * μ - u` for some `ℓ` and `u` such that
`m / ρ ^ ℓ` lies in the layer of `K` of index `u`. -/
private theorem exists_gaugeIndex_eq {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) {m : ℕ} (hm : 0 < m) :
    ∃ ℓ u : ℕ, (m : ℝ) / (ρ : ℝ) ^ ℓ ∈ selfSimilarLayer K u ∧
      stabilityGaugeIndex K μ ρ m = ((ℓ * μ : ℕ) : ℤ) - u := by
  obtain ⟨κ, hκ⟩ := hK.2.2
  have hρ : 2 ≤ ρ := hK.1
  obtain ⟨v, n, hn, hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' ρ (by omega)
  have hx := mem_of_mem_diff hκ hn le_rfl
  obtain ⟨u, hu⟩ := exists_layer hK hx.1 hx.2
  have hcast : (ρ : ℝ) ^ v * n = m := by exact_mod_cast hmn.symm
  rw [← mul_div_mul_left _ _ (pow_ne_zero v (scalar_ne_zero hK)), ← pow_add, hcast] at hu
  have hne : {ℓ : ℕ | ∃ u, (m : ℝ) / (ρ : ℝ) ^ ℓ ∈ selfSimilarLayer K u}.Nonempty :=
    ⟨v + κ n, u, hu⟩
  exact ⟨_, _, Nat.sInf_mem (s := {u | _ ∈ selfSimilarLayer K u}) (Nat.sInf_mem hne), rfl⟩

private theorem gaugeIndex_eq {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) (j : ℕ) {m : ℕ} (hm : 0 < m) :
    stabilityGaugeIndex (derivedSet^[j] K) μ ρ m
      = stabilityGaugeIndex K μ ρ m + j := by
  obtain ⟨p, a, ha, hp⟩ := exists_gaugeIndex_eq hK hm
  obtain ⟨q, b, hb, hq⟩ := exists_gaugeIndex_eq (quasi_transfer hK j) hm
  rw [selfSimilarLayer_iterate_derivedSet] at hb
  have h := isQuasiArithmeticalCompactSet_layer_index hK ha hb
  rw [hp, hq]
  push_cast at h ⊢
  linarith

private theorem gauge_eq {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsQuasiArithmeticalCompactSet K μ ρ) (j : ℕ) {m : ℕ} (hm : 0 < m) :
    stabilityGauge (derivedSet^[j] K) μ ρ m = stabilityGauge K μ ρ m := by
  have h1 := gaugeIndex_eq hK j hm
  have h2 := gaugeIndex_eq hK j (by norm_num : 0 < 1)
  unfold stabilityGauge
  omega

private theorem mem_layer_mul_pow {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) {v j : ℕ} {y : ℝ}
    (hy : y ∈ selfSimilarLayer K (v + j * μ)) :
    ρ ^ j * y ∈ selfSimilarLayer K v := by
  induction j generalizing v y with
  | zero => simpa using hy
  | succ j ih =>
    have hidx : v + (j + 1) * μ = (v + μ) + j * μ := by rw [Nat.succ_mul]; omega
    rw [hidx] at hy
    have h1 := ih hy
    have hpow : ρ ^ (j + 1) * y = ρ * (ρ ^ j * y) := by rw [pow_succ', mul_assoc]
    rw [hpow]
    exact (layer_mem_smul_iff hK v _).mpr h1

/-- **Scaling self-similar layers.** If `K` is self-similar with module `μ` and ratio `ρ`,
multiplication by `ρ ^ j` takes its layer of index `v + j * μ` onto its layer of index `v`. -/
public theorem _root_.MetaMathlibExt.IsSelfSimilarCompactSet.layer_image_mul_pow
    {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ) (v j : ℕ) :
    (fun y => ρ ^ j * y) '' selfSimilarLayer K (v + j * μ) = selfSimilarLayer K v := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_layer_mul_pow hK hy
  · intro hx
    have hρ : ρ ≠ 0 := (zero_lt_one.trans (isSelfSimilarCompactSet_iff.mp hK).1).ne'
    refine ⟨x / ρ ^ j, mem_layer_div_pow hK hx j, ?_⟩
    change ρ ^ j * (x / ρ ^ j) = x
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero j hρ)

private def shiftEnum (μ ρ n : ℕ) (t : ℕ → Ordinal.{0} → ℝ) : ℕ → Ordinal.{0} → ℝ :=
  fun v β => if n ≤ v then t (v - n) β else (ρ : ℝ) ^ n * t (v + n * μ - n) β

private theorem shiftEnum_eq_of_le (μ ρ n : ℕ) (t : ℕ → Ordinal.{0} → ℝ) {v : ℕ}
    (h : n ≤ v) (β : Ordinal.{0}) :
    shiftEnum μ ρ n t v β = t (v - n) β := by
  simp [shiftEnum, h]

private theorem shiftEnum_eq_of_not_le (μ ρ n : ℕ) (t : ℕ → Ordinal.{0} → ℝ) {v : ℕ}
    (h : ¬ n ≤ v) (β : Ordinal.{0}) :
    shiftEnum μ ρ n t v β = (ρ : ℝ) ^ n * t (v + n * μ - n) β := by
  simp [shiftEnum, h]

private theorem shiftEnum_anti {K : Set ℝ} {μ ρ : ℕ}
    (hKq : IsQuasiArithmeticalCompactSet K μ ρ) (n : ℕ)
    {t : ℕ → Ordinal.{0} → ℝ}
    (ht : ∀ u, StrictAntiOn (t u) (Set.Iio (ω ^ ω))) (v : ℕ) :
    StrictAntiOn (shiftEnum μ ρ n t v) (Set.Iio (ω ^ ω)) := by
  intro a ha b hb hab
  by_cases hvn : n ≤ v
  · rw [shiftEnum_eq_of_le μ ρ n t hvn b, shiftEnum_eq_of_le μ ρ n t hvn a]
    exact ht (v - n) ha hb hab
  · rw [shiftEnum_eq_of_not_le μ ρ n t hvn b, shiftEnum_eq_of_not_le μ ρ n t hvn a]
    have hρpos : (0 : ℝ) < ρ := zero_lt_one.trans (scalar_pos hKq)
    exact mul_lt_mul_of_pos_left (ht (v + n * μ - n) ha hb hab) (pow_pos hρpos n)

private theorem shiftEnum_onto {K : Set ℝ} {μ ρ : ℕ}
    (hKq : IsQuasiArithmeticalCompactSet K μ ρ) (n : ℕ)
    {t : ℕ → Ordinal.{0} → ℝ}
    (htK : ∀ u, t u '' Set.Iio (ω ^ ω) = selfSimilarLayer (derivedSet^[n] K) u)
    (v : ℕ) :
    shiftEnum μ ρ n t v '' Set.Iio (ω ^ ω) = selfSimilarLayer K v := by
  by_cases hvn : n ≤ v
  · have efun : shiftEnum μ ρ n t v = t (v - n) :=
      funext fun β => shiftEnum_eq_of_le μ ρ n t hvn β
    rw [efun, htK (v - n), selfSimilarLayer_iterate_derivedSet n (v - n)]
    congr 1
    omega
  · have efun : shiftEnum μ ρ n t v = fun β => (ρ : ℝ) ^ n * t (v + n * μ - n) β :=
      funext fun β => shiftEnum_eq_of_not_le μ ρ n t hvn β
    have himg : (fun β => (ρ : ℝ) ^ n * t (v + n * μ - n) β) '' Set.Iio (ω ^ ω)
        = (fun y => (ρ : ℝ) ^ n * y) '' (t (v + n * μ - n) '' Set.Iio (ω ^ ω)) := by
      ext x
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨t (v + n * μ - n) β, ⟨β, hβ, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨β, hβ, rfl⟩, rfl⟩
        exact ⟨β, hβ, rfl⟩
    have hle : n ≤ v + n * μ := by
      have hμ := Nat.le_mul_of_pos_right n (module_pos hKq)
      omega
    have hw : v + n * μ - n + n = v + n * μ := Nat.sub_add_cancel hle
    rw [efun, himg, htK (v + n * μ - n), selfSimilarLayer_iterate_derivedSet n (v + n * μ - n), hw]
    exact hKq.isSelfSimilarCompactSet.layer_image_mul_pow v n

private theorem gaugeSet_eq {K : Set ℝ} {μ ρ : ℕ}
    (hKq : IsQuasiArithmeticalCompactSet K μ ρ) (n : ℕ) {m k : ℕ} (hm0 : m ≠ 0) :
    {x : ℝ | ∃ a b r : ℕ, m = a * b ∧
      stabilityGauge (derivedSet^[n] K) μ ρ m =
        stabilityGauge (derivedSet^[n] K) μ ρ a + stabilityGauge (derivedSet^[n] K) μ ρ b ∧
      x = b * (a * (ρ : ℝ) ^ r + 1) / (ρ : ℝ) ^ (r + k)}
    = {x : ℝ | ∃ a b r : ℕ, m = a * b ∧
      stabilityGauge K μ ρ m = stabilityGauge K μ ρ a + stabilityGauge K μ ρ b ∧
      x = b * (a * (ρ : ℝ) ^ r + 1) / (ρ : ℝ) ^ (r + k)} := by
  ext x
  constructor <;> rintro ⟨a, b, r, hm, hg, hx⟩
  · refine ⟨a, b, r, hm, ?_, hx⟩
    have ha0 : a ≠ 0 := fun hz => hm0 (by rw [hm, hz, zero_mul])
    have hb0 : b ≠ 0 := fun hz => hm0 (by rw [hm, hz, mul_zero])
    simpa only [gauge_eq hKq n (Nat.pos_of_ne_zero hm0),
      gauge_eq hKq n (Nat.pos_of_ne_zero ha0),
      gauge_eq hKq n (Nat.pos_of_ne_zero hb0)] using hg
  · refine ⟨a, b, r, hm, ?_, hx⟩
    have ha0 : a ≠ 0 := fun hz => hm0 (by rw [hm, hz, zero_mul])
    have hb0 : b ≠ 0 := fun hz => hm0 (by rw [hm, hz, mul_zero])
    simpa only [← gauge_eq hKq n (Nat.pos_of_ne_zero hm0),
      ← gauge_eq hKq n (Nat.pos_of_ne_zero ha0),
      ← gauge_eq hKq n (Nat.pos_of_ne_zero hb0)] using hg

end isArithmeticalCompactSet_derivedSet_iterate

open isArithmeticalCompactSet_derivedSet_iterate in
/-- **Derived sets of an arithmetical compact set are arithmetical (Proposition 7).** Let $K$ be
an arithmetical compact set of module $\mu$ and ratio $\rho$. For every natural number $n$, the
$n$-th derived set $K^{(n)}$ of $K$ (the set of accumulation points, iterated $n$ times, so that
$K^{(0)} = K$) is an arithmetical compact set of module $\mu$ and ratio $\rho$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 7. -/
public theorem isArithmeticalCompactSet_derivedSet_iterate {K : Set ℝ} {μ ρ : ℕ}
    (hK : IsArithmeticalCompactSet K μ ρ) (n : ℕ) :
    IsArithmeticalCompactSet (derivedSet^[n] K) μ ρ := by
  refine ⟨quasi_transfer hK.1 n, ?_⟩
  intro t ht htK u α hα m k hmdiv heq
  have hm0 : m ≠ 0 := fun hz => hmdiv (by rw [hz]; exact dvd_zero ρ)
  have hs_eq : shiftEnum μ ρ n t (u + n + 1) α = (m : ℝ) / (ρ : ℝ) ^ k := by
    rw [shiftEnum_eq_of_le μ ρ n t (by omega) α]
    have hidx : u + n + 1 - n = u + 1 := by omega
    rw [hidx]
    exact heq
  have hfin := hK.2 (shiftEnum μ ρ n t) (shiftEnum_anti hK.1 n ht)
    (shiftEnum_onto hK.1 n htK) (u + n) α hα m k hmdiv hs_eq
  have hrange : (Set.range fun r : ℕ => t u (ω * α + r))
      = Set.range fun r : ℕ => shiftEnum μ ρ n t (u + n) (ω * α + r) := by
    congr 1
    funext r
    have hidx : u + n - n = u := Nat.add_sub_cancel u n
    rw [shiftEnum_eq_of_le μ ρ n t (by omega) _, hidx]
  rw [hrange, gaugeSet_eq hK.1 n hm0]
  exact hfin

end MetaMathlibExt
