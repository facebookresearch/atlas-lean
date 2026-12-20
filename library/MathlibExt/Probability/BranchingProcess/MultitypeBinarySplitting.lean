/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Multitype Galton–Watson processes with binary splitting

In a multitype Galton–Watson process with *binary splitting* every individual of type `i` either
dies without offspring, with probability `1 - ρ i`, or splits into two individuals, with
probability `ρ i`, whose types form the ordered pair `(j, k)` with probability `K i j k`. Its
offspring generating function is `f s i = 1 - ρ i + ρ i ∑ⱼ ∑ₖ K i j k s j s k`
(`genFun_binaryOffspring`), and `binaryMean ρ K v i = ρ i ∑ⱼ ∑ₖ K i j k (v j + v k)` is the
mean offspring matrix `M` applied to `v` (`binaryMean_eq_sum_integral`), with
`M i l = ρ i ∑ⱼ ∑ₖ K i j k ([j = l] + [k = l])` the expected number of type-`l` children
(`meanMatrix_binaryOffspring`).

## Main results

For a nonnegative vector `v`:

* `extinctionProb_lt_one_of_le_binaryMean`: if `r v ≤ M v` for some `r > 1`, then every type `i`
  with `v i > 0` has extinction probability `q i < 1`.
* `extinctionProb_eq_one_of_binaryMean_le`: if `M v ≤ v` at every type of the support of `v`,
  each such type either has `(M v) i < v i` or can split into two individuals of its own type,
  and the types outside the support that these types can produce have `q = 1`, then every type of
  the support has `q i = 1`.

With `v` a nonnegative right eigenvector of `M` for an eigenvalue `r`, these give: the types
where `v > 0` survive with positive probability if `r > 1`, and die out almost surely if
`r ≤ 1`, provided the other two conditions hold.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer (1963), ch. II.
* B. A. Sevastyanov, *Verzweigungsprozesse*, Akademie-Verlag (1975), ch. V.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.MultitypeGaltonWatson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Binary splitting offspring law.** The offspring law of type `i` of a multitype Galton–Watson
process with binary splitting: no offspring with probability `1 - ρ i`, and one child of type `j`
and one of type `k`, the vector `e_j + e_k`, with probability `ρ i * K i j k`, where `K i j k` is
the probability that the two children of a splitting individual of type `i` have types `j` and
`k`, in this order. -/
noncomputable def binaryOffspring (ρ : ι → ℝ) (K : ι → ι → ι → ℝ) (i : ι) :
    Measure (ι → ℕ) :=
  ENNReal.ofReal (1 - ρ i) • Measure.dirac 0 +
    Measure.sum fun p : ι × ι =>
      ENNReal.ofReal (ρ i * K i p.1 p.2) • Measure.dirac (Pi.single p.1 1 + Pi.single p.2 1)

/-- **Binary splitting parameters.** Splitting probabilities `ρ i ∈ [0, 1]` and, for each type `i`,
a probability law `K i` on ordered pairs of types. -/
structure IsBinarySplitting (ρ : ι → ℝ) (K : ι → ι → ι → ℝ) : Prop where
  rho_nonneg : ∀ i, 0 ≤ ρ i
  rho_le_one : ∀ i, ρ i ≤ 1
  pair_nonneg : ∀ i j k, 0 ≤ K i j k
  sum_pair : ∀ i, ∑ j, ∑ k, K i j k = 1

/-- **Mean of a binary splitting applied to a vector.** The mean offspring matrix of a binary
splitting applied to `v`: `(M v) i = ρ i ∑ⱼ ∑ₖ K i j k (v j + v k)`
(`binaryMean_eq_sum_integral`). -/
noncomputable def binaryMean (ρ : ι → ℝ) (K : ι → ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ρ i * ∑ j, ∑ k, K i j k * (v j + v k)

omit [Fintype ι] in
private lemma lintegral_binaryOffspring [Finite ι] (ρ : ι → ℝ) (K : ι → ι → ι → ℝ)
    (g : (ι → ℕ) → ℝ≥0∞) (i : ι) :
    ∫⁻ x, g x ∂(binaryOffspring ρ K i) = ENNReal.ofReal (1 - ρ i) * g 0 +
      ∑' p : ι × ι, ENNReal.ofReal (ρ i * K i p.1 p.2) * g (Pi.single p.1 1 + Pi.single p.2 1) := by
  rw [binaryOffspring, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

namespace IsBinarySplitting

variable {ρ : ι → ℝ} {K : ι → ι → ι → ℝ}

omit [DecidableEq ι] in
private lemma sum_ofReal (h : IsBinarySplitting ρ K) (i : ι) (a : ι × ι → ℝ)
    (ha : ∀ p, 0 ≤ a p) :
    ∑' p : ι × ι, ENNReal.ofReal (ρ i * K i p.1 p.2) * ENNReal.ofReal (a p) =
      ENNReal.ofReal (∑ j, ∑ k, ρ i * K i j k * a (j, k)) := by
  rw [tsum_fintype, ← Fintype.sum_prod_type', ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (h.rho_nonneg i) (h.pair_nonneg i _ _)) (ha p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (h.rho_nonneg i) (h.pair_nonneg i _ _))]

theorem isProbabilityMeasure (h : IsBinarySplitting ρ K) (i : ι) :
    IsProbabilityMeasure (binaryOffspring ρ K i) := by
  constructor
  have h1 : 0 ≤ 1 - ρ i := by linarith [h.rho_le_one i]
  rw [← lintegral_one, lintegral_binaryOffspring]
  have := h.sum_ofReal i (fun _ => 1) (fun _ => zero_le_one)
  simp only [ENNReal.ofReal_one, mul_one] at this ⊢
  rw [this, ← ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (h.rho_nonneg i) (h.pair_nonneg i j k))]
  simp_rw [← Finset.mul_sum]
  rw [h.sum_pair i]
  simp

end IsBinarySplitting

variable {ρ : ι → ℝ} {K : ι → ι → ι → ℝ}

private lemma prod_pow_pair (s : ι → ℝ) (j k : ι) :
    ∏ l, s l ^ (Pi.single j 1 + Pi.single k 1 : ι → ℕ) l = s j * s k := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]; simp
  · rw [Finset.prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)]; simp

-- For a binary splitting (`IsBinarySplitting ρ K`) and `g ≥ 0`, integrals against the offspring
-- law are `∫ g ∂(ν i) = (1 - ρ i) g 0 + ∑ⱼ ∑ₖ ρ i K i j k g (e_j + e_k)`.
theorem integral_binaryOffspring (h : IsBinarySplitting ρ K) {g : (ι → ℕ) → ℝ}
    (hg : ∀ x, 0 ≤ g x) (i : ι) :
    ∫ x, g x ∂(binaryOffspring ρ K i) =
      (1 - ρ i) * g 0 + ∑ j, ∑ k, ρ i * K i j k * g (Pi.single j 1 + Pi.single k 1) := by
  have h1 : 0 ≤ 1 - ρ i := by linarith [h.rho_le_one i]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg)
    (measurable_of_countable g).aestronglyMeasurable, lintegral_binaryOffspring,
    h.sum_ofReal i _ (fun p => hg _),
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add (mul_nonneg h1 (hg 0))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (h.rho_nonneg i) (h.pair_nonneg i j k)) (hg _)),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg h1 (hg 0))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (h.rho_nonneg i) (h.pair_nonneg i j k)) (hg _)))]

/-- **Generating function of a binary splitting.** For a binary splitting (`IsBinarySplitting ρ K`)
and `s ≥ 0`, the offspring generating function is `f s i = 1 - ρ i + ρ i ∑ⱼ ∑ₖ K i j k s j s k`. -/
theorem genFun_binaryOffspring (h : IsBinarySplitting ρ K) {s : ι → ℝ} (hs : 0 ≤ s) (i : ι) :
    genFun (binaryOffspring ρ K) s i = 1 - ρ i + ρ i * ∑ j, ∑ k, K i j k * (s j * s k) := by
  rw [genFun, integral_binaryOffspring h fun x => Finset.prod_nonneg fun l _ =>
    pow_nonneg (hs l) _]
  simp_rw [prod_pow_pair]
  simp [Finset.mul_sum, mul_assoc]

/-- **The binary splitting mean is the mean matrix applied to a vector.** For a binary splitting
(`IsBinarySplitting ρ K`), `binaryMean ρ K v i = ∑ₗ M i l v l` with `M i l = ∫ x l ∂(ν i)` the
expected number of type-`l` children of a type-`i` individual. -/
theorem binaryMean_eq_sum_integral (h : IsBinarySplitting ρ K) (v : ι → ℝ) (i : ι) :
    binaryMean ρ K v i = ∑ l, (∫ x, (x l : ℝ) ∂(binaryOffspring ρ K i)) * v l := by
  have e : ∀ l, ∫ x, (x l : ℝ) ∂(binaryOffspring ρ K i) =
      ∑ j, ∑ k, ρ i * K i j k * ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) := by
    intro l
    rw [integral_binaryOffspring h (fun x => Nat.cast_nonneg _)]
    simp
  have hδ : ∀ j k, ∑ l, ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) * v l = v j + v k := by
    intro j k
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, Pi.single_apply,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc binaryMean ρ K v i
      = ∑ j, ∑ k, ρ i * K i j k * ∑ l, ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) * v l := by
        simp_rw [hδ, binaryMean, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ k, ∑ l, ρ i * K i j k * ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) * v l := by
        simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ l, ∑ k, ρ i * K i j k * ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) * v l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, ρ i * K i j k * ((Pi.single j 1 + Pi.single k 1 : ι → ℕ) l : ℝ) * v l :=
        Finset.sum_comm
    _ = ∑ l, (∫ x, (x l : ℝ) ∂(binaryOffspring ρ K i)) * v l := by
        simp_rw [e, Finset.sum_mul]

/-- **Mean matrix of a binary splitting.** For a binary splitting (`IsBinarySplitting ρ K`), the
mean offspring matrix is `M i l = ρ i ∑ⱼ ∑ₖ K i j k ([j = l] + [k = l])`. -/
theorem meanMatrix_binaryOffspring (h : IsBinarySplitting ρ K) (i l : ι) :
    meanMatrix (binaryOffspring ρ K) i l = ENNReal.ofReal (ρ i * ∑ j, ∑ k, K i j k *
      ((if j = l then 1 else 0) + (if k = l then 1 else 0))) := by
  have e : ∀ x : ι → ℕ, (x l : ℝ≥0∞) = ENNReal.ofReal (x l : ℝ) := fun x => by simp
  rw [meanMatrix]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => Nat.cast_nonneg _),
    integral_binaryOffspring h (fun x => Nat.cast_nonneg _)]
  · congr 1
    simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add, Pi.add_apply, Nat.cast_add,
      Pi.single_apply, Nat.cast_ite, Nat.cast_one, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_comm]
  · have := h.isProbabilityMeasure i
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Nat.cast_nonneg _)]
    simp_rw [← e]
    rw [lintegral_binaryOffspring]
    simp only [Pi.zero_apply, CharP.cast_eq_zero, mul_zero, zero_add, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simp [Pi.single_apply]; split_ifs <;> simp)

private lemma genFun_one_sub_smul (h : IsBinarySplitting ρ K) {ε : ℝ} {v : ι → ℝ}
    (hs : ∀ j, 0 ≤ 1 - ε * v j) (i : ι) :
    genFun (binaryOffspring ρ K) (fun j => 1 - ε * v j) i =
      1 - ε * binaryMean ρ K v i + ε ^ 2 * (ρ i * ∑ j, ∑ k, K i j k * (v j * v k)) := by
  rw [genFun_binaryOffspring h hs, binaryMean]
  have hK := h.sum_pair i
  have e : ∀ j k, K i j k * ((1 - ε * v j) * (1 - ε * v k)) =
      K i j k - ε * (K i j k * (v j + v k)) + ε ^ 2 * (K i j k * (v j * v k)) := by
    intro j k; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hK]
  ring

/-- **Survival from a supercritical vector.** For a binary splitting (`IsBinarySplitting ρ K`)
with mean matrix `M`, if `v ≥ 0` and `r v ≤ M v` for some `r > 1`, then every type `i` with
`v i > 0` has extinction probability `q i < 1`. -/
theorem extinctionProb_lt_one_of_le_binaryMean (h : IsBinarySplitting ρ K) {v : ι → ℝ}
    (hv : ∀ j, 0 ≤ v j) {r : ℝ} (hr : 1 < r) (hMv : ∀ i, r * v i ≤ binaryMean ρ K v i) :
    ∀ i, 0 < v i → extinctionProb (binaryOffspring ρ K) i < 1 := by
  -- For small `ε > 0` the point `s = 1 - ε v` of `[0, 1]^ι` satisfies `f s ≤ s`, so `q ≤ s`.
  have := h.isProbabilityMeasure
  set B : ι → ℝ := fun i => ρ i * ∑ j, ∑ k, K i j k * (v j * v k) with hB
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ j, ε * v j ≤ 1) ∧
      ∀ i, 0 < v i → ε * B i ≤ (r - 1) * v i := by
    refine (eventually_all.2 fun j => ?_).and (eventually_all.2 fun i => ?_)
    · have ht : Tendsto (fun ε : ℝ => ε * v j) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id.mul_const (v j) : Tendsto (fun ε : ℝ => ε * v j) (𝓝 0) _)
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun ε hε => hε.le
    · by_cases hvi : 0 < v i
      · have ht : Tendsto (fun ε : ℝ => ε * B i) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id.mul_const (B i) : Tendsto (fun ε : ℝ => ε * B i) (𝓝 0) _)
        have hpos : 0 < (r - 1) * v i := mul_pos (by linarith) hvi
        exact (ht.eventually (gt_mem_nhds hpos)).mono fun ε hε _ => hε.le
      · exact Eventually.of_forall fun ε hi => absurd hi hvi
  obtain ⟨ε, ⟨hε1, hε2⟩, hε0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0)).exists
  have hε0 : 0 < ε := hε0
  set s : ι → ℝ := fun j => 1 - ε * v j with hs
  have hsI : s ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun j => by simp only [hs, Pi.zero_apply]; linarith [hε1 j],
      fun j => by simp only [hs, Pi.one_apply]; nlinarith [hv j]⟩
  have hfs : genFun (binaryOffspring ρ K) s ≤ s := by
    intro i
    rw [hs, genFun_one_sub_smul h fun j => hsI.1 j]
    -- `ε B ≤ M v - v`, which gives `f s ≤ s` after multiplying by `ε > 0`
    have key : ε * B i ≤ binaryMean ρ K v i - v i := by
      by_cases hvi : 0 < v i
      · nlinarith [hε2 i hvi, hMv i]
      · have hvi0 : v i = 0 := le_antisymm (not_lt.1 hvi) (hv i)
        rw [hvi0, sub_zero, hB, binaryMean, ← mul_assoc, mul_comm ε, mul_assoc,
          Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (h.rho_nonneg i)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hK := h.pair_nonneg i j k
        have : ε * (v j * v k) ≤ v j + v k := by
          nlinarith [hε1 j, hv j, hv k]
        nlinarith
    have : ε * (ε * B i) ≤ ε * (binaryMean ρ K v i - v i) :=
      mul_le_mul_of_nonneg_left key hε0.le
    change 1 - ε * binaryMean ρ K v i + ε ^ 2 * B i ≤ 1 - ε * v i
    nlinarith
  intro i hvi
  have := extinctionProb_le_of_genFun_le (binaryOffspring ρ K) hsI hfs i
  have : 0 < ε * v i := mul_pos hε0 hvi
  simp only [hs] at *
  linarith

/-- **Extinction from a subinvariant vector.** For a binary splitting (`IsBinarySplitting ρ K`)
with mean matrix `M` and extinction probabilities `q`, let `v ≥ 0`. Suppose that at every type `i`
with `v i > 0`: `(M v) i ≤ v i`; either `(M v) i < v i` or `ρ i K i i i > 0` (a type-`i`
individual can split into two of its own type); and every type `j` with `v j = 0` that a type-`i`
individual can produce has `q j = 1`. Then every type `i` with `v i > 0` has `q i = 1`. -/
theorem extinctionProb_eq_one_of_binaryMean_le (h : IsBinarySplitting ρ K) {v : ι → ℝ}
    (hv : ∀ j, 0 ≤ v j) (hMv : ∀ i, 0 < v i → binaryMean ρ K v i ≤ v i)
    (hstrict : ∀ i, 0 < v i → binaryMean ρ K v i < v i ∨ 0 < ρ i * K i i i)
    (hout : ∀ i j k, 0 < v i → 0 < ρ i * K i j k →
      (v j = 0 → extinctionProb (binaryOffspring ρ K) j = 1) ∧
        (v k = 0 → extinctionProb (binaryOffspring ρ K) k = 1)) :
    ∀ i, 0 < v i → extinctionProb (binaryOffspring ρ K) i = 1 := by
  have := h.isProbabilityMeasure
  have hqI := extinctionProb_mem_Icc (binaryOffspring ρ K)
  have hfix := genFun_extinctionProb (binaryOffspring ρ K)
  generalize hq : extinctionProb (binaryOffspring ρ K) = q at hqI hfix hout ⊢
  set w : ι → ℝ := fun i => 1 - q i with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have := hqI.2 i
    simp only [Pi.one_apply] at this
    simp only [hw]
    linarith
  -- the fixed-point equation in terms of `w = 1 - q`
  have hwi : ∀ i, w i = ρ i * ∑ j, ∑ k, K i j k * (w j + w k) -
      ρ i * ∑ j, ∑ k, K i j k * (w j * w k) := by
    intro i
    have e := congrFun hfix i
    rw [genFun_binaryOffspring h hqI.1] at e
    have hK := h.sum_pair i
    have e2 : ∀ j k, K i j k * (q j * q k) =
        K i j k - K i j k * (w j + w k) + K i j k * (w j * w k) := by
      intro j k; simp only [hw]; ring
    simp_rw [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hK] at e
    simp only [hw]
    linarith
  set S := Finset.univ.filter fun i => 0 < v i with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · intro i hvi
    have hi : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hvi⟩
    rw [hSe] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun i => w i / v i) hSne
  have hvm : 0 < v m := (Finset.mem_filter.1 hmS).2
  set t := w m / v m with ht
  have ht0 : 0 ≤ t := div_nonneg (hw0 m) hvm.le
  have hle : ∀ i, 0 < v i → w i ≤ t * v i := by
    intro i hvi
    have := hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hvi⟩)
    rwa [div_le_iff₀ hvi] at this
  have hwm : w m = t * v m := by rw [ht, div_mul_cancel₀ _ hvm.ne']
  -- the linear part at `m` is at most `t (M v) m`
  have hlin : ρ m * ∑ j, ∑ k, K m j k * (w j + w k) ≤ t * binaryMean ρ K v m := by
    rw [binaryMean, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := mul_nonneg (h.rho_nonneg m) (h.pair_nonneg m j k)
    have e1 : ρ m * (K m j k * (w j + w k)) = (ρ m * K m j k) * (w j + w k) := by ring
    have e2 : t * (ρ m * (K m j k * (v j + v k))) = (ρ m * K m j k) * (t * v j + t * v k) := by
      ring
    rw [e1, e2]
    rcases hc.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hjk := hout m j k hvm hpos
      have hj : w j ≤ t * v j := by
        rcases (hv j).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]
          simp only [hw, hjk.1 h0.symm, sub_self, le_refl]
        · exact hle j h0
      have hk : w k ≤ t * v k := by
        rcases (hv k).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]
          simp only [hw, hjk.2 h0.symm, sub_self, le_refl]
        · exact hle k h0
      exact mul_le_mul_of_nonneg_left (add_le_add hj hk) hc
  -- the quadratic part at `m` is at least `ρ m K m m m (w m)²`
  have hquad : ρ m * K m m m * (w m * w m) ≤ ρ m * ∑ j, ∑ k, K m j k * (w j * w k) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h.rho_nonneg m)
    calc K m m m * (w m * w m) ≤ ∑ k, K m m k * (w m * w k) :=
          Finset.single_le_sum (f := fun k => K m m k * (w m * w k))
            (fun k _ => mul_nonneg (h.pair_nonneg m m k) (mul_nonneg (hw0 m) (hw0 k)))
            (Finset.mem_univ m)
      _ ≤ ∑ j, ∑ k, K m j k * (w j * w k) :=
          Finset.single_le_sum (f := fun j => ∑ k, K m j k * (w j * w k))
            (fun j _ => Finset.sum_nonneg fun k _ =>
              mul_nonneg (h.pair_nonneg m j k) (mul_nonneg (hw0 j) (hw0 k)))
            (Finset.mem_univ m)
  have htz : t = 0 := by
    have e := hwi m
    rcases hstrict m hvm with hlt | hpos
    · by_contra htne
      have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
      have hq0 : 0 ≤ ρ m * ∑ j, ∑ k, K m j k * (w j * w k) :=
        mul_nonneg (h.rho_nonneg m) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (h.pair_nonneg m j k) (mul_nonneg (hw0 j) (hw0 k)))
      have : t * binaryMean ρ K v m < t * v m := mul_lt_mul_of_pos_left hlt htpos
      linarith
    · have hmv := hMv m hvm
      have : t * binaryMean ρ K v m ≤ t * v m := mul_le_mul_of_nonneg_left hmv ht0
      have hsq : ρ m * K m m m * (w m * w m) ≤ 0 := by linarith
      have hwm0 : w m = 0 := by
        by_contra hne
        have : 0 < w m * w m := mul_self_pos.2 hne
        nlinarith
      rw [ht, hwm0, zero_div]
  intro i hvi
  have := hle i hvi
  rw [htz, zero_mul] at this
  have := hw0 i
  simp only [hw] at *
  linarith

end MathlibExt.Probability.MultitypeGaltonWatson
