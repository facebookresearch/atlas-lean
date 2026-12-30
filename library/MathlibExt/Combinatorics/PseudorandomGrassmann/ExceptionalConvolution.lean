/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.DirectConvolution
public import MathlibExt.Combinatorics.PseudorandomGrassmann.ShortcodeFourier
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Inclusion–exclusion for exceptional convolution pairs

A frequency carries two kinds of marks: nonzero vectors in its image and nonzero functionals
vanishing on its kernel. A common mark in all three frequencies witnesses an exceptional pair.
Using all subsets of marks gives a bound depending only on rank, without the sharper Gaussian
binomial weights needed for quantitative bounds on the growth of the constant.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset DiscreteConvolution

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "MarkV" => fun (p q : ℕ) ↦ Vec q ⊕ Module.Dual 𝔽₂ (Vec p)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instMarkDualFinite (p : ℕ) :
    Fintype (Module.Dual 𝔽₂ (Vec p)) :=
  Fintype.ofEquiv (Vec p) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := 𝔽₂) 𝔽₂).toEquiv

private noncomputable local instance instMarkHomFinite (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

/-- **Vector and covector marks of a frequency.** For a binary linear map $X:W\to V$, the
marks in the first summand are the nonzero vectors of $\operatorname{im}X$; those in the
second summand are the nonzero elements of $W^*$ that vanish on $\ker X$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.2, vector formulation of Lemma 49)][ellis2022linear]. -/
noncomputable def frequencyMarks {p q : ℕ} (X : HomV p q) : Finset (MarkV p q) := by
  classical
  let instD := Fintype.ofEquiv (Vec p) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := 𝔽₂) 𝔽₂).toEquiv
  exact (((LinearMap.range X : Set (Vec q)).toFinset).erase 0).disjSum
    (((ker X).dualAnnihilator : Set (Module.Dual 𝔽₂ (Vec p))).toFinset.erase 0)

private lemma mem_left {p q : ℕ} {X : HomV p q} {v : Vec q} :
    Sum.inl v ∈ frequencyMarks X ↔ v ≠ 0 ∧ v ∈ LinearMap.range X := by
  classical
  simp [frequencyMarks]

private lemma mem_right {p q : ℕ} {X : HomV p q} {u : Module.Dual 𝔽₂ (Vec p)} :
    Sum.inr u ∈ frequencyMarks X ↔ u ≠ 0 ∧ u ∈ (ker X).dualAnnihilator := by
  classical
  simp [frequencyMarks]

/-- **Rank bound for the number of frequency marks.** A binary map of rank $d$ has at most
$2\cdot2^d$ marks in total, independently of its two ambient dimensions.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.2, binary counting for Lemma 50)][ellis2022linear]. -/
theorem card_frequencyMarks_le {p q : ℕ} (X : HomV p q) :
    (frequencyMarks X).card ≤ 2 * 2 ^ (rk X) := by
  classical
  have hA : finrank 𝔽₂ (ker X).dualAnnihilator = rk X := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker X)
    have hn := X.finrank_range_add_finrank_ker
    omega
  have h (s : Submodule 𝔽₂ (Vec q)) : Fintype.card s = 2 ^ finrank 𝔽₂ s := by
    simp [Module.card_fintype (finBasis 𝔽₂ s)]
  have h' (s : Submodule 𝔽₂ (Module.Dual 𝔽₂ (Vec p))) : Fintype.card s = 2 ^ finrank 𝔽₂ s := by
    let instFree : Module.Free 𝔽₂ s := Module.Free.of_divisionRing 𝔽₂ s
    simp [Module.card_fintype (finBasis 𝔽₂ s)]
  rw [frequencyMarks, card_disjSum, two_mul]
  apply Nat.add_le_add
  · apply (card_le_card (erase_subset ..)).trans_eq
    rw [Set.toFinset_card]
    exact h _
  · apply (card_le_card (erase_subset ..)).trans_eq
    rw [Set.toFinset_card]
    exact (h' _).trans (congrArg (fun d : ℕ ↦ 2 ^ d) hA)

private lemma direct_of_no_common_mark {p q : ℕ} (X Y : HomV p q)
    (hn : ¬∃ j ∈ frequencyMarks X, j ∈ frequencyMarks Y ∧ j ∈ frequencyMarks (X - Y)) :
    DirectPair X Y := by
  apply directPair_of_range_ker
  · apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra h
    exact hn ⟨Sum.inl v, mem_left.mpr ⟨h, hv.1⟩, mem_left.mpr ⟨h, hv.2.1⟩,
      mem_left.mpr ⟨h, hv.2.2⟩⟩
  · apply Submodule.dualAnnihilator_eq_bot_iff.mp
    rw [Submodule.dualAnnihilator_sup_eq, Submodule.dualAnnihilator_sup_eq]
    apply (Submodule.eq_bot_iff _).mpr
    intro a ha
    by_contra h
    exact hn ⟨Sum.inr a, mem_right.mpr ⟨h, ha.2.2⟩, mem_right.mpr ⟨h, ha.2.1⟩,
      mem_right.mpr ⟨h, ha.1⟩⟩

open Classical in
/-- **Mask requiring all the specified frequency marks.** The masked array at $X$ is $c(X)$
if every element of $J$ is a mark of $X$, and zero otherwise. The empty set leaves $c$ unchanged.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.2, masks in Lemma 49)][ellis2022linear]. -/
noncomputable def markMask {p q : ℕ} (J : Finset (MarkV p q)) (c : HomV p q → ℝ) (X : HomV p q) :=
  if J ⊆ frequencyMarks X then c X else 0

open Classical in
/-- **Signed exceptional convolution.** For a real array $c$ on binary linear maps, sum
$c(Y)c(X-Y)$ over those $Y$ for which $X,Y,X-Y$ have a common vector or covector mark.
The summands retain their signs and each such $Y$ is counted once.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.2, Lemma 49)][ellis2022linear]. -/
noncomputable def exceptionalConvolution {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) : ℝ :=
  ∑ᶠ Y, if ∃ j ∈ frequencyMarks X, j ∈ frequencyMarks Y ∧ j ∈ frequencyMarks (X - Y) then
    c Y * c (X - Y) else 0

open Classical in
private lemma exceptional_eq_signed_sum {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) :
    exceptionalConvolution c X = ∑ J : (frequencyMarks X).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (J.val.card + 1) * addRingConvolution (markMask J.val c) (markMask J.val c) X := by
  classical
  let s := frequencyMarks X
  let E (j : MarkV p q) := univ.filter fun Y : HomV p q ↦
    j ∈ frequencyMarks Y ∧ j ∈ frequencyMarks (X - Y)
  let f (Y : HomV p q) := c Y * c (X - Y)
  have hu : s.biUnion E = univ.filter (fun Y ↦ ∃ j ∈ frequencyMarks X,
      j ∈ frequencyMarks Y ∧ j ∈ frequencyMarks (X - Y)) := by ext; simp [s, E]
  have hI (J : s.powerset.filter (·.Nonempty)) :
      J.val.inf' (mem_filter.mp J.property).2 E = univ.filter (fun Y ↦
        J.val ⊆ frequencyMarks Y ∧ J.val ⊆ frequencyMarks (X - Y)) := by
    ext Y
    simp only [mem_inf', E, mem_filter, mem_univ, true_and, Finset.subset_iff]
    aesop
  rw [exceptionalConvolution, finsum_eq_sum_of_fintype, ← sum_filter, ← hu,
    inclusion_exclusion_sum_biUnion]
  apply sum_congr rfl
  intro J _
  rw [hI, sum_filter, addRingConvolution_self_apply, finsum_eq_sum_of_fintype, zsmul_eq_mul]
  push_cast
  congr 1
  apply sum_congr rfl
  intro Y _
  by_cases hY : J.val ⊆ frequencyMarks Y <;> by_cases hZ : J.val ⊆ frequencyMarks (X - Y) <;>
    simp [markMask, hY, hZ]

open Classical in
private lemma exceptional_pointwise {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) :
    exceptionalConvolution c X ^ 2 ≤ (2 : ℝ) ^ (frequencyMarks X).card *
      ∑ J : (frequencyMarks X).powerset.filter (·.Nonempty),
        addRingConvolution (markMask J.val c) (markMask J.val c) X ^ 2 := by
  classical
  let K := (frequencyMarks X).powerset.filter (·.Nonempty)
  let sign (J : K) := (-1 : ℝ) ^ (J.val.card + 1)
  have hs (J : K) : sign J ^ 2 = 1 := by
    dsimp only [sign]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [exceptional_eq_signed_sum]
  apply (sum_mul_sq_le_sq_mul_sq univ sign
    (fun J : K ↦ addRingConvolution (markMask J.val c) (markMask J.val c) X)).trans
  simp only [hs, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact_mod_cast (card_filter_le ..).trans_eq (card_powerset (frequencyMarks X))

private lemma exceptional_zero_high {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ Y, D < rk Y → c Y = 0) (X : HomV p q) (hx : 2 * D < rk X) :
    exceptionalConvolution c X = 0 := by
  classical
  rw [exceptionalConvolution, finsum_eq_sum_of_fintype]
  apply sum_eq_zero
  intro Y _
  have he : Y + (X - Y) = X := add_sub_cancel _ _
  have hr := (Submodule.finrank_mono (range_add_le Y (X - Y))).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [he] at hr
  by_cases hY : D < rk Y
  · simp [hd Y hY]
  · simp [hd (X - Y) (by omega)]

/-- **Exceptional convolution energy bound.** Suppose $c$ vanishes at every binary map of
rank greater than $D$. For each nonempty set $J$ of vector and covector marks, let $c_J$ retain
the coefficients whose frequencies carry all marks in $J$. The sum of squared signed exceptional
convolutions is at most $2^{2\cdot2^{2D}}\sum_{J\ne\varnothing}\sum_X(c_J*c_J)(X)^2$.
The constant counts subsets of marks and is independent of both ambient dimensions.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.2, Lemmas 49–50; subset bound)][ellis2022linear]. -/
theorem exceptionalConvolution_energy_le {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ Y, D < rk Y → c Y = 0) :
    (∑ᶠ X, exceptionalConvolution c X ^ 2) ≤ (2 : ℝ) ^ (2 * 2 ^ (2 * D)) *
      ∑ᶠ J : {J : Finset (MarkV p q) // J.Nonempty},
        ∑ᶠ X, addRingConvolution (markMask J.val c) (markMask J.val c) X ^ 2 := by
  classical
  let B := (2 : ℝ) ^ (2 * 2 ^ (2 * D))
  let u (X : HomV p q) (J : Finset (MarkV p q)) :=
    addRingConvolution (markMask J c) (markMask J c) X ^ 2
  have hu (X J) : 0 ≤ u X J := sq_nonneg _
  have hpt (X : HomV p q) : exceptionalConvolution c X ^ 2 ≤
      B * ∑ J : {J : Finset (MarkV p q) // J.Nonempty}, u X J.val := by
    by_cases hX : rk X ≤ 2 * D
    · let s := (frequencyMarks X).powerset.filter (·.Nonempty)
      have hsub : s ⊆ univ.filter (·.Nonempty) :=
        fun J hJ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hJ).2⟩
      apply (exceptional_pointwise c X).trans
      apply mul_le_mul _ _ (sum_nonneg (fun J _ ↦ sq_nonneg _)) (by dsimp [B]; positivity)
      · apply pow_le_pow_right₀ (by norm_num)
        exact (card_frequencyMarks_le X).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hX))
      · change (∑ J : s, u X J.val) ≤ _
        rw [← sum_subtype s (fun _ ↦ Iff.rfl) (u X),
          ← sum_subtype (univ.filter (·.Nonempty)) (by simp) (u X)]
        exact sum_le_sum_of_subset_of_nonneg hsub fun J _ _ ↦ hu X J
    · rw [exceptional_zero_high c D hd X (lt_of_not_ge hX), zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by dsimp [B]; positivity) (sum_nonneg fun J _ ↦ hu X J.val)
  simp only [finsum_eq_sum_of_fintype]
  apply (sum_le_sum fun X _ ↦ hpt X).trans_eq
  rw [← Finset.mul_sum,
    sum_comm (f := fun X (J : {J : Finset (MarkV p q) // J.Nonempty}) ↦ u X J.val)]

private lemma convolution_split_sq {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) :
    addRingConvolution c c X ^ 2 ≤
      2 * directConvolution c X ^ 2 + 2 * exceptionalConvolution c X ^ 2 := by
  classical
  let P (Y : HomV p q) := ∃ j ∈ frequencyMarks X, j ∈ frequencyMarks Y ∧ j ∈ frequencyMarks (X - Y)
  let h (Y : HomV p q) := c Y * c (X - Y)
  let R := ∑ Y : HomV p q, if P Y then 0 else h Y
  have he : addRingConvolution c c X = exceptionalConvolution c X + R := by
    simp only [addRingConvolution_self_apply, exceptionalConvolution, finsum_eq_sum_of_fintype, R,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro Y _
    change h Y = (if P Y then h Y else 0) + (if P Y then 0 else h Y)
    by_cases hy : P Y <;> simp [hy]
  have hR : |R| ≤ directConvolution c X := by
    rw [directConvolution, finsum_eq_sum_of_fintype]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro Y _
    by_cases hY : P Y
    · simp only [hY, ↓reduceIte, abs_zero]
      split <;> positivity
    · simp [hY, direct_of_no_common_mark X Y hY, h]
  have hRsq : R ^ 2 ≤ directConvolution c X ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg R) hR 2
  rw [he]
  nlinarith [sq_nonneg (exceptionalConvolution c X - R)]

/-- **Fourth-moment reduction to nonempty frequency masks.** Let $g$ be a real function on
binary linear maps whose Fourier coefficients vanish at ranks above $D$. Its uniform fourth
moment is bounded by twice $2^{6D^2}$ times the squared total Fourier energy, plus twice
$2^{2\cdot2^{2D}}$ times the sum of the convolution energies of all nonempty marked subarrays
of $\widehat g$. The bound includes $D=0$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, Lemma 46; subset form derived here)][ellis2022linear]. -/
theorem fourth_moment_le_mark_energies {p q : ℕ} (g : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ X, D < rk X → shortcodeCoeff g X = 0) :
    (∑ᶠ T, g T ^ 4) / 2 ^ (p * q) ≤
      2 * ((2 : ℝ) ^ (6 * D ^ 2) * (∑ᶠ X, shortcodeCoeff g X ^ 2) ^ 2) +
      2 * ((2 : ℝ) ^ (2 * 2 ^ (2 * D)) * ∑ᶠ J : {J : Finset (MarkV q p) // J.Nonempty},
        ∑ᶠ X, addRingConvolution (markMask J.val (shortcodeCoeff g))
          (markMask J.val (shortcodeCoeff g)) X ^ 2) := by
  let c := shortcodeCoeff g
  have he := shortcode_parseval (fun T ↦ g T ^ 2)
  simp only [← pow_mul, shortcodeCoeff_sq, finsum_eq_sum_of_fintype] at he
  simp only [finsum_eq_sum_of_fintype]
  rw [he]
  apply (sum_le_sum fun X _ ↦ convolution_split_sq c X).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdir := directConvolution_energy_le c D hd
  have hex := exceptionalConvolution_energy_le c D hd
  simp only [finsum_eq_sum_of_fintype] at hdir hex
  exact add_le_add (mul_le_mul_of_nonneg_left hdir (by norm_num))
    (mul_le_mul_of_nonneg_left hex (by norm_num))

/-- **Multiplicity bound for squared masked coefficients.** If $c$ is supported on frequencies
of rank at most $D$, summing $c_J(X)^2$ over all mark sets $J$ and all $X$ gives at most
$2^{2\cdot 2^D}\sum_X c(X)^2$. The empty mask is included.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 65; subset count)][ellis2022linear]. -/
theorem markMask_energy_sum_le {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ X, D < rk X → c X = 0) :
    (∑ᶠ J : Finset (MarkV p q), ∑ᶠ X, markMask J c X ^ 2) ≤
      (2 : ℝ) ^ (2 * 2 ^ D) * ∑ᶠ X, c X ^ 2 := by
  classical
  simp only [finsum_eq_sum_of_fintype]
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro X _
  have hf : univ.filter (fun J : Finset (MarkV p q) ↦ J ⊆ frequencyMarks X) =
      (frequencyMarks X).powerset := by ext; simp
  simp only [markMask, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, hf, sum_const,
    card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hr : rk X ≤ D
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_frequencyMarks_le X).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  · simp [hd X (lt_of_not_ge hr)]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
