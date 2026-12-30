/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ExceptionalConvolution
public import MathlibExt.Combinatorics.PseudorandomGrassmann.GlobalRestrictions

/-!
# Realizing frequency marks on two consecutive ranks

The one-direction average has multiplier zero on marked frequencies and reciprocal rank power
on the others. Two linear factors therefore retain the mark exactly on two adjacent ranks.
Applying these factors successively builds a mark-set mask while controlling all restriction
square means of the resulting function.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "Atom" => fun (p q : ℕ) ↦ Module.Dual 𝔽₂ (Vec p) × Vec q
local notation "MarkV" => fun (p q : ℕ) ↦ Vec p ⊕ Module.Dual 𝔽₂ (Vec q)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instFilterDual (p : ℕ) : Fintype (Module.Dual 𝔽₂ (Vec p)) :=
  Fintype.ofEquiv (Vec p) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := 𝔽₂) 𝔽₂).toEquiv

private noncomputable local instance instFilterMap (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

private noncomputable def smooth {p q : ℕ} (j : MarkV p q) (f : HomV p q → ℝ) :=
  weightedTranslate (directionWeight j) (fun z : Atom p q ↦ z.1.smulRight z.2) f

private lemma global_smooth {p q d : ℕ} (j : MarkV p q) {f : HomV p q → ℝ} {δ : ℝ}
    (h : CoordGlobal f d δ) : CoordGlobal (smooth j f) d (4 * δ) := by
  apply h.weighted_translate _ _ (by norm_num)
  apply expect_le univ_nonempty
  intro z _
  cases j with
  | inl v => by_cases hz : z.1 v = 0 <;> norm_num [directionWeight, hz]
  | inr u => by_cases hz : u z.2 = 0 <;> norm_num [directionWeight, hz]

open Classical in
private lemma smooth_coeff {p q : ℕ} (j : MarkV p q) {Z : HomV q p} (hj : j ∈ frequencyMarks Z)
    (f : HomV p q → ℝ) (X : HomV q p) : shortcodeCoeff (smooth j f) X =
      (if j ∈ frequencyMarks X then 0 else 1 / (2 : ℝ) ^ (rk X)) * shortcodeCoeff f X := by
  classical
  rw [smooth, shortcodeCoeff_weightedTranslate, Fintype.expect_eq_sum_div_card]
  congr 1
  have hc : Fintype.card (Atom p q) = 2 ^ (p + q) := by
    rw [Fintype.card_prod, Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin p)).constr
      (M' := 𝔽₂) 𝔽₂).symm.toEquiv]
    simp [pow_add]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← finsum_eq_sum_of_fintype, directionWeight_multiplier]
  cases j with
  | inl v =>
    have h0 : v ≠ 0 := by intro hz; simp [hz, frequencyMarks] at hj
    simp [frequencyMarks, h0]
  | inr u =>
    have h0 : u ≠ 0 := by intro hz; simp [hz, frequencyMarks] at hj
    simp [frequencyMarks, h0, Submodule.mem_dualAnnihilator, IsConcreteLE.le_iff, mem_ker]

private noncomputable def factorFilter {p q : ℕ} (j : MarkV p q) (a : ℝ) (f : HomV p q → ℝ)
    (T : HomV p q) : ℝ := f T - a * smooth j f T

private lemma global_factor {p q d : ℕ} {f : HomV p q → ℝ} {δ : ℝ} (h : CoordGlobal f d δ)
    (j : MarkV p q) (a : ℝ) : CoordGlobal (factorFilter j a f) d ((2 * (1 + 4 * a ^ 2)) * δ) := by
  rw [show 2 * (1 + 4 * a ^ 2) * δ = 2 * (δ + a ^ 2 * (4 * δ)) by ring]
  exact h.sub_scaled (global_smooth j h) a

open Classical in
private lemma factor_coeff {p q : ℕ} (j : MarkV p q) {Z : HomV q p} (hj : j ∈ frequencyMarks Z)
    (a : ℝ) (f : HomV p q → ℝ) (X : HomV q p) : shortcodeCoeff (factorFilter j a f) X =
      (1 - a * (if j ∈ frequencyMarks X then 0 else 1 / (2 : ℝ) ^ (rk X))) *
        shortcodeCoeff f X := by
  have hs (g h : HomV p q → ℝ) :
      shortcodeCoeff (fun T ↦ g T - a * h T) X = shortcodeCoeff g X - a * shortcodeCoeff h X := by
    simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, sub_mul, sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, sub_div, mul_div_assoc]
  rw [show factorFilter j a f = (fun T ↦ f T - a * smooth j f T) from rfl, hs,
    smooth_coeff j hj, sub_mul, one_mul, mul_assoc]

private noncomputable def cost (d : ℕ) : ℝ :=
  (2 * (1 + 4 * ((2 : ℝ) ^ (d + 1)) ^ 2)) * (2 * (1 + 4 * ((2 : ℝ) ^ d) ^ 2))

private lemma two_ranks {p q D d : ℕ} {f : HomV p q → ℝ} {δ : ℝ} (hf : CoordGlobal f D δ)
    {Z : HomV q p} {j : MarkV p q} (hj : j ∈ frequencyMarks Z) :
    ∃ g : HomV p q → ℝ, CoordGlobal g D (cost d * δ) ∧ ∀ X : HomV q p,
      rk X = d ∨ rk X = d + 1 → shortcodeCoeff g X =
        if j ∈ frequencyMarks X then shortcodeCoeff f X else 0 := by
  classical
  refine ⟨factorFilter j (2 ^ (d + 1)) (factorFilter j (2 ^ d) f), ?_, ?_⟩
  · simpa only [cost, mul_assoc] using global_factor (global_factor hf j (2 ^ d)) j (2 ^ (d + 1))
  · intro X hX
    rw [factor_coeff j hj, factor_coeff j hj]
    by_cases hx : j ∈ frequencyMarks X
    · simp [hx]
    · rcases hX with h | h <;> simp [hx, h]

/-- **Simultaneous mark selection on consecutive ranks.** Given $d$, there is $K\ge1$ depending
only on $d$ such that the following holds. Let $f$ be a real binary shortcode function with
restriction square means at most $\delta$ through order $D$, and let $J$ be any subset of the
marks of one binary frequency. There exists a real function $g$ on the same space with square
means at most $K^{|J|}\delta$ through order $D$. At ranks $d$ and $d+1$ its Fourier coefficients
are exactly those of $f$ masked by $J$. No assertion is made at other ranks.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemmas 60 and 64; iterated form)][ellis2022linear]. -/
theorem exists_global_mark_filter (d : ℕ) : ∃ K ≥ (1 : ℝ), ∀ (p q D : ℕ) (δ : ℝ) (f : HomV p q → ℝ)
    (Z : HomV q p) (J : Finset (MarkV p q)), CoordGlobal f D δ → J ⊆ frequencyMarks Z →
    ∃ g : HomV p q → ℝ, CoordGlobal g D (K ^ J.card * δ) ∧ ∀ X : HomV q p,
      rk X = d ∨ rk X = d + 1 → shortcodeCoeff g X = markMask J (shortcodeCoeff f) X := by
  classical
  refine ⟨cost d, ?_, ?_⟩
  · unfold cost
    nlinarith [sq_nonneg ((2 : ℝ) ^ d), sq_nonneg ((2 : ℝ) ^ (d + 1)),
      mul_nonneg (sq_nonneg ((2 : ℝ) ^ d)) (sq_nonneg ((2 : ℝ) ^ (d + 1)))]
  · intro p q D δ f Z J hf
    induction J using Finset.induction_on with
    | empty => intro _; exact ⟨f, by simpa using hf, fun X _ ↦ by simp [markMask]⟩
    | @insert j J hj ih =>
      intro hsub
      obtain ⟨g, hg, he⟩ := ih (Subset.trans (subset_insert j J) hsub)
      obtain ⟨g', hg', he'⟩ := two_ranks (d := d) hg (hsub (mem_insert_self ..))
      refine ⟨g', ?_, fun X hX ↦ ?_⟩
      · simpa only [card_insert_of_notMem hj, pow_succ', mul_assoc] using hg'
      · rw [he' X hX, he X hX]
        by_cases h : j ∈ frequencyMarks X <;> simp [markMask, insert_subset_iff, h]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
