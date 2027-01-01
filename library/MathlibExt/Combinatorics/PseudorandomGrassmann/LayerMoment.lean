/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.LayerDescent

/-!
# Uniform fourth-moment bounds by induction on Fourier rank

For a nonempty mask, average the lower-rank estimate on each affine slice. A mask that occurs
on a rank-$d$ coefficient has at most twice $2^d$ elements. The squared energies of all masks
can therefore be summed with a multiplicity bound independent of the ambient dimensions.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset DiscreteConvolution
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "MarkV" => fun (p q : ℕ) ↦ Vec p ⊕ Module.Dual 𝔽₂ (Vec q)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instEnergyMap (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

private noncomputable local instance instEnergyDual (p : ℕ) : Fintype (Module.Dual 𝔽₂ (Vec p)) :=
  Fintype.ofEquiv (Vec p) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := 𝔽₂) 𝔽₂).toEquiv

private lemma m2_series {p q : ℕ} (c : HomV q p → ℝ) :
    homMoment 2 (frequencySeries c) = ∑ X, c X ^ 2 := by
  simpa only [homMoment, shortcodeCoeff_frequencySeries, finsum_eq_sum_of_fintype] using
    shortcode_parseval (frequencySeries c)

private lemma m4_series {p q : ℕ} (c : HomV q p → ℝ) :
    homMoment 4 (frequencySeries c) = ∑ X, addRingConvolution c c X ^ 2 := by
  have h := shortcode_parseval (fun T ↦ frequencySeries c T ^ 2)
  simpa only [homMoment, ← pow_mul, shortcodeCoeff_sq, shortcodeCoeff_frequencySeries,
    finsum_eq_sum_of_fintype] using h

private lemma whole_m2 {p q d : ℕ} {f : HomV p q → ℝ} {δ : ℝ} (hf : CoordGlobal f d δ) :
    homMoment 2 f ≤ δ := by
  have h := hf p q LinearMap.id LinearMap.id 0 (fun x ↦ ⟨x, rfl⟩) (fun _ _ h ↦ h) (by omega)
  have he : affinePull LinearMap.id LinearMap.id (0 : HomV p q) f = f := by
    funext T; simp [affinePull]
  rwa [he] at h

private lemma m2_layer_le {p q : ℕ} (f : HomV p q → ℝ) (d : ℕ) :
    homMoment 2 (rankLayer f d) ≤ homMoment 2 f := by
  rw [rankLayer, m2_series, homMoment, shortcode_parseval, finsum_eq_sum_of_fintype]
  apply sum_le_sum
  intro X _
  split <;> simp [sq_nonneg]

private lemma m_nonneg {p q : ℕ} (j : ℕ) (f : HomV p q → ℝ) : 0 ≤ homMoment (2*j) f := by
  rw [homMoment_eq_expect]
  exact expect_nonneg fun T _ ↦ by rw [pow_mul]; positivity

private abbrev LayerBound (d : ℕ) (C : ℝ) := ∀ (p q : ℕ) (f : HomV p q → ℝ) (δ : ℝ),
  0 < δ → CoordGlobal f d δ → homMoment 4 (rankLayer f d) ≤ C * δ * homMoment 2 (rankLayer f d)

private lemma transfer_slices {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (g : HomV p q → ℝ)
    (A : ℝ) (h : ∀ T, homMoment 4 (affinePull π i T g) ≤ A * homMoment 2 (affinePull π i T g)) :
    homMoment 4 g ≤ A * homMoment 2 g := by
  have hav (j : ℕ) : (𝔼 T : HomV p q, homMoment j (affinePull π i T g)) = homMoment j g := by
    have he := homMoment_eq_expect 1 (fun T ↦ homMoment j (affinePull π i T g))
    have hm := average_slice_moment π i g j
    simp only [pow_one] at he
    rw [← he]
    simpa only [homMoment, pow_one] using hm
  rw [← hav 4, ← hav 2, mul_expect]
  exact expect_le_expect fun T _ ↦ h T

private lemma mask_bound {d : ℕ} {C K : ℝ} (hc : 0 ≤ C) (hk : 1 ≤ K) (ih : LayerBound d C)
    {p q : ℕ} {f : HomV p q → ℝ} {δ : ℝ} (hδ : 0 < δ) (J : Finset (MarkV p q))
    (hdesc : ∀ Z : HomV q p, J ⊆ frequencyMarks Z →
      ∃ (u b : ℕ) (π : HomV p u) (i : HomV b q), Function.Surjective π ∧ Function.Injective i ∧
        p - u + (q - b) = 1 ∧ ∀ T : HomV p q, ∃ g : HomV u b → ℝ,
        CoordGlobal g d (K ^ J.card * δ) ∧ affinePull π i T
          (frequencySeries (markMask J (shortcodeCoeff (rankLayer f (d + 1))))) = rankLayer g d) :
    let c := markMask J (shortcodeCoeff (rankLayer f (d + 1)))
    homMoment 4 (frequencySeries c) ≤
      C * K ^ (2 * 2 ^ (d + 1)) * δ * homMoment 2 (frequencySeries c) := by
  classical
  intro c
  by_cases h : ∃ Z : HomV q p, rk Z = d + 1 ∧ J ⊆ frequencyMarks Z
  · obtain ⟨Z, hr, hs⟩ := h
    have hJ : J.card ≤ 2 * 2 ^ (d + 1) :=
      (card_le_card hs).trans (hr ▸ card_frequencyMarks_le Z)
    obtain ⟨u, b, π, i, _, _, _, hh⟩ := hdesc Z hs
    apply transfer_slices π i (frequencySeries c)
    intro T
    obtain ⟨g, hg, he⟩ := hh T
    change affinePull π i T (frequencySeries c) = rankLayer g d at he
    rw [he]
    have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hk
    apply (ih u b g _ (mul_pos (pow_pos hk0 _) hδ) hg).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (m_nonneg 1 _)
    gcongr
  · have hz : ∀ X, c X = 0 := by
      intro X
      by_cases hr : rk X = d + 1
      · have hs : ¬ J ⊆ frequencyMarks X := fun hs ↦ h ⟨X, hr, hs⟩
        simp [c, markMask, hs]
      · simp [c, markMask, rankLayer, shortcodeCoeff_frequencySeries, hr]
    have hg : ∀ T, frequencySeries c T = 0 := by simp [frequencySeries, hz]
    simp [homMoment, hg]

private lemma layer_zero : LayerBound 0 1 := by
  classical
  intro p q f δ _ hf
  have he (T : HomV p q) : rankLayer f 0 T = shortcodeCoeff f 0 := by
    simp only [rankLayer, frequencySeries, finsum_eq_sum_of_fintype, Submodule.finrank_eq_zero,
      range_eq_bot, ite_mul, zero_mul]
    simp [traceSign]
  have h2 := (m2_layer_le f 0).trans (whole_m2 hf)
  rw [homMoment_eq_expect] at h2
  simp_rw [he, Fintype.expect_const] at h2
  simp_rw [homMoment_eq_expect, he, Fintype.expect_const, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (shortcodeCoeff f 0))]

private lemma layer_succ {d : ℕ} {C : ℝ} (hC : 0 < C) (ih : LayerBound d C) :
    ∃ C' > (0 : ℝ), LayerBound (d + 1) C' := by
  obtain ⟨K, hK, hdesc⟩ := exists_marked_layer_descent d
  let n := d + 1
  let N := 2 * 2 ^ n
  let A := (2 : ℝ) ^ (6 * n ^ 2)
  let B := (2 : ℝ) ^ (2 * 2 ^ (2 * n))
  let F := C * K ^ N
  let M := (2 : ℝ) ^ N
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hF : 0 < F := mul_pos hC (pow_pos hk _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2 * A + 2 * B * F * M, by positivity, ?_⟩
  intro p q f δ hδ hf
  classical
  let g := rankLayer f n
  let c := shortcodeCoeff g
  let E := ∑ X, c X ^ 2
  have hd (X : HomV q p) (hr : n < rk X) : c X = 0 := by
    simp [c, g, rankLayer, shortcodeCoeff_frequencySeries, ne_of_gt hr]
  have he : E = homMoment 2 g := by
    simpa only [E, c, homMoment, finsum_eq_sum_of_fintype] using (shortcode_parseval g).symm
  have hE := he.le.trans ((m2_layer_le f n).trans (whole_m2 hf))
  have he0 : 0 ≤ E := sum_nonneg fun X _ ↦ sq_nonneg _
  have hmask (J : {J : Finset (MarkV p q) // J.Nonempty}) :
      (∑ X, addRingConvolution (markMask J.val c) (markMask J.val c) X ^ 2) ≤
        F * δ * ∑ X, markMask J.val c X ^ 2 := by
    rw [← m4_series, ← m2_series]
    exact mask_bound hC.le hK ih hδ J.val
      (fun Z hs ↦ hdesc p q δ f Z J.val hf J.property hs)
  have htotal := markMask_energy_sum_le c n hd
  simp only [finsum_eq_sum_of_fintype] at htotal
  have hsubset : (∑ J : {J : Finset (MarkV p q) // J.Nonempty}, ∑ X, markMask J.val c X ^ 2) ≤
      ∑ J : Finset (MarkV p q), ∑ X, markMask J c X ^ 2 := by
    rw [← sum_subtype (univ.filter (·.Nonempty)) (by simp) (fun J ↦ ∑ X, markMask J c X ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun J _ _ ↦
      sum_nonneg fun X _ ↦ sq_nonneg _
  have hmasked := sum_le_sum (s := univ) fun J _ ↦ hmask J
  rw [← Finset.mul_sum] at hmasked
  have hfinal : (∑ J : {J : Finset (MarkV p q) // J.Nonempty},
      ∑ X, addRingConvolution (markMask J.val c) (markMask J.val c) X ^ 2) ≤ F * δ * (M * E) :=
    hmasked.trans (mul_le_mul_of_nonneg_left (hsubset.trans htotal) (mul_nonneg hF.le hδ.le))
  have h4 := fourth_moment_le_mark_energies g n hd
  simp only [finsum_eq_sum_of_fintype] at h4
  change homMoment 4 g ≤ (2 * A + 2 * B * F * M) * δ * homMoment 2 g
  rw [← he]
  have h4' : homMoment 4 g ≤ 2 * (A * E ^ 2) + 2 * (B *
      ∑ J : {J : Finset (MarkV p q) // J.Nonempty},
        ∑ X, addRingConvolution (markMask J.val c) (markMask J.val c) X ^ 2) := by
    simpa only [homMoment, finsum_eq_sum_of_fintype] using h4
  calc
    _ ≤ _ := h4'
    _ ≤ 2 * (A * (δ * E)) + 2 * (B * (F * δ * (M * E))) := by
      gcongr
      rw [sq]
      exact mul_le_mul_of_nonneg_right hE he0
    _ = _ := by ring

/-- **Uniform pure-rank fourth-moment bound.** For each rank $d$ a positive constant $C_d$
works for all binary map dimensions. If $f$ is real and every affine restriction of order at
most $d$ has square mean at most $\delta>0$, its pure rank-$d$ layer $g$ satisfies
$\mathbb E[g^4]\le C_d\delta\mathbb E[g^2]$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Proposition 63 and Corollary 65)][ellis2022linear]. -/
theorem pure_rank_fourth_moment (d : ℕ) : ∃ C > (0 : ℝ), ∀ (p q : ℕ) (f : HomV p q → ℝ) (δ : ℝ),
    0 < δ → CoordGlobal f d δ →
      homMoment 4 (rankLayer f d) ≤ C * δ * homMoment 2 (rankLayer f d) := by
  change ∃ C > (0 : ℝ), LayerBound d C
  induction d with
  | zero => exact ⟨1, zero_lt_one, layer_zero⟩
  | succ d ih => obtain ⟨C, hC, h⟩ := ih; exact layer_succ hC h

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
