/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.MarkFilter
import MathlibExt.Combinatorics.PseudorandomGrassmann.HybridDerivative

/-!
# Descent by one marked direction

Choose one mark shared by the frequencies in a masked pure layer. Quotienting by its line or
restricting to its hyperplane drops the rank of every retained character by exactly one. A
filter acting on the two possible parent ranks supplies a restriction-global representative
on each affine slice.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "MarkV" => fun (p q : ℕ) ↦ Vec p ⊕ Module.Dual 𝔽₂ (Vec q)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instLayerMap (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

private lemma direction_coords {p q : ℕ} {Z : HomV q p} (j : MarkV p q)
    (hj : j ∈ frequencyMarks Z) :
    ∃ (u b : ℕ) (π : HomV p u) (i : HomV b q), Function.Surjective π ∧ Function.Injective i ∧
      p - u + (q - b) = 1 ∧ finrank 𝔽₂ (ker π) + (q - rk i) = 1 ∧
      ∀ X : HomV q p, j ∈ frequencyMarks X → rk (π.comp (X.comp i)) + 1 = rk X := by
  classical
  cases j with
  | inl v =>
    have hv : v ≠ 0 := by intro hz; simp [hz, frequencyMarks] at hj
    let P := 𝔽₂ ∙ v
    let u := finrank 𝔽₂ (Vec p ⧸ P)
    let e := (finBasis 𝔽₂ (Vec p ⧸ P)).equivFun
    let π : HomV p u := e.toLinearMap.comp P.mkQ
    have hd : ker π = P := (ker_comp_of_ker_eq_bot P.mkQ e.ker).trans P.ker_mkQ
    have hP : finrank 𝔽₂ P = 1 := finrank_span_singleton hv
    have hp : u + 1 = p := by
      simpa only [hP, finrank_fin_fun, u] using P.finrank_quotient_add_finrank
    refine ⟨u, q, π, LinearMap.id, e.surjective.comp P.mkQ_surjective, fun _ _ h ↦ h, ?_, ?_, ?_⟩
    · omega
    · rw [hd, hP, range_id, finrank_top, finrank_fin_fun]; omega
    · intro X hx
      have hmem : v ∈ LinearMap.range X := by simpa [frequencyMarks, hv] using hx
      have he := rank_compressed_add_order π (LinearMap.id (R := 𝔽₂) (M := Vec q)) X
        (by rw [hd]; exact (Submodule.span_singleton_le_iff_mem ..).mpr hmem) (by simp)
      rw [hd, hP, range_id, finrank_top, finrank_fin_fun, Nat.sub_self, add_zero] at he
      exact he
  | inr a =>
    have ha : a ≠ 0 := by intro hz; simp [hz, frequencyMarks] at hj
    let B := ker a
    let b := finrank 𝔽₂ B
    let e := (finBasis 𝔽₂ B).equivFun.symm
    let i : HomV b q := B.subtype.comp e.toLinearMap
    have hi : LinearMap.range i = B :=
      (range_comp_of_range_eq_top B.subtype e.range).trans B.range_subtype
    have hr := a.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr (surjective_iff_ne_zero.mpr ha), finrank_top, finrank_self,
      finrank_fin_fun] at hr
    refine ⟨p, b, LinearMap.id, i, fun x ↦ ⟨x, rfl⟩, B.injective_subtype.comp e.injective,
      ?_, ?_, ?_⟩
    · dsimp only [b, B]; omega
    · rw [ker_id, finrank_bot, zero_add, hi]; dsimp only [B]; omega
    · intro X hx
      have haX : a ∈ (ker X).dualAnnihilator := by simpa [frequencyMarks, ha] using hx
      have hb : ker X ≤ B := fun x h ↦ (Submodule.mem_dualAnnihilator _).mp haX x h
      have he := rank_compressed_add_order (LinearMap.id (R := 𝔽₂) (M := Vec p)) i X (by simp)
        (by simpa only [ker_id, Submodule.comap_bot, hi] using hb)
      have hq : q - rk i = 1 := by rw [hi]; dsimp only [B]; omega
      rw [ker_id, finrank_bot, add_zero, hq] at he
      exact he

open Classical in
private lemma coeff_affine_series {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (T : HomV p q)
    (c : HomV q p → ℝ) (Y : HomV b u) :
    shortcodeCoeff (affinePull π i T (frequencySeries c)) Y = ∑ X : HomV q p,
      if π.comp (X.comp i) = Y then c X * traceSign X T else 0 := by
  classical
  have he (H : HomV u b) : affinePull π i T (frequencySeries c) H =
      ∑ᶠ X : HomV q p, (c X * traceSign X T) * traceSign (π.comp (X.comp i)) H := by
    simp only [affinePull, frequencySeries, traceSign_affine_restriction, mul_assoc]
  rw [funext he, shortcodeCoeff_reindex, finsum_eq_sum_of_fintype]
  apply sum_congr rfl
  intro X _
  split_ifs <;> rfl

/-- **Mean over translated slices.** For any binary coordinate maps $\pi:V\to U$ and $i:B\to W$,
real function $f$ and natural $j$, the uniform mean over $T:V\to W$ of the $j$th moment of
$H\mapsto f(T+iH\pi)$ equals the $j$th moment of $f$. No full-rank assumption is needed.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§6, averaging restrictions)][ellis2022linear]. -/
theorem average_slice_moment {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (f : HomV p q → ℝ)
    (j : ℕ) : (∑ᶠ T, homMoment j (affinePull π i T f)) / 2 ^ (p * q) = homMoment j f := by
  have mean (K : HomV p q → ℝ) : (∑ᶠ T, K T) / 2 ^ (p * q) = 𝔼 T, K T := by
    simpa only [homMoment, pow_one] using homMoment_eq_expect 1 K
  rw [mean]
  simp_rw [homMoment_eq_expect, affinePull]
  rw [expect_comm]
  have hs (H : HomV u b) : (𝔼 T : HomV p q, f (T + i.comp (H.comp π)) ^ j) = 𝔼 T, f T ^ j :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ ↦ rfl)
  simp_rw [hs, Fintype.expect_const]

open Classical in
private lemma masked_layer_slice {p q u b d : ℕ} (π : HomV p u) (i : HomV b q)
    (T : HomV p q) (J : Finset (MarkV p q)) (f g : HomV p q → ℝ)
    (hord : finrank 𝔽₂ (ker π) + (q - rk i) = 1)
    (hdrop : ∀ X : HomV q p, J ⊆ frequencyMarks X → rk (π.comp (X.comp i)) + 1 = rk X)
    (hg : ∀ X : HomV q p, rk X = d ∨ rk X = d + 1 →
      shortcodeCoeff g X = markMask J (shortcodeCoeff f) X) :
    affinePull π i T (frequencySeries (markMask J (shortcodeCoeff (rankLayer f (d + 1))))) =
      rankLayer (affinePull π i T g) d := by
  classical
  let c := markMask J (shortcodeCoeff (rankLayer f (d + 1)))
  have hrec : g = frequencySeries (shortcodeCoeff g) :=
    funext fun A ↦ (shortcode_fourier_inversion g A).symm
  have coeff (Y : HomV b u) : shortcodeCoeff (affinePull π i T (frequencySeries c)) Y =
      shortcodeCoeff (rankLayer (affinePull π i T g) d) Y := by
    rw [rankLayer, shortcodeCoeff_frequencySeries, coeff_affine_series]
    conv_rhs => rw [hrec, coeff_affine_series]
    by_cases hy : rk Y = d
    · simp only [hy, ↓reduceIte]
      apply sum_congr rfl
      intro X _
      split
      · rename_i he
        have hh := compressed_rank_bounds π i X
        rw [he] at hh
        have hr : rk X = d ∨ rk X = d + 1 := by omega
        rw [hg X hr]
        by_cases hs : J ⊆ frequencyMarks X
        · have hk := hdrop X hs
          rw [he, hy] at hk
          simp [c, markMask, hs, rankLayer, shortcodeCoeff_frequencySeries, hk.symm]
        · simp [c, markMask, hs]
      · rfl
    · simp only [hy, ↓reduceIte]
      apply sum_eq_zero
      intro X _
      split
      · rename_i he
        by_cases hs : J ⊆ frequencyMarks X
        · have hk := hdrop X hs
          rw [he] at hk
          have hr : rk X ≠ d + 1 := by omega
          simp [c, markMask, hs, rankLayer, shortcodeCoeff_frequencySeries, hr]
        · simp [c, markMask, hs]
      · rfl
  funext H
  exact (shortcode_fourier_inversion _ H).symm.trans
    ((congrArg (fun F : HomV b u → ℝ ↦ frequencySeries F H) (funext coeff)).trans
      (shortcode_fourier_inversion _ H))

/-- **One-direction descent of a marked layer.** For each $d$ there is $K\ge1$, uniform in
the dimensions, with the following property. Let $Q$ be the Fourier series of the rank-$(d+1)$
part of $f$ masked by a nonempty set $J$ of marks of one frequency. If $f$ has restriction
square means at most $\delta$ through order $d+1$, there is a surjective/injective restriction of
order one such that, on every translated slice, $Q$ is the pure rank-$d$ part of a function
with restriction square means at most $K^{|J|}\delta$ through order $d$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§7.2, Lemma 64; mark-set form)][ellis2022linear]. -/
theorem exists_marked_layer_descent (d : ℕ) : ∃ K ≥ (1 : ℝ), ∀ (p q : ℕ) (δ : ℝ)
    (f : HomV p q → ℝ) (Z : HomV q p) (J : Finset (MarkV p q)),
    CoordGlobal f (d + 1) δ → J.Nonempty → J ⊆ frequencyMarks Z →
    ∃ (u b : ℕ) (π : HomV p u) (i : HomV b q), Function.Surjective π ∧ Function.Injective i ∧
      p - u + (q - b) = 1 ∧ ∀ T : HomV p q, ∃ g : HomV u b → ℝ,
        CoordGlobal g d (K ^ J.card * δ) ∧
        affinePull π i T (frequencySeries (markMask J (shortcodeCoeff (rankLayer f (d + 1))))) =
          rankLayer g d := by
  obtain ⟨K, hK, hfilter⟩ := exists_global_mark_filter d
  refine ⟨K, hK, ?_⟩
  intro p q δ f Z J hf hJ hs
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨u, b, π, i, hπ, hi, ho, hk, hdrop⟩ := direction_coords j (hs hj)
  obtain ⟨g, hg, hcoeff⟩ := hfilter p q (d + 1) δ f Z J hf hs
  refine ⟨u, b, π, i, hπ, hi, ho, fun T ↦ ⟨affinePull π i T g, ?_, ?_⟩⟩
  · exact hg.restrict π i T hπ hi (by omega)
  · exact masked_layer_slice π i T J f g hk (fun X hX ↦ hdrop X (hX hj)) hcoeff

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
