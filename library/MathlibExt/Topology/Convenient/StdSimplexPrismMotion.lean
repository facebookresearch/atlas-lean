/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Convenient.StdSimplexRadialBoundary
public import Mathlib.Topology.UnitInterval

/-!
# Moving the points of a prism over a simplex to its bottom and sides

The points of the prism over a standard simplex move continuously from its bottom and its sides, in
a time which depends continuously on the point and vanishes on the bottom and the sides.
-/

@[expose] public noncomputable section

open scoped unitInterval
open StdSimplexRadialBoundary

namespace SSet.Prism

variable (n : ℕ)

/-- The standard simplex of dimension `n`. -/
abbrev K := Convexity.StdSimplex ℝ (Fin (n + 1))

variable {n}

/-- The reciprocal of the expansion factor that takes a point to the bottom or the sides. -/
private def M (y : I × K n) : ℝ := max ((2 - (y.1 : ℝ)) / 2) (radDenom n y.2)

private lemma continuous_M : Continuous (M (n := n)) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const _).max
    ((continuous_radDenom n).comp continuous_snd)

private lemma half_le_M (y : I × K n) : 1 / 2 ≤ M y :=
  le_max_of_le_left (by have := y.1.2.2; linarith)

private lemma M_pos (y : I × K n) : 0 < M y := by have := half_le_M y; linarith

private lemma M_le_one (y : I × K n) : M y ≤ 1 := by
  refine max_le (by have := y.1.2.1; linarith) ?_
  have := radMin_nonneg n y.2
  unfold radDenom
  have : 0 ≤ ((n + 1 : ℕ) : ℝ) * radMin n y.2 := by positivity
  linarith

/-- The travelling time. -/
private def φ (y : I × K n) : I := ⟨1 / M y - 1, by
  constructor
  · have := (one_le_div (M_pos y)).mpr (M_le_one y); linarith
  · have : 1 / M y ≤ 2 := by
      rw [div_le_iff₀ (M_pos y)]; have := half_le_M y; linarith
    linarith⟩

private lemma continuous_φ : Continuous (φ (n := n)) :=
  ((continuous_const.div continuous_M fun y => (M_pos y).ne').sub continuous_const).subtype_mk _

/-- The factor after time `s`. -/
private def fac (y : I × K n) (s : I) : ℝ := 1 / M y - min (s : ℝ) (φ y)

private lemma one_le_fac (y : I × K n) (s : I) : 1 ≤ fac y s := by
  have : min (s : ℝ) (φ y) ≤ 1 / M y - 1 := min_le_right _ _
  unfold fac; linarith

private lemma fac_mul_le (y : I × K n) (s : I) : fac y s * M y ≤ 1 := by
  have h : fac y s ≤ 1 / M y := by
    have : 0 ≤ min (s : ℝ) (φ y) := le_min s.2.1 (φ y).2.1
    unfold fac; linarith
  calc fac y s * M y ≤ 1 / M y * M y := mul_le_mul_of_nonneg_right h (M_pos y).le
    _ = 1 := by field_simp [(M_pos y).ne']

/-- The weight of vertex `i` after time `s`. -/
private def w (y : I × K n) (s : I) (i : Fin (n + 1)) : ℝ :=
  1 / ((n + 1 : ℕ) : ℝ) + fac y s * (y.2.weights i - 1 / ((n + 1 : ℕ) : ℝ))

private lemma w_nonneg (y : I × K n) (s : I) (i : Fin (n + 1)) : 0 ≤ w y s i := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := radMin_le n y.2 i
  have h2 : fac y s * radDenom n y.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [one_le_fac y s])).trans
      (fac_mul_le y s)
  have h3 : 1 / ((n + 1 : ℕ) : ℝ) - radMin n y.2 = 1 / ((n + 1 : ℕ) : ℝ) * radDenom n y.2 := by
    unfold radDenom; field_simp
  have h4 : fac y s * (1 / ((n + 1 : ℕ) : ℝ) - radMin n y.2) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [h3, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h2
  have h5 : fac y s * (radMin n y.2 - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      fac y s * (y.2.weights i - 1 / ((n + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [one_le_fac y s])
  unfold w; nlinarith

private lemma sum_w (y : I × K n) (s : I) : ∑ i, w y s i = 1 := by
  have hs : ∑ i, y.2.weights i = 1 := Convexity.StdSimplex.total_of_fintype _
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The moving point. -/
private def c (y : I × K n) (s : I) : I × K n :=
  (⟨2 - fac y s * (2 - y.1), by
    have h1 := one_le_fac y s
    have h2 : fac y s * ((2 - (y.1 : ℝ)) / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans (fac_mul_le y s)
    have h3 := y.1.2.2
    constructor
    · linarith
    · nlinarith⟩,
   { weights := Finsupp.equivFunOnFinite.symm (w y s)
     nonneg := fun i => by simpa using w_nonneg y s i
     total := by simpa [Finsupp.sum_fintype] using sum_w y s })

private lemma continuous_c : Continuous fun p : (I × K n) × I => c p.1 p.2 := by
  have hf : Continuous fun p : (I × K n) × I => fac p.1 p.2 :=
    (continuous_const.div (continuous_M.comp continuous_fst) fun p => (M_pos p.1).ne').sub
      ((continuous_subtype_val.comp continuous_snd).min
        (continuous_subtype_val.comp (continuous_φ.comp continuous_fst)))
  refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun i => ?_
  change Continuous fun p : (I × K n) × I => w p.1 p.2 i
  exact continuous_const.add (hf.mul (((Convexity.StdSimplex.continuous_weights_apply
    (R := ℝ) i).comp (continuous_snd.comp continuous_fst)).sub continuous_const))

private lemma c_φ (y : I × K n) : c y (φ y) = y := by
  have h : fac y (φ y) = 1 := by
    rw [fac, min_self]; change 1 / M y - (1 / M y - 1) = 1; ring
  refine Prod.ext (Subtype.ext ?_) (Convexity.StdSimplex.ext (Finsupp.ext fun i => ?_))
  · change 2 - fac y (φ y) * (2 - (y.1 : ℝ)) = _
    rw [h]; ring
  · change w y (φ y) i = _
    rw [w, h]; ring

private lemma c_zero (y : I × K n) : (c y 0).1 = 0 ∨ ∃ j, (c y 0).2.weights j = 0 := by
  have h : fac y 0 = 1 / M y := by
    have : min ((0 : I) : ℝ) (φ y) = 0 := min_eq_left (φ y).2.1
    rw [fac, this, sub_zero]
  rcases max_choice ((2 - (y.1 : ℝ)) / 2) (radDenom n y.2) with hM | hM
  · left
    apply Subtype.ext
    change 2 - fac y 0 * (2 - (y.1 : ℝ)) = 0
    have : M y = (2 - (y.1 : ℝ)) / 2 := hM
    rw [h, this]
    have h2 : (2 - (y.1 : ℝ)) ≠ 0 := by have := y.1.2.2; intro h; linarith
    field_simp
    ring
  · right
    obtain ⟨j, hj⟩ := exists_radMin_eq n y.2
    refine ⟨j, ?_⟩
    change w y 0 j = 0
    have h1 : M y = radDenom n y.2 := hM
    have h2 := M_pos y
    rw [w, h, ← hj]
    have h3 : radMin n y.2 - 1 / ((n + 1 : ℕ) : ℝ) = - (1 / ((n + 1 : ℕ) : ℝ) * M y) := by
      rw [h1]; unfold radDenom; field_simp; ring
    rw [h3]; field_simp; ring

private lemma φ_eq_zero (y : I × K n) (hy : y.1 = 0 ∨ ∃ j, y.2.weights j = 0) : φ y = 0 := by
  have h : M y = 1 := by
    refine le_antisymm (M_le_one y) ?_
    rcases hy with h | ⟨j, hj⟩
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · refine le_max_of_le_right ?_
      have : radMin n y.2 = 0 := le_antisymm (hj ▸ radMin_le n y.2 j) (radMin_nonneg n y.2)
      unfold radDenom; rw [this]; simp
  apply Subtype.ext
  change 1 / M y - 1 = 0
  rw [h]; norm_num

/-- Let `X` be a space homeomorphic to a standard simplex. There are continuous maps
`mv : I × (I × X) → I × X` and `ψ : I × X → I` such that every point `y` of the prism equals
`mv (ψ y, y)`, such that `ψ` vanishes on the bottom of the prism and over the boundary of the
simplex, and such that every point `mv (0, y)` lies on the bottom of the prism or over the boundary
of the simplex. -/
theorem exists_motion {X : Type*} [TopologicalSpace X] (τ : X ≃ₜ K n) :
    ∃ (mv : C(I × (I × X), I × X)) (ψ : C(I × X, I)),
      (∀ y, mv (ψ y, y) = y) ∧ (∀ y, y.1 = 0 ∨ (∃ j, (τ y.2).weights j = 0) → ψ y = 0) ∧
      ∀ y, (mv (0, y)).1 = 0 ∨ ∃ j, (τ (mv (0, y)).2).weights j = 0 := by
  let e : C(I × X, I × K n) :=
    ⟨fun y => (y.1, τ y.2), continuous_fst.prodMk (τ.continuous.comp continuous_snd)⟩
  let e' : C(I × K n, I × X) :=
    ⟨fun y => (y.1, τ.symm y.2), continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd)⟩
  let F : C((I × K n) × I, I × K n) := ⟨fun p => c p.1 p.2, continuous_c⟩
  let sw : C(I × (I × X), (I × K n) × I) :=
    ⟨fun p => (e p.2, p.1), (e.continuous.comp continuous_snd).prodMk continuous_fst⟩
  refine ⟨e'.comp (F.comp sw), (⟨φ, continuous_φ⟩ : C(I × K n, I)).comp e, ?_, ?_, ?_⟩
  · intro y
    change e' (c (e y) (φ (e y))) = y
    rw [c_φ]
    exact Prod.ext rfl (τ.symm_apply_apply _)
  · intro y hy
    exact φ_eq_zero (e y) hy
  · intro y
    refine (c_zero (e y)).imp id ?_
    rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change (τ (τ.symm (c (e y) 0).2)).weights j = 0
    rw [τ.apply_symm_apply]; exact hj

end SSet.Prism
