/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Fin.Tuple
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Tactic

/-!
# Counting crossings in a box

To count a crossing of the positive real ray, use the imaginary coordinate on the
open right half-plane. Include any other equations as further coordinates and
localize the target density near zero. For a smooth map and a continuous
cut, assume the differentiable density vanishes near the image of each
point where the cut is zero. The pullback extended by zero is then closed.

We use `extDeriv_pullback` for the mixed-partial cancellation and the box
divergence theorem for the signed sum over faces.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

/-- Real coordinate space with the product volume measure. -/
public abbrev Coord (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- Integral over a box of the Jacobian determinant of `f` weighted by
`ρ ∘ f`, with the integrand set to zero wherever `g` is nonpositive. -/
@[expose] public def mass (a b : Coord n) (ρ : Coord n → ℝ) (f : Coord n → Coord n)
    (g : Coord n → ℝ) : ℝ :=
  ∫ x in Icc a b, if 0 < g x then ρ (f x) * (fderiv ℝ f x).det else 0

private def vol (n : ℕ) : Coord n [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun v : Fin n → Coord n => (Matrix.of v).det)
    exact continuous_id.matrix_det

private def form (ρ : Coord n → ℝ) (f : Coord (n + 1) → Coord n)
    (g : Coord (n + 1) → ℝ) (x : Coord (n + 1)) :
    Coord (n + 1) [⋀^Fin n]→L[ℝ] ℝ :=
  if 0 < g x then (ρ (f x) • vol n).compContinuousLinearMap (fderiv ℝ f x) else 0

private lemma closed (ρ : Coord n → ℝ) (f : Coord (n + 1) → Coord n)
    (g : Coord (n + 1) → ℝ) (x : Coord (n + 1)) (hρ : Differentiable ℝ ρ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContinuousAt g x)
    (hcut : g x = 0 → ∀ᶠ y in 𝓝 (f x), ρ y = 0) :
    DifferentiableAt ℝ (form ρ f g) x ∧ extDeriv (form ρ f g) x = 0 := by
  by_cases h : 0 < g x
  · let η := fun y => ρ y • vol n
    have hd : DifferentiableAt ℝ η (f x) := (hρ _).smul (differentiableAt_const _)
    have he : form ρ f g =ᶠ[𝓝 x]
        fun z => (η (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
      filter_upwards [hg.eventually (lt_mem_nhds h)] with z hz using ite_eq_left hz
    refine ⟨(DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
      (hd.comp x (hf.differentiableAt (by simp)))
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)).congr_of_eventuallyEq
          he, ?_⟩
    rw [he.extDeriv_eq, extDeriv_pullback hd hf (by simp)]
    ext v
    apply (extDeriv η (f x)).toAlternatingMap.map_linearDependent
    intro hv
    simpa using hv.fintype_card_le_finrank
  have he : form ρ f g =ᶠ[𝓝 x] 0 := by
    rcases lt_or_eq_of_le (not_lt.mp h) with hn | hn
    · filter_upwards [hg.eventually (gt_mem_nhds hn)] with z hz
        using ite_eq_right (not_lt.mpr (le_of_lt hz))
    filter_upwards [hf.continuousAt.eventually (hcut hn)] with z hz
    ext v
    unfold form
    split <;> simp [hz]
  refine ⟨(differentiableAt_const _).congr_of_eventuallyEq he, ?_⟩
  rw [he.extDeriv_eq]
  ext v
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private def axis (i : Fin n) : Coord n := Pi.single i 1

private lemma balance (a b : Coord (n + 1)) (hab : a ≤ b)
    (η : Coord (n + 1) → Coord (n + 1) [⋀^Fin n]→L[ℝ] ℝ)
    (h : ∀ x ∈ Icc a b, DifferentiableAt ℝ η x ∧ extDeriv η x = 0) :
    ∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val *
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        η (i.insertNth (b i) x) (i.removeNth axis)) -
       ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        η (i.insertNth (a i) x) (i.removeNth axis)) = 0 := by
  let V := fun (i : Fin (n + 1)) (x : Coord (n + 1)) =>
    (-1 : ℝ) ^ i.val * η x (i.removeNth axis)
  have hd (x) (hx : x ∈ Icc a b) (i) : DifferentiableAt ℝ (V i) x :=
    ((h x hx).1.continuousAlternatingMap_apply_const _).const_mul _
  have hz : EqOn (fun x => ∑ i, fderiv ℝ (V i) x (axis i)) (fun _ => 0) (Icc a b) := by
    intro x hx
    have H := extDeriv_apply (h x hx).1 axis
    rw [(h x hx).2] at H
    change (0 : ℝ) = _ at H
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at H
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) H.symm
    rw [show V i = fun z => (-1 : ℝ) ^ i.val * η z (i.removeNth axis) from rfl,
      fderiv_const_mul ((h x hx).1.continuousAlternatingMap_apply_const _)]
    rfl
  have hi := (continuousOn_const (c := (0 : ℝ))).congr hz
  have H := integral_divergence_of_hasFDerivAt_off_countable' a b hab V
    (fun i => fderiv ℝ (V i)) ∅ countable_empty
    (fun i x hx => (hd x hx i).continuousAt.continuousWithinAt)
    (fun x hx i => (hd x ⟨fun j => (hx.1 j trivial).1.le,
      fun j => (hx.1 j trivial).2.le⟩ i).hasFDerivAt) (hi.integrableOn_compact isCompact_Icc)
  unfold axis at hz
  rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero] at H
  simpa only [V, integral_const_mul, mul_sub] using H.symm

private lemma insert_diff (i : Fin (n + 1)) (t : ℝ) (x : Coord n) :
    DifferentiableAt ℝ (fun y : Coord n => (i.insertNth t y : Coord (n + 1))) x := by
  refine differentiableAt_pi.mpr fun j => ?_
  cases j using i.succAboveCases
  · simp
  · simp only [Fin.insertNth_apply_succAbove]
    fun_prop

private lemma insert_axis (i : Fin (n + 1)) (t : ℝ) (x : Coord n) (j : Fin n) :
    fderiv ℝ (fun y : Coord n => (i.insertNth t y : Coord (n + 1))) x (axis j) =
      axis (i.succAbove j) := by
  let u := fun y : Coord n => (i.insertNth t y : Coord (n + 1))
  ext k
  have he : fderiv ℝ u x (axis j) k = fderiv ℝ (fun y => u y k) x (axis j) := by
    rw [show (fun y => u y k) = (fun z : Coord (n + 1) => z k) ∘ u from rfl,
      fderiv_comp x (differentiableAt_apply _ _) (insert_diff _ _ _),
      (hasFDerivAt_apply _ _).fderiv]
    rfl
  rw [he]
  cases k using i.succAboveCases
  · simp [u, axis]
  · simp [u, axis, Pi.single_apply, (hasFDerivAt_apply ..).fderiv]


/-- Restrict a function to the coordinate hyperplane with coordinate `i` equal to `t`. -/
@[expose] public def slice {E : Type} (f : Coord (n + 1) → E) (i : Fin (n + 1)) (t : ℝ) :
    Coord n → E := fun x => f (i.insertNth t x)

private lemma eval_face (ρ : Coord n → ℝ) (f : Coord (n + 1) → Coord n)
    (g : Coord (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) (x : Coord n)
    (hf : DifferentiableAt ℝ f (i.insertNth t x)) :
    form ρ f g (i.insertNth t x) (i.removeNth axis) =
      if 0 < slice g i t x then ρ (slice f i t x) * (fderiv ℝ (slice f i t) x).det else 0 := by
  unfold form slice
  split
  · let A := fderiv ℝ (fun y : Coord n => f (i.insertNth t y)) x
    have he (j : Fin n) : A (axis j) = fderiv ℝ f (i.insertNth t x) (axis (i.succAbove j)) := by
      dsimp [A]
      rw [fderiv_fun_comp x hf (insert_diff i t x), ContinuousLinearMap.comp_apply, insert_axis]
    change _ * (Matrix.of (fun j : Fin n =>
      fderiv ℝ f (i.insertNth t x) (axis (i.succAbove j)))).det = _ * LinearMap.det A.toLinearMap
    simp_rw [← he]
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose (LinearMap.toMatrix' A.toLinearMap)]
    rfl
  · rfl


/-- Signed integral on the slice with coordinate `i` fixed at `t`, in the
order of the remaining coordinates. -/
@[expose] public def face (a b : Coord (n + 1)) (ρ : Coord n → ℝ)
    (f : Coord (n + 1) → Coord n) (g : Coord (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  mass (a ∘ i.succAbove) (b ∘ i.succAbove) ρ (slice f i t) (slice g i t)

/-- On an ordered box let `f` be smooth at each point, `g` continuous there and
`ρ` differentiable everywhere. If `ρ` vanishes near the image of each point
where `g = 0`, the face integrals on `g > 0` have zero oriented sum. -/
public theorem face_sum (a b : Coord (n + 1)) (hab : a ≤ b) (ρ : Coord n → ℝ)
    (f : Coord (n + 1) → Coord n) (g : Coord (n + 1) → ℝ)
    (hρ : Differentiable ℝ ρ) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ Icc a b, ContinuousAt g x)
    (hcut : ∀ x ∈ Icc a b, g x = 0 → ∀ᶠ y in 𝓝 (f x), ρ y = 0) :
    ∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val *
      (face a b ρ f g i (b i) - face a b ρ f g i (a i)) = 0 := by
  have H (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      face a b ρ f g i t = ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        form ρ f g (i.insertNth t x) (i.removeNth axis) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact (eval_face ρ f g i t x
      ((hf _ (Fin.insertNth_mem_Icc.mpr ⟨ht, hx⟩)).differentiableAt (by simp))).symm
  simp_rw [fun i => H i _ (right_mem_Icc.mpr (hab i)), fun i => H i _ (left_mem_Icc.mpr (hab i))]
  exact balance a b hab _ fun x hx => closed ρ f g x hρ (hf x hx) (hg x hx) (hcut x hx)

/-- A face integral vanishes if the density is zero at all images on that face,
for a slice parameter between the two endpoints. -/
public theorem face_zero (a b : Coord (n + 1)) (ρ : Coord n → ℝ)
    (f : Coord (n + 1) → Coord n) (g : Coord (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc (a i) (b i))
    (h : ∀ x ∈ Icc a b, x i = t → ρ (f x) = 0) :
    face a b ρ f g i t = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [slice, h _ (Fin.insertNth_mem_Icc.mpr ⟨ht, hx⟩) (Fin.insertNth_apply_same ..)]


/-- On an ordered box let `f` be smooth at each point, `g` continuous there and
`ρ` differentiable everywhere. If `ρ` vanishes near the images of cut zeros and
at all images of faces beyond the first two directions, the changes of the
first two face integrals agree. -/
public theorem two_faces (a b : Coord (n + 2)) (hab : a ≤ b) (ρ : Coord (n + 1) → ℝ)
    (f : Coord (n + 2) → Coord (n + 1)) (g : Coord (n + 2) → ℝ)
    (hρ : Differentiable ℝ ρ) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ Icc a b, ContinuousAt g x)
    (hcut : ∀ x ∈ Icc a b, g x = 0 → ∀ᶠ y in 𝓝 (f x), ρ y = 0)
    (hside : ∀ (i : Fin n) x, x ∈ Icc a b →
      x i.succ.succ = a i.succ.succ ∨ x i.succ.succ = b i.succ.succ → ρ (f x) = 0) :
    face a b ρ f g 0 (b 0) - face a b ρ f g 0 (a 0) =
      face a b ρ f g 1 (b 1) - face a b ρ f g 1 (a 1) := by
  have h := face_sum a b hab ρ f g hρ hf hg hcut
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero] at h
  · simp [show (0 : Fin (n + 1)).succ = 1 from rfl] at h
    linarith
  intro i _
  rw [face_zero a b ρ f g _ _ (right_mem_Icc.mpr (hab i.succ.succ))
      (fun x hx e => hside i x hx (.inr e)),
    face_zero a b ρ f g _ _ (left_mem_Icc.mpr (hab i.succ.succ))
      (fun x hx e => hside i x hx (.inl e)), sub_self, mul_zero]

/-- Let the map be smooth and the scalar cut continuous at each point of an
ordered box. Suppose both agree at the two endpoints of the second coordinate
for all values of the remaining coordinates. If the differentiable density
vanishes near the images of cut zeros and at images of all faces beyond the
first two directions, the positive-cut integrals on the first pair agree. -/
public theorem periodic_mass (a b : Coord (n + 2)) (hab : a ≤ b) (ρ : Coord (n + 1) → ℝ)
    (f : Coord (n + 2) → Coord (n + 1)) (g : Coord (n + 2) → ℝ)
    (hρ : Differentiable ℝ ρ) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ Icc a b, ContinuousAt g x)
    (hcut : ∀ x ∈ Icc a b, g x = 0 → ∀ᶠ y in 𝓝 (f x), ρ y = 0)
    (hside : ∀ (i : Fin n) x, x ∈ Icc a b →
      x i.succ.succ = a i.succ.succ ∨ x i.succ.succ = b i.succ.succ → ρ (f x) = 0)
    (pf : slice f 1 (b 1) = slice f 1 (a 1)) (pg : slice g 1 (b 1) = slice g 1 (a 1)) :
    face a b ρ f g 0 (b 0) = face a b ρ f g 0 (a 0) := by
  apply sub_eq_zero.mp
  rw [two_faces a b hab ρ f g hρ hf hg hcut hside]
  unfold face
  rw [pf, pg, sub_self]

end MathlibExt.Geometry.OctahedralWinding
