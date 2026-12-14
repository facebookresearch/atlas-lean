/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.DiffusivelyCoupledOscillators
import Mathlib

/-! # Tests for synchronous invariance and variational splitting

Concrete checks of
`WantedExt.Dynamics.DiffusivelyCoupledOscillators.sync_invariance_variational_splitting`:
two oscillators on a single edge of weight one with unit coupling strength and identity
dynamics, and three oscillators on the path `0 - 1 - 2` (Laplacian eigenvalues `0`, `1`, `3`)
with the componentwise square as internal dynamics and the componentwise sine as coupling.
-/

namespace MathlibExtTest.Dynamics.DiffusivelyCoupledOscillators

open WantedExt.Dynamics.DiffusivelyCoupledOscillators
open EndpointMapMultigraph
open Matrix
open scoped ContDiff

/-- First endpoint of the single edge joining the two oscillators. -/
private noncomputable def edge1 : Fin 1 → Fin 2 := fun _ => 0

/-- Second endpoint of the single edge joining the two oscillators. -/
private noncomputable def edge2 : Fin 1 → Fin 2 := fun _ => 1

/-- Unit weight on the single edge. -/
private noncomputable def w1 : Fin 1 → ℝ := fun _ => 1

/-- Identity dynamics on one-dimensional oscillators. -/
private noncomputable def fid : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id

-- Synchronized states evolve by the single-oscillator field.
example (s : Fin 1 → ℝ) :
    coupledField edge1 edge2 w1 1 fid fid (fun _ => s) = fun _ => s := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  simpa [fid] using (thm.1 s)

-- The exponential synchronized curve solves the coupled system.
example : IsIntegralCurveOn ((fun t _ _ => Real.exp t) : ℝ → Fin 2 → Fin 1 → ℝ)
    (fun _ => coupledField edge1 edge2 w1 1 fid fid) Set.univ := by
  let s : ℝ → Fin 1 → ℝ := fun t _ => Real.exp t
  have hs : IsIntegralCurveOn s (fun _ => fid) Set.univ := by
    intro t _
    change HasDerivWithinAt s (s t) Set.univ t
    rw [hasDerivWithinAt_pi]
    intro a
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, hdyn, -⟩ := thm
  exact (hdyn Set.univ s).2 hs

-- The derivative of the coupled field at a synchronous state.
example (δ : Fin 2 → Fin 1 → ℝ) :
    fderiv ℝ (coupledField edge1 edge2 w1 1 fid fid) (fun _ _ => (0 : ℝ)) δ
      = linearizedField edge1 edge2 w1 1 fid fid (fun _ _ => (0 : ℝ)) 0 δ := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  exact thm.2.2.1 (fun _ _ => (0 : ℝ)) 0 δ

-- Constant perturbations split through the modal field at eigenvalue zero.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (y : Fin 1 → ℝ) :
    linearizedField edge1 edge2 w1 1 fid fid s t (fun _ => y)
      = fun _ => modalField fid fid s t 1 0 y := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, hmodal, -⟩ := thm
  have hev : (laplacian edge1 edge2 w1) *ᵥ (1 : Fin 2 → ℝ) = (0 : ℝ) • 1 := by
    simp [laplacian_mulVec_one]
  simpa using hmodal s t 0 1 hev y

-- A negative number cannot be a Laplacian eigenvalue on a nonzero vector.
example (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ¬ (laplacian edge1 edge2 w1) *ᵥ v = (-1 : ℝ) • v := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, hnonneg, -⟩ := thm
  intro h
  have hle := hnonneg (-1) v h hv
  norm_num at hle

-- The linearized field sends an antisymmetric perturbation to a zero-sum vector.
example (y : Fin 1 → ℝ) :
    ∑ i, linearizedField edge1 edge2 w1 1 fid fid (fun _ _ => (0 : ℝ)) 0 ![y, -y] i
      = 0 := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, hzero, -⟩ := thm
  apply hzero
  simp [Fin.sum_univ_two]

-- The Laplacian has a nonzero vector in its kernel.
example : ∃ q : Fin 2 → ℝ, q ≠ 0 ∧ (laplacian edge1 edge2 w1) *ᵥ q = 0 := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, hei, heig, hlam0, -, -, -⟩ := thm
  refine ⟨⇑(e i0), ?_, ?_⟩
  · rw [hei]
    refine smul_ne_zero ?_ ?_
    · apply inv_ne_zero
      apply ne_of_gt
      apply Real.sqrt_pos.2
      norm_num
    · intro h
      have h2 : (1 : ℝ) = (0 : ℝ) := congrFun h 0
      exact one_ne_zero h2
  · have h := heig i0
    rw [hlam0] at h
    rw [h]
    simp

-- Projection onto the synchronous mode commutes with the fields.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (δ : Fin 2 → Fin 1 → ℝ) :
    ∃ (i0 : Fin 2) (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (fun a => ∑ i, ⇑(e i0) i * (linearizedField edge1 edge2 w1 1 fid fid s t δ) i a)
        = modalField fid fid s t 1 0
            (fun a => ∑ i, ⇑(e i0) i * δ i a) := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, -, -, hlam0, -, -, hproj⟩ := thm
  refine ⟨i0, e, ?_⟩
  have h := hproj s t δ i0
  rwa [hlam0] at h

-- A transverse perturbation splits through the modal field at eigenvalue two.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (y : Fin 1 → ℝ) :
    linearizedField edge1 edge2 w1 1 fid fid s t (fun i => (![1, -1] : Fin 2 → ℝ) i • y)
      = fun i => (![1, -1] : Fin 2 → ℝ) i • modalField fid fid s t 1 2 y := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, hmodal, -⟩ := thm
  have hev : (laplacian edge1 edge2 w1) *ᵥ (![1, -1] : Fin 2 → ℝ)
      = (2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp [laplacian, orientedIncidence, edge1, edge2, w1, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.of_apply, Function.swap, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  exact hmodal s t 2 (![1, -1] : Fin 2 → ℝ) hev y

-- A transverse basis vector has zero coordinate sum and nonnegative eigenvalue.
example : ∃ (i0 : Fin 2) (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam : Fin 2 → ℝ) (k : Fin 2),
    k ≠ i0 ∧ (∑ i, ⇑(e k) i = 0) ∧ 0 ≤ lam k
      ∧ (laplacian edge1 edge2 w1) *ᵥ ⇑(e k) = lam k • ⇑(e k) := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, -, heig, -, hsum0, hnn, -⟩ := thm
  fin_cases i0
  · exact ⟨0, e, lam, 1, by decide, hsum0 1 (by decide), hnn 1, heig 1⟩
  · exact ⟨1, e, lam, 0, by decide, hsum0 0 (by decide), hnn 0, heig 0⟩

/-- First endpoints of the two edges of the path `0 - 1 - 2`. -/
private def pathEnd1 : Fin 2 → Fin 3 := ![0, 1]

/-- Second endpoints of the two edges of the path `0 - 1 - 2`. -/
private def pathEnd2 : Fin 2 → Fin 3 := ![1, 2]

/-- Unit weights on the path. -/
private noncomputable def pathW : Fin 2 → ℝ := fun _ => 1

/-- A real function applied to the single coordinate of a one-dimensional state. -/
private noncomputable def compwise (g : ℝ → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun z a => g (z a)

/-- Componentwise square. -/
private noncomputable def sq1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := compwise fun x => x ^ 2

/-- Componentwise sine. -/
private noncomputable def sin1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := compwise Real.sin

private theorem fderiv_compwise_apply {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (y δ : Fin 1 → ℝ) : fderiv ℝ (compwise g) y δ = fun a => g' (y a) * δ a := by
  have h : ∀ a : Fin 1, HasFDerivAt (fun z : Fin 1 → ℝ => g (z a))
      (g' (y a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) a) y := by
    intro a
    have hp : HasFDerivAt (fun z : Fin 1 → ℝ => z a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) a) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) a).hasFDerivAt
    exact (hg (y a)).comp_hasFDerivAt y hp
  unfold compwise
  rw [fderiv_pi fun a => (h a).differentiableAt]
  funext a
  rw [ContinuousLinearMap.pi_apply, (h a).fderiv]
  simp

private theorem fderiv_sq1 (y δ : Fin 1 → ℝ) :
    fderiv ℝ sq1 y δ = fun a => 2 * y a * δ a := by
  rw [sq1, fderiv_compwise_apply (g' := fun x => 2 * x) fun x => by
    simpa using hasDerivAt_pow 2 x]

private theorem fderiv_sin1 (y δ : Fin 1 → ℝ) :
    fderiv ℝ sin1 y δ = fun a => Real.cos (y a) * δ a := by
  rw [sin1, fderiv_compwise_apply Real.hasDerivAt_sin]

private theorem sq1_contDiff : ContDiff ℝ ∞ sq1 :=
  contDiff_pi.2 fun a => (contDiff_pi.1 contDiff_id a).pow 2

private theorem sin1_contDiff : ContDiff ℝ ∞ sin1 :=
  contDiff_pi.2 fun a => Real.contDiff_sin.comp (contDiff_pi.1 contDiff_id a)

private theorem path_laplacian :
    laplacian pathEnd1 pathEnd2 pathW = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [laplacian, orientedIncidence, pathEnd1, pathEnd2, pathW, Matrix.mul_apply,
      Fin.sum_univ_two, Function.swap]

-- On the path with square dynamics and sine coupling, the derivative of the coupled field at
-- the synchronous state with every coordinate `1`, applied to a perturbation of node `0`.
example :
    fderiv ℝ (coupledField pathEnd1 pathEnd2 pathW 1 sq1 sin1) (fun _ _ => (1 : ℝ))
        (fun i _ => (![1, 0, 0] : Fin 3 → ℝ) i)
      = ![fun _ => 2 - Real.cos 1, fun _ => Real.cos 1, fun _ => 0] := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 3) (ι := Fin 2)
    (by norm_num) le_rfl pathEnd1 pathEnd2 pathW (fun _ => zero_le_one) 1 sq1 sin1
    sq1_contDiff sin1_contDiff
  refine (thm.2.2.1 (fun _ _ => (1 : ℝ)) 0 _).trans ?_
  funext i a
  fin_cases i <;>
    simp [linearizedField, path_laplacian, fderiv_sq1, fderiv_sin1, Fin.sum_univ_three]

-- The eigenvector `(1, -2, 1)` of eigenvalue `3` splits the linearized field through the
-- modal field `y ↦ 2 s y - 3 cos(s) y`.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (y : Fin 1 → ℝ) :
    linearizedField pathEnd1 pathEnd2 pathW 1 sq1 sin1 s t
        (fun i => (![1, -2, 1] : Fin 3 → ℝ) i • y)
      = fun i a => (![1, -2, 1] : Fin 3 → ℝ) i *
          (2 * s t a * y a - 3 * (Real.cos (s t a) * y a)) := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 3) (ι := Fin 2)
    (by norm_num) le_rfl pathEnd1 pathEnd2 pathW (fun _ => zero_le_one) 1 sq1 sin1
    sq1_contDiff sin1_contDiff
  obtain ⟨-, -, -, hmodal, -⟩ := thm
  have hev : (laplacian pathEnd1 pathEnd2 pathW) *ᵥ (![1, -2, 1] : Fin 3 → ℝ)
      = (3 : ℝ) • (![1, -2, 1] : Fin 3 → ℝ) := by
    rw [path_laplacian]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  rw [hmodal s t 3 _ hev y]
  funext i a
  simp [modalField, fderiv_sq1, fderiv_sin1]

-- Projection onto every eigenbasis vector commutes with the fields, with modal field
-- `y ↦ 2 s y - λ cos(s) y` for the vector's eigenvalue `λ`.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (δ : Fin 3 → Fin 1 → ℝ) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (lam : Fin 3 → ℝ),
      (∀ k, (laplacian pathEnd1 pathEnd2 pathW) *ᵥ ⇑(e k) = lam k • ⇑(e k)) ∧
      ∀ k, (fun a => ∑ i, ⇑(e k) i *
          (linearizedField pathEnd1 pathEnd2 pathW 1 sq1 sin1 s t δ) i a)
        = fun a => (2 * s t a - lam k * Real.cos (s t a)) * ∑ i, ⇑(e k) i * δ i a := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 3) (ι := Fin 2)
    (by norm_num) le_rfl pathEnd1 pathEnd2 pathW (fun _ => zero_le_one) 1 sq1 sin1
    sq1_contDiff sin1_contDiff
  obtain ⟨-, -, -, -, -, -, -, e, lam, -, heig, -, -, -, hproj⟩ := thm
  refine ⟨e, lam, heig, fun k => ?_⟩
  rw [hproj s t δ k]
  funext a
  simp [modalField, fderiv_sq1, fderiv_sin1]
  ring

end MathlibExtTest.Dynamics.DiffusivelyCoupledOscillators
