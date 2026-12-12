/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Orthogonal perturbations of a complex diagonal matrix

This result is copied from the upstream formalization of Mark Rudelson and
Roman Vershynin's paper *Invertibility of random matrices: unitary and orthogonal
perturbations* (arXiv:1206.5180v2, Theorem 1.3) in
`FormalizedPapers/Probability/RudelsonVershynin2013/OrthogonalPerturbations/LowerTail.lean`.
The producer of the legacy proof is unverified.
-/

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal

namespace Matrix

private abbrev Orth (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private noncomputable def leastSingular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (n - 1)

private def complexMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofReal

private lemma root_factor_compare (x y ρ : ℝ) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (z : ℂ) (hz : ρ ≤ ‖(x : ℂ) - z‖) :
    ρ * ‖(y : ℂ) - z‖ ≤ 3 * ‖(x : ℂ) - z‖ := by
  have hxy : ‖(y : ℂ) - x‖ ≤ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])).trans le_rfl
  have htri : ‖(y : ℂ) - z‖ ≤ 2 + ‖(x : ℂ) - z‖ :=
    (norm_sub_le_norm_sub_add_norm_sub (y : ℂ) x z).trans (add_le_add hxy le_rfl)
  have h1 := mul_le_mul_of_nonneg_left htri hρ.le
  have h2 := mul_le_mul_of_nonneg_right hρ1 (norm_nonneg ((x : ℂ) - z))
  nlinarith

private lemma multiset_root_compare (s : Multiset ℂ) (x y ρ : ℝ)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : ∀ z ∈ s, ρ ≤ ‖(x : ℂ) - z‖) :
    ρ ^ s.card * ‖(s.map ((y : ℂ) - ·)).prod‖ ≤
      3 ^ s.card * ‖(s.map ((x : ℂ) - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := root_factor_compare x y ρ hx hy hρ hρ1 a (hs a (by simp))
    have ht := ih (fun z hz => hs z (by simp [hz]))
    have hm := mul_le_mul ha ht (by positivity) (by positivity)
    simpa only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul,
      pow_succ] using (by nlinarith [hm] :
        ρ ^ s.card * ρ * (‖(y : ℂ) - a‖ * ‖(s.map ((y : ℂ) - ·)).prod‖) ≤
        3 ^ s.card * 3 * (‖(x : ℂ) - a‖ * ‖(s.map ((x : ℂ) - ·)).prod‖))

private lemma polynomial_value_compare (p : Polynomial ℂ) (hp : p.natDegree ≤ 4)
    (x y ρ : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : ∀ z ∈ p.roots, ρ ≤ ‖(x : ℂ) - z‖) :
    ρ ^ 4 * ‖p.eval (y : ℂ)‖ ≤ 81 * ‖p.eval (x : ℂ)‖ := by
  have hcard : p.roots.card ≤ 4 := (Polynomial.card_roots' p).trans hp
  have hsmall : ρ ^ 4 ≤ ρ ^ p.roots.card :=
    pow_le_pow_of_le_one hρ.le hρ1 hcard
  have hlarge : (3 : ℝ) ^ p.roots.card ≤ 81 := by
    convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hcard using 1
    norm_num
  have h := multiset_root_compare p.roots x y ρ hx hy hρ hρ1 hs
  have h' : ρ ^ 4 * ‖(p.roots.map ((y : ℂ) - ·)).prod‖ ≤
      81 * ‖(p.roots.map ((x : ℂ) - ·)).prod‖ :=
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_right hlarge (norm_nonneg _)))
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots,
    norm_mul, norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left h' (norm_nonneg p.leadingCoeff)]

private lemma root_neighborhood_measure (p : Polynomial ℂ) (hp : p.natDegree ≤ 4)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (⋃ z ∈ p.roots.toFinset, Ioo (z.re - ρ) (z.re + ρ)) ≤
      ENNReal.ofReal (8 * ρ) := by
  classical
  have hc : p.roots.toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hp)
  calc
    _ ≤ ∑ z ∈ p.roots.toFinset, volume (Ioo (z.re - ρ) (z.re + ρ)) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((p.roots.toFinset.card : ℝ) * (2 * ρ)) := by
      simp only [Real.volume_Ioo]
      simp_rw [show ∀ z : ℂ, z.re + ρ - (z.re - ρ) = 2 * ρ by intro z; ring]
      simp [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hc' : (p.roots.toFinset.card : ℝ) ≤ 4 := by exact_mod_cast hc
      nlinarith)

private lemma complex_root_close_real {x ρ : ℝ} {z : ℂ}
    (h : ‖(x : ℂ) - z‖ < ρ) : x ∈ Ioo (z.re - ρ) (z.re + ρ) := by
  have h' := lt_of_le_of_lt (Complex.abs_re_le_norm ((x : ℂ) - z)) h
  simp only [Complex.sub_re, Complex.ofReal_re] at h'
  constructor <;> linarith [(abs_lt.mp h').1, (abs_lt.mp h').2]

private lemma polynomial_sublevel_measure (p : Polynomial ℂ) (hp : p.natDegree ≤ 4)
    (a ρ : ℝ) (_ha : 0 < a) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hy : ∃ y ∈ Icc (0 : ℝ) 1, a ≤ ‖p.eval (y : ℂ)‖) :
    volume {x : ℝ | x ∈ Icc 0 1 ∧ ‖p.eval (x : ℂ)‖ < a * ρ ^ 4 / 81} ≤
      ENNReal.ofReal (8 * ρ) := by
  classical
  obtain ⟨y, hy, hya⟩ := hy
  apply le_trans (measure_mono (show {x : ℝ | x ∈ Icc 0 1 ∧
      ‖p.eval (x : ℂ)‖ < a * ρ ^ 4 / 81} ⊆
      ⋃ z ∈ p.roots.toFinset, Ioo (z.re - ρ) (z.re + ρ) from ?_))
    (root_neighborhood_measure p hp ρ hρ.le)
  intro x hx
  by_contra h
  have hs : ∀ z ∈ p.roots, ρ ≤ ‖(x : ℂ) - z‖ := by
    intro z hz
    by_contra hz'
    exact h (mem_iUnion₂.mpr ⟨z, by simpa using hz,
      complex_root_close_real (lt_of_not_ge hz')⟩)
  have hh := polynomial_value_compare p hp x y ρ hx.1 hy hρ hρ1 hs
  have hm := mul_le_mul_of_nonneg_left hya (by positivity : 0 ≤ ρ ^ 4)
  linarith [hx.2]

private def planeLift {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + P * (C - 1) * Pᵀ

private lemma planeLift_one {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ) : planeLift P 1 = 1 := by
  simp [planeLift]

private lemma planeLift_mul {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) (C D : Matrix (Fin 2) (Fin 2) ℝ) :
    planeLift P C * planeLift P D = planeLift P (C * D) := by
  have hh : (P * (C - 1) * Pᵀ) * (P * (D - 1) * Pᵀ) =
      P * ((C - 1) * (D - 1)) * Pᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul]
  dsimp [planeLift]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hh]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private lemma planeLift_transpose {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : (planeLift P C)ᵀ = planeLift P Cᵀ := by
  simp [planeLift, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]

private def planeGroup {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) (C : Orth 2) : Orth n :=
  ⟨planeLift P C.val, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (by
    rw [planeLift_transpose, planeLift_mul P hP]
    rw [((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp C.property), planeLift_one])⟩

private lemma planeGroup_val {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) (C : Orth 2) :
    (planeGroup P hP C).val = planeLift P C.val := rfl

private def rotationMatrix (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]

private lemma rotationMatrix_orthogonal (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (rotationMatrix c s)ᵀ * rotationMatrix c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]

private def rotationGroup (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Orth 2 :=
  ⟨rotationMatrix c s,
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (rotationMatrix_orthogonal c s h)⟩

private lemma rotationMatrix_mul (c s a b : ℝ) :
    rotationMatrix c s * rotationMatrix a b = rotationMatrix (c * a - s * b) (s * a + c * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private noncomputable def rationalCos (r : ℝ) : ℝ := (1 - r ^ 2) / (1 + r ^ 2)

private noncomputable def rationalSin (r : ℝ) : ℝ := 2 * r / (1 + r ^ 2)

private lemma rational_rotation_identity (r : ℝ) : rationalCos r ^ 2 + rationalSin r ^ 2 = 1 := by
  have h : 1 + r ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [rationalCos, rationalSin]
  field_simp
  nlinarith

private lemma rationalCos_bound (r : ℝ) : |rationalCos r| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [rational_rotation_identity r, sq_nonneg (rationalSin r)]

private lemma rationalSin_bound (r : ℝ) : |rationalSin r| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [rational_rotation_identity r, sq_nonneg (rationalCos r)]

private lemma circle_square (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using z.normSq_coe

private lemma rationalCos_continuous : Continuous rationalCos := by
  unfold rationalCos
  exact (continuous_const.sub (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun x => (show (0 : ℝ) < 1 + x ^ 2 by positivity).ne')

private lemma rationalSin_continuous : Continuous rationalSin := by
  unfold rationalSin
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun x => (show (0 : ℝ) < 1 + x ^ 2 by positivity).ne')

private lemma planeGroup_continuous {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) : Continuous (planeGroup P hP) := by
  apply Continuous.subtype_mk
  change Continuous (fun C : Orth 2 => 1 + P * (C.val - 1) * Pᵀ)
  exact continuous_const.add ((continuous_const.matrix_mul
    (continuous_subtype_val.sub continuous_const)).matrix_mul continuous_const)

private noncomputable def rationalCircle (t : ℝ) : Circle :=
  ⟨⟨rationalCos t, rationalSin t⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def]
    have h := rational_rotation_identity t
    rw [Complex.normSq_apply]
    change Real.sqrt (rationalCos t * rationalCos t + rationalSin t * rationalSin t) = 1
    rw [← pow_two, ← pow_two, h, Real.sqrt_one]⟩

private lemma rationalCircle_re (t : ℝ) : (rationalCircle t : ℂ).re = rationalCos t := rfl

private lemma rationalCircle_im (t : ℝ) : (rationalCircle t : ℂ).im = rationalSin t := rfl

private lemma rationalCircle_continuous : Continuous rationalCircle := by
  apply Continuous.subtype_mk
  have h : Continuous (fun t => (rationalCos t : ℂ) + (rationalSin t : ℂ) * Complex.I) :=
    Continuous.add (Complex.continuous_ofReal.comp rationalCos_continuous)
      ((Complex.continuous_ofReal.comp rationalSin_continuous).mul continuous_const)
  have he : (fun t => (rationalCos t : ℂ) + (rationalSin t : ℂ) * Complex.I) =
      (fun t => Complex.mk (rationalCos t) (rationalSin t)) := by
    funext t
    apply Complex.ext <;> simp
  rwa [he] at h

private noncomputable def circleMatrix (z : Circle) : Orth 2 :=
  rotationGroup (z : ℂ).re (z : ℂ).im (circle_square z)

private lemma circleMatrix_one : circleMatrix 1 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleMatrix, rotationGroup, rotationMatrix]

private lemma circleMatrix_mul (z w : Circle) : circleMatrix (z * w) = circleMatrix z * circleMatrix w := by
  apply Subtype.ext
  change rotationMatrix _ _ = rotationMatrix _ _ * rotationMatrix _ _
  rw [rotationMatrix_mul]
  simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]
  congr 1
  ring

private noncomputable def planeCircle {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) : Circle →* Orth n where
  toFun z := planeGroup P hP (circleMatrix z)
  map_one' := by
    rw [circleMatrix_one]
    apply Subtype.ext
    exact planeLift_one P
  map_mul' z w := by
    rw [circleMatrix_mul]
    apply Subtype.ext
    exact (planeLift_mul P hP _ _).symm

private lemma planeCircle_continuous {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) : Continuous (planeCircle P hP) := by
  apply (planeGroup_continuous P hP).comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact (Complex.continuous_im.comp continuous_subtype_val).neg
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact Complex.continuous_re.comp continuous_subtype_val

private noncomputable def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma circleI_coe : (circleI : ℂ) = Complex.I := rfl

private lemma circle_function_coefficients {G : Type*} [Group G] (r : Circle →* G)
    (F A B : G → ℂ)
    (hzero : ∀ u, F u = 0 → A u = 0 ∧ B u = 0)
    (hrot : ∀ u, F u ≠ 0 → ∀ z : Circle,
      F (r z * u) = F u * (1 + ((z : ℂ).re - 1) * A u + (z : ℂ).im * B u))
    (u : G) : ∃ a b c : ℂ, ∀ z : Circle,
      A (r z * u) = (b * (z : ℂ).re + c * (z : ℂ).im) /
        (a + b * (z : ℂ).re + c * (z : ℂ).im) ∧
      B (r z * u) = (-b * (z : ℂ).im + c * (z : ℂ).re) /
        (a + b * (z : ℂ).re + c * (z : ℂ).im) := by
  by_cases he : ∃ w : Circle, F (r w * u) ≠ 0
  · obtain ⟨w, hw⟩ := he
    let v := r w * u
    let a := F v * (1 - A v)
    let b := F v * (A v * (w : ℂ).re - B v * (w : ℂ).im)
    let c := F v * (A v * (w : ℂ).im + B v * (w : ℂ).re)
    have hf (z : Circle) : F (r z * u) = a + b * (z : ℂ).re + c * (z : ℂ).im := by
      have h := hrot v hw (z * w⁻¹)
      have heq : r (z * w⁻¹) * v = r z * u := by simp [v, mul_assoc]
      rw [heq] at h
      rw [h]
      have hinv : (w : ℂ)⁻¹ = star (w : ℂ) := by
        exact (Circle.coe_inv_eq_conj w)
      dsimp [a, b, c]
      simp only [Complex.mul_re, Complex.mul_im, hinv, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      push_cast
      ring
    refine ⟨a, b, c, fun z => ?_⟩
    let x := r z * u
    by_cases hx : F x = 0
    · have hz := hzero x hx
      rw [show a + b * (z : ℂ).re + c * (z : ℂ).im = 0 from (hf z).symm.trans hx]
      simpa only [div_zero] using hz
    · have hm := hrot x hx (-1)
      have hi := hrot x hx circleI
      have hem : r (-1 : Circle) * x = r (-z) * u := by
        have hz : (-1 : Circle) * z = -z := by apply Circle.ext; simp
        change r (-1 : Circle) * (r z * u) = r (-z) * u
        rw [← mul_assoc, ← map_mul, hz]
      have hei : r circleI * x = r (circleI * z) * u := by simp [x, map_mul, mul_assoc]
      rw [hem, hf] at hm
      rw [hei, hf] at hi
      have hfx := hf z
      change F x = _ at hfx
      simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_zero, Circle.coe_mul, Complex.mul_re, Complex.mul_im,
        circleI_coe, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hm hi
      have hmp : F x * A x = b * (z : ℂ).re + c * (z : ℂ).im := by
        linear_combination hm / 2 + hfx / 2
      have hip : F x * B x = -b * (z : ℂ).im + c * (z : ℂ).re := by
        push_cast at hi
        linear_combination -hi + hmp - hfx
      constructor
      · rw [← hfx]
        apply (eq_div_iff hx).mpr
        simpa only [mul_comm] using hmp
      · rw [← hfx]
        apply (eq_div_iff hx).mpr
        simpa only [mul_comm] using hip
  · refine ⟨0, 0, 0, fun z => ?_⟩
    have hz : F (r z * u) = 0 := by by_contra h; exact he ⟨z, h⟩
    simpa using hzero _ hz

private def coordinatePlane {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin 2) ℝ :=
  fun k l => if l = 0 then if k = i then 1 else 0 else if k = j then 1 else 0

private lemma coordinatePlane_orthonormal {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (coordinatePlane i j)ᵀ * coordinatePlane i j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coordinatePlane, Matrix.mul_apply, Matrix.transpose_apply, hij, hij.symm]

private lemma complexMatrix_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    complexMatrix Aᵀ = (complexMatrix A)ᵀ := rfl

private def blockIndex {n : ℕ} (i j : Fin n) : Fin 2 → Fin n := ![i, j]

private lemma complex_coordinatePlane {n : ℕ} (i j : Fin n) (k : Fin n) (l : Fin 2) :
    complexMatrix (coordinatePlane i j) k l = if k = blockIndex i j l then 1 else 0 := by
  fin_cases l
  · by_cases h : k = i <;> simp [complexMatrix, coordinatePlane, blockIndex, h]
  · by_cases h : k = j <;> simp [complexMatrix, coordinatePlane, blockIndex, h]

private lemma compress_coordinatePlane {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (complexMatrix (coordinatePlane i j))ᵀ * N * complexMatrix (coordinatePlane i j) =
      N.submatrix (blockIndex i j) (blockIndex i j) := by
  ext a b
  simp [Matrix.mul_apply, complex_coordinatePlane, Matrix.transpose_apply, Matrix.submatrix_apply]

private lemma matrix_mul_entry_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin n) :
    ‖(A * B) i j‖ ≤ (n : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, a * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
    _ = _ := by simp; ring

private noncomputable def symmetricShift {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (C + Cᵀ - 1)

private noncomputable def skewHalf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (C - Cᵀ)

private def inverseDefect {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * Mᵀ - M - Mᵀ

private def pivotMinor {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (a i j : Fin n) : ℂ :=
  E a a * E i j - E a i * E a j

private lemma symmetricShift_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    (symmetricShift C)ᵀ = symmetricShift C := by
  simp [symmetricShift, Matrix.transpose_add, Matrix.transpose_sub, add_comm]

private lemma shifted_decomposition {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    C = symmetricShift C + skewHalf C + (1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [symmetricShift, skewHalf, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

private lemma inverse_times_symmetricShift {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℂ)
    (hMC : M * C = 1) :
    M * symmetricShift C = 1 - (1 / 2 : ℂ) • M - M * skewHalf C := by
  have hh := congrArg (M * ·) (shifted_decomposition C)
  rw [hMC, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hh
  rw [hh]
  abel

private lemma inverseDefect_identity {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℂ)
    (hMC : M * C = 1) :
    inverseDefect M = (-2 : ℂ) • (M * symmetricShift C * Mᵀ) := by
  have ht : Cᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMC, Matrix.transpose_one]
  have ht' : M * Cᵀ * Mᵀ = M := by rw [Matrix.mul_assoc, ht, Matrix.mul_one]
  have hm' : M * C * Mᵀ = Mᵀ := by rw [hMC, Matrix.one_mul]
  dsimp [inverseDefect, symmetricShift]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.sub_mul, Matrix.add_mul, ht', hm', Matrix.mul_one]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma skewHalf_entry_bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hC : ∀ i j, ‖C i j - C j i‖ ≤ L) (i j : Fin n) :
    ‖skewHalf C i j‖ ≤ L := by
  simp only [skewHalf, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith [hC i j]

private lemma inverse_symmetricShift_entry_bound {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℂ)
    (hMC : M * C = 1) {L k : ℝ} (hL : 0 ≤ L) (hk : 1 ≤ k)
    (hM : ∀ i j, ‖M i j‖ ≤ k) (hC : ∀ i j, ‖C i j - C j i‖ ≤ L)
    (i j : Fin n) :
    ‖(M * symmetricShift C) i j‖ ≤ ((n : ℝ) + 2) * k * (L + 1) := by
  have hW := skewHalf_entry_bound C hL hC
  have hprod := matrix_mul_entry_bound M (skewHalf C) (by linarith) hL hM hW i j
  rw [inverse_times_symmetricShift C M hMC]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hhalf : ‖(1 / 2 : ℂ) * M i j‖ ≤ k := by
    rw [norm_mul]
    norm_num
    linarith [hM i j]
  calc
    _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ + ‖(1 / 2 : ℂ) * M i j‖ +
        ‖(M * skewHalf C) i j‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 + k + (n : ℝ) * k * L := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by linarith : 0 ≤ k)]

private lemma pivot_contraction {n : ℕ} (E M : Matrix (Fin n) (Fin n) ℂ)
    (hE : Eᵀ = E) (a k l : Fin n) :
    E a a * (M * E * Mᵀ) k l - (M * E) k a * (M * E) l a =
      ∑ i, ∑ j, M k i * M l j * pivotMinor E a i j := by
  have hs (i j : Fin n) : E i j = E j i := by
    exact congrFun (congrFun hE.symm i) j
  rw [Matrix.mul_assoc M E Mᵀ]
  have hp : (M * E) k a * (M * E) l a =
      ∑ i, ∑ j, (M k i * E i a) * (M l j * E j a) := by
    simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  rw [hp]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, pivotMinor]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i a, hs j a]
  ring

private lemma pivot_contraction_bound {n : ℕ} (E M : Matrix (Fin n) (Fin n) ℂ)
    (hE : Eᵀ = E) {k b a : ℝ} (hk : 0 ≤ k) (_hb : 0 ≤ b) (ha : 0 ≤ a)
    (hM : ∀ i j, ‖M i j‖ ≤ k) (hME : ∀ i j, ‖(M * E) i j‖ ≤ a)
    (p : Fin n) (hp : ∀ i j, ‖pivotMinor E p i j‖ ≤ b) (i j : Fin n) :
    ‖E p p‖ * ‖(M * E * Mᵀ) i j‖ ≤ a ^ 2 + (n : ℝ) ^ 2 * k ^ 2 * b := by
  have he := pivot_contraction E M hE p i j
  have hs : ‖∑ l, ∑ m, M i l * M j m * pivotMinor E p l m‖ ≤
      (n : ℝ) ^ 2 * k ^ 2 * b := by
    calc
      _ ≤ ∑ l, ∑ m, ‖M i l * M j m * pivotMinor E p l m‖ := by
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _l : Fin n, ∑ _m : Fin n, k * k * b := by
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        intro m _
        simp only [norm_mul]
        exact mul_le_mul (mul_le_mul (hM i l) (hM j m) (norm_nonneg _) hk)
          (hp l m) (norm_nonneg _) (mul_nonneg hk hk)
      _ = _ := by simp; ring
  have hm : ‖(M * E) i p * (M * E) j p‖ ≤ a ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hME i p) (hME j p) (norm_nonneg _) ha
  rw [← norm_mul, ← sub_add_cancel (E p p * (M * E * Mᵀ) i j)
    ((M * E) i p * (M * E) j p), he]
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def arcPolynomial (a b c : ℂ) : Polynomial ℂ :=
  Polynomial.C (a + b) + Polynomial.C (2 * c) * Polynomial.X +
    Polynomial.C (a - b) * Polynomial.X ^ 2

private lemma arcPolynomial_degree (a b c : ℂ) : (arcPolynomial a b c).natDegree ≤ 4 := by
  dsimp [arcPolynomial]
  compute_degree
  norm_num

private lemma arcPolynomial_eval (a b c : ℂ) (t : ℝ) :
    (arcPolynomial a b c).eval (t : ℂ) =
      (1 + (t : ℂ) ^ 2) * (a + b * rationalCos t + c * rationalSin t) := by
  have ht : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have hr : 1 + t ^ 2 ≠ (0 : ℝ) := ne_of_gt (by positivity)
    exact_mod_cast hr
  simp [arcPolynomial, rationalCos, rationalSin]
  field_simp
  ring

private lemma arcPolynomial_samples (a b c : ℂ) :
    ‖a‖ + ‖b‖ + ‖c‖ ≤
      6 * (‖(arcPolynomial a b c).eval 0‖ + ‖(arcPolynomial a b c).eval 1‖ +
        ‖(arcPolynomial a b c).eval (1 / 2)‖) := by
  let p := arcPolynomial a b c
  have ha : 2 * a = 3 * p.eval 0 + 2 * p.eval 1 - 4 * p.eval (1 / 2) := by
    simp [p, arcPolynomial]; ring
  have hb : 2 * b = -p.eval 0 - 2 * p.eval 1 + 4 * p.eval (1 / 2) := by
    simp [p, arcPolynomial]; ring
  have hc : 2 * c = 4 * p.eval (1 / 2) - 3 * p.eval 0 - p.eval 1 := by
    simp [p, arcPolynomial]; ring
  have hna : 2 * ‖a‖ ≤ 3 * ‖p.eval 0‖ + 2 * ‖p.eval 1‖ + 4 * ‖p.eval (1 / 2)‖ := by
    have h := (norm_sub_le (3 * p.eval 0 + 2 * p.eval 1) (4 * p.eval (1 / 2))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [← ha] at h
    simpa only [norm_mul, Complex.norm_ofNat] using h
  have hnb : 2 * ‖b‖ ≤ ‖p.eval 0‖ + 2 * ‖p.eval 1‖ + 4 * ‖p.eval (1 / 2)‖ := by
    have h := (norm_add_le (-p.eval 0 - 2 * p.eval 1) (4 * p.eval (1 / 2))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← hb] at h
    simpa only [norm_mul, norm_neg, Complex.norm_ofNat] using h
  have hnc : 2 * ‖c‖ ≤ 4 * ‖p.eval (1 / 2)‖ + 3 * ‖p.eval 0‖ + ‖p.eval 1‖ := by
    have h := (norm_sub_le (4 * p.eval (1 / 2) - 3 * p.eval 0) (p.eval 1)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← hc] at h
    simpa only [norm_mul, Complex.norm_ofNat] using h
  dsimp [p] at hna hnb hnc
  linarith [norm_nonneg ((arcPolynomial a b c).eval 0),
    norm_nonneg ((arcPolynomial a b c).eval 1)]

private lemma arcPolynomial_witness (a b c : ℂ) :
    ∃ y ∈ Icc (0 : ℝ) 1,
      (‖a‖ + ‖b‖ + ‖c‖) / 20 ≤ ‖(arcPolynomial a b c).eval (y : ℂ)‖ := by
  have h := arcPolynomial_samples a b c
  by_cases h0 : (‖a‖ + ‖b‖ + ‖c‖) / 20 ≤ ‖(arcPolynomial a b c).eval 0‖
  · exact ⟨0, by constructor <;> norm_num, by simpa using h0⟩
  by_cases h1 : (‖a‖ + ‖b‖ + ‖c‖) / 20 ≤ ‖(arcPolynomial a b c).eval 1‖
  · exact ⟨1, by constructor <;> norm_num, by simpa using h1⟩
  refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hnon : 0 ≤ ‖a‖ + ‖b‖ + ‖c‖ := by positivity
  linarith

private lemma rational_arc_coefficient_measure (a b c : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    volume {t : ℝ | t ∈ Icc 0 1 ∧
      (10000 / ρ ^ 4 < ‖(b * rationalCos t + c * rationalSin t) /
          (a + b * rationalCos t + c * rationalSin t)‖ ∨
       10000 / ρ ^ 4 < ‖(-b * rationalSin t + c * rationalCos t) /
          (a + b * rationalCos t + c * rationalSin t)‖)} ≤ ENNReal.ofReal (8 * ρ) := by
  let L := ‖a‖ + ‖b‖ + ‖c‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  by_cases hzero : L = 0
  · have ha : a = 0 := norm_eq_zero.mp (by dsimp [L] at hzero; linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c])
    have hb : b = 0 := norm_eq_zero.mp (by dsimp [L] at hzero; linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c])
    have hc : c = 0 := norm_eq_zero.mp (by dsimp [L] at hzero; linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c])
    simp [ha, hb, hc, not_lt_of_ge (by positivity : 0 ≤ 10000 / ρ ^ 4)]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
  apply le_trans (measure_mono (show _ ⊆ {t : ℝ | t ∈ Icc 0 1 ∧
      ‖(arcPolynomial a b c).eval (t : ℂ)‖ < (L / 20) * ρ ^ 4 / 81} from ?_))
    (polynomial_sublevel_measure (arcPolynomial a b c) (arcPolynomial_degree a b c)
      (L / 20) ρ (by positivity) hρ hρ1 (arcPolynomial_witness a b c))
  rintro t ⟨ht, hbad⟩
  refine ⟨ht, ?_⟩
  have hcos : ‖(rationalCos t : ℂ)‖ ≤ 1 := by simpa using rationalCos_bound t
  have hsin : ‖(rationalSin t : ℂ)‖ ≤ 1 := by simpa using rationalSin_bound t
  have hbc : ‖b‖ + ‖c‖ ≤ L := by dsimp [L]; linarith [norm_nonneg a]
  have hn1 : ‖b * rationalCos t + c * rationalSin t‖ ≤ L := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcos (norm_nonneg b),
      mul_le_mul_of_nonneg_left hsin (norm_nonneg c)]
  have hn2 : ‖-b * rationalSin t + c * rationalCos t‖ ≤ L := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_neg]
    nlinarith [mul_le_mul_of_nonneg_left hsin (norm_nonneg b),
      mul_le_mul_of_nonneg_left hcos (norm_nonneg c)]
  let v := a + b * rationalCos t + c * rationalSin t
  have hv : v ≠ 0 := by
    intro hz
    simp only [v] at hz
    rcases hbad with h | h <;> simp only [hz, div_zero, norm_zero] at h <;>
      exact (not_lt_of_ge (by positivity : 0 ≤ 10000 / ρ ^ 4)) h
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsmall : 10000 * ‖v‖ < L * ρ ^ 4 := by
    rcases hbad with h | h
    · rw [norm_div] at h
      have h' := (div_lt_div_iff₀ (by positivity : 0 < ρ ^ 4) hvpos).mp h
      exact h'.trans_le (mul_le_mul_of_nonneg_right hn1 (by positivity))
    · rw [norm_div] at h
      have h' := (div_lt_div_iff₀ (by positivity : 0 < ρ ^ 4) hvpos).mp h
      exact h'.trans_le (mul_le_mul_of_nonneg_right hn2 (by positivity))
  have ht2 : 1 + t ^ 2 ≤ 2 := by nlinarith [ht.1, ht.2]
  have hp : ‖(arcPolynomial a b c).eval (t : ℂ)‖ ≤ 2 * ‖v‖ := by
    rw [arcPolynomial_eval, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ht2
  nlinarith [mul_pos hLpos (pow_pos hρ 4)]

private noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

local instance unitInterval_probability : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Icc]

private lemma unitInterval_apply_le {s : Set ℝ} (hs : MeasurableSet s) :
    unitIntervalMeasure s ≤ volume {t : ℝ | t ∈ Icc 0 1 ∧ t ∈ s} := by
  rw [unitIntervalMeasure, Measure.restrict_apply hs]
  apply measure_mono
  exact fun _ h => ⟨h.2, h.1⟩

private lemma invariant_slice_bound {G : Type*} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (T : ℝ → G → G) (hT : Measurable (Function.uncurry T))
    (hpres : ∀ t, MeasurePreserving (T t) μ μ)
    (s : Set G) (hs : MeasurableSet s) (B : ℝ≥0∞)
    (hB : ∀ x, unitIntervalMeasure {t | T t x ∈ s} ≤ B) : μ s ≤ B := by
  let e : Set (ℝ × G) := {p | T p.1 p.2 ∈ s}
  have he : MeasurableSet e := hs.preimage hT
  have hfirst : unitIntervalMeasure.prod μ e = μ s := by
    rw [Measure.prod_apply he]
    have hpre (t : ℝ) : μ (Prod.mk t ⁻¹' e) = μ s := by
      exact (hpres t).measure_preimage hs.nullMeasurableSet
    simp_rw [hpre]
    simp
  rw [← hfirst, Measure.prod_apply_symm he]
  calc
    _ ≤ ∫⁻ _ : G, B ∂μ := lintegral_mono fun x => hB x
    _ = B := by simp

private lemma bound_finite_union {G I : Type*} [MeasurableSpace G] [Fintype I]
    (μ : Measure G) (s : I → Set G) (B : ℝ≥0∞) (hB : ∀ i, μ (s i) ≤ B) :
    μ (⋃ i, s i) ≤ Fintype.card I * B := by
  calc
    _ ≤ ∑ i, μ (s i) := measure_iUnion_fintype_le μ s
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => hB i
    _ = _ := by simp

private lemma complexMatrix_orthogonal {n : ℕ} (U : Orth n) :
    (complexMatrix U.val)ᵀ * complexMatrix U.val = 1 := by
  have hmul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
      complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have hone {k : ℕ} : complexMatrix (1 : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    Complex.ofRealHom.mapMatrix.map_one
  rw [← complexMatrix_transpose, ← hmul,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property, hone]

private lemma circle_coefficient_probability {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (r : Circle →* G) (hr : Continuous r) (F A B : G → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (hzero : ∀ u, F u = 0 → A u = 0 ∧ B u = 0)
    (hrot : ∀ u, F u ≠ 0 → ∀ z : Circle,
      F (r z * u) = F u * (1 + ((z : ℂ).re - 1) * A u + (z : ℂ).im * B u))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    μ {u | 10000 / ρ ^ 4 < ‖A u‖ ∨ 10000 / ρ ^ 4 < ‖B u‖} ≤
      ENNReal.ofReal (8 * ρ) := by
  let s := {u | 10000 / ρ ^ 4 < ‖A u‖ ∨ 10000 / ρ ^ 4 < ‖B u‖}
  have hs : MeasurableSet s := (measurableSet_lt measurable_const hA.norm).union
    (measurableSet_lt measurable_const hB.norm)
  let T : ℝ → G → G := fun t u => r (rationalCircle t) * u
  apply invariant_slice_bound μ T
    ((hr.comp (rationalCircle_continuous.comp continuous_fst)).mul continuous_snd).measurable
    (fun t => measurePreserving_mul_left μ _) s hs
  intro u
  obtain ⟨a, b, c, habc⟩ := circle_function_coefficients r F A B hzero hrot u
  have heq : {t | T t u ∈ s} = {t : ℝ |
      (10000 / ρ ^ 4 < ‖(b * rationalCos t + c * rationalSin t) /
          (a + b * rationalCos t + c * rationalSin t)‖ ∨
       10000 / ρ ^ 4 < ‖(-b * rationalSin t + c * rationalCos t) /
          (a + b * rationalCos t + c * rationalSin t)‖)} := by
    ext t
    simp only [mem_ofPred_eq, T, s, (habc (rationalCircle t)).1,
      (habc (rationalCircle t)).2, rationalCircle_re, rationalCircle_im]
  have hm : MeasurableSet {t | T t u ∈ s} :=
    hs.preimage ((hr.comp rationalCircle_continuous).mul_const u).measurable
  apply le_trans (unitInterval_apply_le hm)
  rw [heq]
  exact rational_arc_coefficient_measure a b c ρ hρ hρ1

private def planeCompression {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (complexMatrix P)ᵀ * C * complexMatrix P

private def rotationAlpha (C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  C 0 0 + C 1 1 - 2 * C.det

private def rotationBeta (C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := C 0 1 - C 1 0

private lemma two_rotation_det (C : Matrix (Fin 2) (Fin 2) ℂ)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (1 + C * (complexMatrix (rotationMatrix c s) - 1)).det =
      1 + ((c : ℂ) - 1) * rotationAlpha C + (s : ℂ) * rotationBeta C := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    rotationAlpha, rotationBeta, complexMatrix, rotationMatrix]
  linear_combination (C 0 0 * C 1 1 - C 0 1 * C 1 0) * hc

private def perturbationDet {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (U : Orth n) : ℂ :=
  (D + complexMatrix U.val).det

private noncomputable def inverseProduct {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (U : Orth n) :
    Matrix (Fin n) (Fin n) ℂ := complexMatrix U.val * (D + complexMatrix U.val)⁻¹

private noncomputable def perturbationAlpha {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) (U : Orth n) : ℂ :=
  rotationAlpha (planeCompression P (inverseProduct D U))

private noncomputable def perturbationBeta {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) (U : Orth n) : ℂ :=
  rotationBeta (planeCompression P (inverseProduct D U))

private lemma complexMatrix_planeLift {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    complexMatrix (planeLift P C) =
      1 + complexMatrix P * (complexMatrix C - 1) * (complexMatrix P)ᵀ := by
  have ha {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
      complexMatrix (A + B) = complexMatrix A + complexMatrix B := by
    exact Matrix.map_add Complex.ofReal Complex.ofReal_add A B
  have hs {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
      complexMatrix (A - B) = complexMatrix A - complexMatrix B := by
    exact Matrix.map_sub Complex.ofReal Complex.ofReal_sub A B
  have hmul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
      complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have hone {k : ℕ} : complexMatrix (1 : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    Complex.ofRealHom.mapMatrix.map_one
  rw [planeLift, ha, hone, hmul, hmul,
    complexMatrix_transpose, hs, hone]

private lemma perturbationDet_rotation {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) (hP : Pᵀ * P = 1) (U : Orth n)
    (hU : perturbationDet D U ≠ 0) (z : Circle) :
    perturbationDet D (planeCircle P hP z * U) = perturbationDet D U *
      (1 + ((z : ℂ).re - 1) * perturbationAlpha D P U + (z : ℂ).im * perturbationBeta D P U) := by
  let A := D + complexMatrix U.val
  let Q := complexMatrix P
  let R := complexMatrix (circleMatrix z).val
  have he : D + complexMatrix (planeCircle P hP z * U).val =
      A + (Q * (R - 1)) * (Qᵀ * complexMatrix U.val) := by
    have hmul : ∀ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ),
        complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
      fun A B => Matrix.map_mul (f := Complex.ofRealHom)
    simp only [Matrix.UnitaryGroup.mul_val, hmul, planeCircle,
      MonoidHom.coe_mk, OneHom.coe_mk, planeGroup_val, complexMatrix_planeLift,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    dsimp [A, Q, R]
    abel
  change (D + complexMatrix (planeCircle P hP z * U).val).det = _
  rw [he, Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr hU)]
  have hc : (Qᵀ * complexMatrix U.val) * A⁻¹ * (Q * (R - 1)) =
      planeCompression P (inverseProduct D U) * (R - 1) := by
    simp only [planeCompression, inverseProduct, A, Q, Matrix.mul_assoc]
  rw [hc]
  change A.det * (1 + planeCompression P (inverseProduct D U) *
      (complexMatrix (rotationMatrix (z : ℂ).re (z : ℂ).im) - 1)).det = _
  rw [two_rotation_det _ _ _ (circle_square z)]
  rfl

private lemma perturbation_coefficients_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) (U : Orth n) (hU : perturbationDet D U = 0) :
    perturbationAlpha D P U = 0 ∧ perturbationBeta D P U = 0 := by
  have h : (D + complexMatrix U.val)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by
      change ¬IsUnit (perturbationDet D U)
      rw [hU]; simp)
  simp [perturbationAlpha, perturbationBeta, planeCompression, inverseProduct,
    rotationAlpha, rotationBeta, h]

private noncomputable def mixedPlane {n : ℕ} (a i j : Fin n) : Matrix (Fin n) (Fin 2) ℝ :=
  fun k l => if l = 0 then if k = a then 1 else 0 else
    (3 / 5 : ℝ) * (if k = i then 1 else 0) + (4 / 5 : ℝ) * (if k = j then 1 else 0)

private lemma mixedPlane_orthonormal {n : ℕ} (a i j : Fin n)
    (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j) :
    (mixedPlane a i j)ᵀ * mixedPlane a i j = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [mixedPlane, Matrix.mul_apply, Matrix.transpose_apply, hai, haj, hij,
      hai.symm, haj.symm, hij.symm, add_mul, mul_add, Finset.sum_add_distrib]
  norm_num

private lemma planeCompression_symmetricShift {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ)
    (hP : Pᵀ * P = 1) (C : Matrix (Fin n) (Fin n) ℂ) :
    planeCompression P (symmetricShift C) = symmetricShift (planeCompression P C) := by
  have h : (complexMatrix P)ᵀ * complexMatrix P = 1 := by
    have hmul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
        complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
      Matrix.map_mul (f := Complex.ofRealHom)
    have hone {k : ℕ} : complexMatrix (1 : Matrix (Fin k) (Fin k) ℝ) = 1 :=
      Complex.ofRealHom.mapMatrix.map_one
    rw [← complexMatrix_transpose, ← hmul, hP, hone]
  simp only [planeCompression, symmetricShift, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, h,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma symmetricShift_det_formula (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricShift C).det = (1 / 4 : ℂ) - rotationAlpha C / 2 - rotationBeta C ^ 2 / 4 := by
  simp [symmetricShift, Matrix.det_fin_two, rotationAlpha, rotationBeta]
  ring

private lemma symmetricShift_det_bound (C : Matrix (Fin 2) (Fin 2) ℂ) {L : ℝ} (hL : 1 ≤ L)
    (ha : ‖rotationAlpha C‖ ≤ L) (hb : ‖rotationBeta C‖ ≤ L) :
    ‖(symmetricShift C).det‖ ≤ (L + 1) ^ 2 := by
  rw [symmetricShift_det_formula]
  have h := (norm_sub_le ((1 / 4 : ℂ) - rotationAlpha C / 2)
    (rotationBeta C ^ 2 / 4)).trans (add_le_add (norm_sub_le _ _) le_rfl)
  simp only [norm_div, norm_pow, norm_one, Complex.norm_ofNat] at h
  have hbsq : ‖rotationBeta C‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (rotationBeta C)]
  nlinarith

private lemma planeCompression_coordinate {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    planeCompression (coordinatePlane i j) C = !![C i i, C i j; C j i, C j j] := by
  rw [planeCompression, compress_coordinatePlane]
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

private lemma planeCompression_mixed {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (a i j : Fin n) :
    planeCompression (mixedPlane a i j) C =
      !![C a a, (3 / 5 : ℂ) * C a i + (4 / 5 : ℂ) * C a j;
        (3 / 5 : ℂ) * C i a + (4 / 5 : ℂ) * C j a,
        (9 / 25 : ℂ) * C i i + (12 / 25 : ℂ) * (C i j + C j i) + (16 / 25 : ℂ) * C j j] := by
  have hp (k : Fin n) (l : Fin 2) : complexMatrix (mixedPlane a i j) k l =
      if l = 0 then if k = a then 1 else 0 else
      (3 / 5 : ℂ) * (if k = i then 1 else 0) + (4 / 5 : ℂ) * (if k = j then 1 else 0) := by
    fin_cases l
    · by_cases hka : k = a <;> simp [complexMatrix, mixedPlane, hka]
    · by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp_all [complexMatrix, mixedPlane]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [planeCompression, Matrix.mul_apply, Matrix.transpose_apply, hp,
      add_mul, mul_add, Finset.sum_add_distrib] <;> ring

private lemma mixed_minor_identity {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : Eᵀ = E) (a i j : Fin n) :
    (24 : ℂ) * pivotMinor E a i j =
      25 * (planeCompression (mixedPlane a i j) E).det -
        9 * (planeCompression (coordinatePlane a i) E).det -
        16 * (planeCompression (coordinatePlane a j) E).det := by
  have hs (i j : Fin n) : E i j = E j i := congrFun (congrFun hE.symm i) j
  rw [planeCompression_mixed, planeCompression_coordinate, planeCompression_coordinate]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [pivotMinor]
  rw [hs i a, hs j a, hs j i]
  ring

private lemma controlled_pivotMinors {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) {L : ℝ} (hL : 1 ≤ L)
    (hp : ∀ i j, i ≠ j →
      ‖rotationAlpha (planeCompression (coordinatePlane i j) C)‖ ≤ L ∧
      ‖rotationBeta (planeCompression (coordinatePlane i j) C)‖ ≤ L)
    (ht : ∀ a i j, a ≠ i → a ≠ j → i ≠ j →
      ‖rotationAlpha (planeCompression (mixedPlane a i j) C)‖ ≤ L ∧
      ‖rotationBeta (planeCompression (mixedPlane a i j) C)‖ ≤ L) :
    ∀ a i j, ‖pivotMinor (symmetricShift C) a i j‖ ≤ 3 * (L + 1) ^ 2 := by
  let E := symmetricShift C
  have he : Eᵀ = E := symmetricShift_symm C
  have hs (i j : Fin n) : E i j = E j i := congrFun (congrFun he.symm i) j
  have hprincipal (i j : Fin n) : ‖(planeCompression (coordinatePlane i j) E).det‖ ≤ (L + 1) ^ 2 := by
    by_cases hij : i = j
    · subst j
      suffices 0 ≤ (L + 1) ^ 2 by
        simpa [planeCompression_coordinate, Matrix.det_fin_two] using this
      positivity
    · rw [planeCompression_symmetricShift _ (coordinatePlane_orthonormal i j hij)]
      exact symmetricShift_det_bound _ hL (hp i j hij).1 (hp i j hij).2
  intro a i j
  change ‖pivotMinor E a i j‖ ≤ _
  by_cases hai : a = i
  · subst i
    suffices 0 ≤ 3 * (L + 1) ^ 2 by simpa [pivotMinor] using this
    positivity
  by_cases haj : a = j
  · subst j
    have hz : pivotMinor E a i a = 0 := by rw [pivotMinor, hs i a]; ring
    rw [hz, norm_zero]
    positivity
  by_cases hij : i = j
  · subst j
    have hh := hprincipal a i
    rw [planeCompression_coordinate] at hh
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
    have hm : pivotMinor E a i i = E a a * E i i - E a i * E i a := by
      rw [pivotMinor, hs a i]
    rw [hm]
    nlinarith [sq_nonneg (L + 1)]
  have hmix : ‖(planeCompression (mixedPlane a i j) E).det‖ ≤ (L + 1) ^ 2 := by
    rw [planeCompression_symmetricShift _ (mixedPlane_orthonormal a i j hai haj hij)]
    exact symmetricShift_det_bound _ hL (ht a i j hai haj hij).1 (ht a i j hai haj hij).2
  have hm := mixed_minor_identity E he a i j
  have hnorm := (norm_sub_le (25 * (planeCompression (mixedPlane a i j) E).det -
      9 * (planeCompression (coordinatePlane a i) E).det)
      (16 * (planeCompression (coordinatePlane a j) E).det)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [← hm] at hnorm
  simp only [norm_mul, Complex.norm_ofNat] at hnorm
  nlinarith [hprincipal a i, hprincipal a j, sq_nonneg (L + 1)]

private lemma controlled_skew_entries {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ i j, i ≠ j → ‖rotationBeta (planeCompression (coordinatePlane i j) C)‖ ≤ L) :
    ∀ i j, ‖C i j - C j i‖ ≤ L := by
  intro i j
  by_cases hij : i = j
  · subst j; simpa using hL
  · simpa [planeCompression_coordinate, rotationBeta] using hp i j hij

private lemma complexMatrix_continuous {m n : ℕ} :
    Continuous (complexMatrix : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℂ) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private lemma matrix_inverse_measurable (n : ℕ) :
    Measurable (Inv.inv : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  apply Measurable.of_eval_matrix
  intro i j
  have hd : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) :=
    continuous_id.matrix_det.measurable
  have ha : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => A.adjugate i j) :=
    continuous_id.matrix_adjugate.measurable.eval_matrix
  convert hd.inv.mul ha using 1
  funext A
  change A⁻¹ i j = A.det⁻¹ * A.adjugate i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

private lemma inverseProduct_measurable {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    Measurable (inverseProduct D) := by
  have hu : Continuous (fun U : Orth n => complexMatrix U.val) :=
    complexMatrix_continuous.comp continuous_subtype_val
  exact hu.measurable.mul ((matrix_inverse_measurable n).comp (continuous_const.add hu).measurable)

private lemma planeCompression_measurable {n : ℕ} (P : Matrix (Fin n) (Fin 2) ℝ) :
    Measurable (planeCompression P) := by
  apply Continuous.measurable
  unfold planeCompression
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private lemma rotationAlpha_measurable : Measurable rotationAlpha := by
  have hc : Continuous rotationAlpha := by
    unfold rotationAlpha
    exact ((continuous_apply_apply 0 0).add (continuous_apply_apply 1 1)).sub
      (continuous_const.mul continuous_id.matrix_det)
  exact hc.measurable

private lemma rotationBeta_measurable : Measurable rotationBeta := by
  have hc : Continuous rotationBeta := by
    unfold rotationBeta
    exact (continuous_apply_apply 0 1).sub (continuous_apply_apply 1 0)
  exact hc.measurable

private lemma perturbationAlpha_measurable {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) : Measurable (perturbationAlpha D P) :=
  rotationAlpha_measurable.comp ((planeCompression_measurable P).comp (inverseProduct_measurable D))

private lemma perturbationBeta_measurable {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin 2) ℝ) : Measurable (perturbationBeta D P) :=
  rotationBeta_measurable.comp ((planeCompression_measurable P).comp (inverseProduct_measurable D))

private lemma plane_coefficient_tail {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (μ : Measure (Orth n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (P : Matrix (Fin n) (Fin 2) ℝ) (hP : Pᵀ * P = 1)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    μ {U | 10000 / ρ ^ 4 < ‖perturbationAlpha D P U‖ ∨
      10000 / ρ ^ 4 < ‖perturbationBeta D P U‖} ≤ ENNReal.ofReal (8 * ρ) :=
  circle_coefficient_probability μ (planeCircle P hP) (planeCircle_continuous P hP)
    (perturbationDet D) (perturbationAlpha D P) (perturbationBeta D P)
    (perturbationAlpha_measurable D P) (perturbationBeta_measurable D P)
    (perturbation_coefficients_zero D P) (fun U hU z => perturbationDet_rotation D P hP U hU z)
    ρ hρ hρ1

private lemma finite_scalar_singular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Set.Finite {x : ℝ | (A + (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} := by
  have hp : (-A).charpoly ≠ 0 := (Matrix.charpoly_monic (-A)).ne_zero
  have hf := Polynomial.finite_setOfPred_isRoot hp
  have hi : Function.Injective (Complex.ofReal : ℝ → ℂ) := Complex.ofReal_injective
  have hpre := hf.preimage (Set.injOn_of_injective hi)
  apply hpre.subset
  intro x hx
  change (A + (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 at hx
  change (-A).charpoly.eval (x : ℂ) = 0
  rw [Matrix.eval_charpoly]
  simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal, sub_neg_eq_add, add_comm] using hx

private lemma scalar_regularization_ae {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (μ : Measure (Orth n)) [IsProbabilityMeasure μ] :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ U : Orth n ∂μ,
      (D + (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + complexMatrix U.val).det ≠ 0 := by
  have hc : Continuous (fun p : ℝ × Orth n =>
      (D + (p.1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + complexMatrix p.2.val).det) := by
    apply Continuous.matrix_det
    exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).add
      (complexMatrix_continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hm : MeasurableSet {p : ℝ × Orth n |
      (D + (p.1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + complexMatrix p.2.val).det ≠ 0} :=
    (isClosed_eq hc continuous_const).isOpen_compl.measurableSet
  rw [Measure.ae_ae_comm hm]
  apply Filter.Eventually.of_forall
  intro U
  have hf := (finite_scalar_singular (D + complexMatrix U.val)).measure_zero volume
  have hh := measure_eq_zero_iff_ae_notMem.mp hf
  filter_upwards [hh] with x hx
  simpa only [mem_ofPred_eq, add_right_comm] using hx

private lemma small_scalar_regularization {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (μ : Measure (Orth n)) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ ∀ᵐ U : Orth n ∂μ,
      (D + (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + complexMatrix U.val).det ≠ 0 := by
  have hm : volume (Ioo 0 ε) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨x, hx, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    ((scalar_regularization_ae D μ).filter_mono (ae_restrict_le))
  exact ⟨x, hx.1, hx.2, hh⟩

private lemma square_gap_under_shift {n : ℕ} (d : Fin n → ℂ) {K δ ε : ℝ}
    (hK : 1 ≤ K) (_hδ : 0 < δ) (hd : ∀ i, ‖d i‖ ≤ K)
    (hgap : ∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ δ / (8 * K)) :
    ∃ i j, δ / 2 ≤ ‖(d i + (ε : ℂ)) ^ 2 - (d j + (ε : ℂ)) ^ 2‖ := by
  obtain ⟨i, j, hij⟩ := hgap
  refine ⟨i, j, ?_⟩
  have he : d i ^ 2 - d j ^ 2 =
      ((d i + (ε : ℂ)) ^ 2 - (d j + (ε : ℂ)) ^ 2) - (2 : ℂ) * ε * (d i - d j) := by ring
  have he' := norm_sub_le ((d i + (ε : ℂ)) ^ 2 - (d j + (ε : ℂ)) ^ 2)
    ((2 : ℂ) * ε * (d i - d j))
  rw [← he] at he'
  have hb : ‖(2 : ℂ) * ε * (d i - d j)‖ ≤ 4 * ε * K := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hε]
    have hh := (norm_sub_le (d i) (d j)).trans (add_le_add (hd i) (hd j))
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * ε)]
  have hε' : ε * (8 * K) ≤ δ := (le_div_iff₀ (by positivity)).mp hεsmall
  linarith

private lemma euclidean_norm_le_sum {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have h := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr x
  conv_lhs => rw [← h]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp [norm_smul, EuclideanSpace.basisFun_repr]

private lemma matrix_opnorm_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ i j, ‖A i j‖ ≤ L) : ‖A‖ ≤ (n : ℝ) ^ 2 * L := by
  rw [Matrix.cstar_norm_def]
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).opNorm_le_bound (by positivity)
  intro x
  change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ ≤ _
  apply (euclidean_norm_le_sum _).trans
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, L * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      change ‖∑ j, A i j * x j‖ ≤ _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hA i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hL
    _ = _ := by simp; ring

private lemma eigenvector_singular_value {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ ‖T x‖ = T.singularValues i := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine ⟨b i, b.norm_eq_one i, ?_⟩
  have hs := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
  change (T.adjoint ∘ₗ T) (b i) = _ • b i at hs
  have hi : inner ℂ (b i) ((T.adjoint ∘ₗ T) (b i)) = inner ℂ (T (b i)) (T (b i)) :=
    T.adjoint_inner_right (b i) (T (b i))
  rw [hs] at hi
  have hr := congrArg Complex.re hi
  simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at hr
  norm_cast at hr
  norm_num at hr
  rw [T.singularValues_fin hn i]
  rw [hr]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

private lemma leastSingular_witness {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ = leastSingular A := by
  exact eigenvector_singular_value (Matrix.toEuclideanLin A) ⟨n - 1, Nat.sub_lt hn (by norm_num)⟩

private lemma inverse_bound_from_witness {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
    1 ≤ ‖A⁻¹‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ := by
  have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A⁻¹).le_opNorm
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x)
  have he : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A⁻¹
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), map_one]
    rfl
  rw [he, hx, Matrix.l2_opNorm_toEuclideanCLM] at h
  exact h

private lemma complexMatrix_unitary {n : ℕ} (U : Orth n) :
    complexMatrix U.val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have he : star (complexMatrix U.val) = (complexMatrix U.val)ᵀ := by
    ext i j
    simp [complexMatrix]
  rw [he]
  exact complexMatrix_orthogonal U

private lemma inverseProduct_norm {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (U : Orth n) :
    ‖inverseProduct D U‖ = ‖(D + complexMatrix U.val)⁻¹‖ :=
  CStarRing.norm_mem_unitary_mul _ (complexMatrix_unitary U)

private lemma symmetric_entry_large_diagonal {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ)
    (hE : Eᵀ = E) (i j : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (hminor : ‖E i i * E j j - E i j * E j i‖ ≤ b) :
    ‖E i j‖ ≤ 2 * (max ‖E i i‖ ‖E j j‖ + b + 1) := by
  have hs : E j i = E i j := congrFun (congrFun hE i) j
  rw [hs] at hminor
  have hm : ‖E i j‖ ^ 2 ≤ ‖E i i‖ * ‖E j j‖ + b := by
    have h := norm_sub_le (E i i * E j j) (E i i * E j j - E i j * E j i)
    rw [sub_sub_cancel] at h
    rw [hs, norm_mul, ← pow_two, norm_mul] at h
    linarith
  have h1 : ‖E i i‖ ≤ max ‖E i i‖ ‖E j j‖ := le_max_left _ _
  have h2 : ‖E j j‖ ≤ max ‖E i i‖ ‖E j j‖ := le_max_right _ _
  have h0 : 0 ≤ max ‖E i i‖ ‖E j j‖ := (norm_nonneg _).trans h1
  have hp := mul_le_mul h1 h2 (norm_nonneg _) h0
  have hn := norm_nonneg (E i j)
  nlinarith [sq_nonneg b, mul_nonneg h0 hb]

private lemma controlled_defect_entries {n : ℕ} (hn : 1 ≤ n)
    (C M : Matrix (Fin n) (Fin n) ℂ) (hMC : M * C = 1)
    {L k a : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k) (ha : 0 < a)
    (hM : ∀ i j, ‖M i j‖ ≤ k) (hsk : ∀ i j, ‖C i j - C j i‖ ≤ L)
    (hpm : ∀ p i j, ‖pivotMinor (symmetricShift C) p i j‖ ≤ 3 * (L + 1) ^ 2)
    (p : Fin n) (hp : a ≤ ‖symmetricShift C p p‖) :
    ∀ i j, ‖inverseDefect M i j‖ ≤
      20 * ((n : ℝ) + 2) ^ 2 * k ^ 2 * (L + 1) ^ 2 / a := by
  have hh := inverse_symmetricShift_entry_bound C M hMC (by linarith) hk hM hsk
  intro i j
  have h := pivot_contraction_bound (symmetricShift C) M (symmetricShift_symm C)
    (by linarith : 0 ≤ k) (by positivity : 0 ≤ 3 * (L + 1) ^ 2)
    (by positivity : 0 ≤ ((n : ℝ) + 2) * k * (L + 1)) hM hh p (hpm p) i j
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : (((n : ℝ) + 2) * k * (L + 1)) ^ 2 + (n : ℝ) ^ 2 * k ^ 2 * (3 * (L + 1) ^ 2) ≤
      10 * ((n : ℝ) + 2) ^ 2 * k ^ 2 * (L + 1) ^ 2 := by
    have hnn : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hnn (by positivity : 0 ≤ k ^ 2 * (L + 1) ^ 2)]
  have hbound : ‖(M * symmetricShift C * Mᵀ) i j‖ ≤
      10 * ((n : ℝ) + 2) ^ 2 * k ^ 2 * (L + 1) ^ 2 / a := by
    apply (le_div_iff₀ ha).mpr
    have hh' := mul_le_mul_of_nonneg_right hp (norm_nonneg ((M * symmetricShift C * Mᵀ) i j))
    nlinarith
  rw [inverseDefect_identity C M hMC]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (10 * ((n : ℝ) + 2) ^ 2 * k ^ 2 * (L + 1) ^ 2 / a) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

private def goodPlaneControls {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (L : ℝ) : Prop :=
  (∀ i j, i ≠ j →
    ‖rotationAlpha (planeCompression (coordinatePlane i j) C)‖ ≤ L ∧
    ‖rotationBeta (planeCompression (coordinatePlane i j) C)‖ ≤ L) ∧
  (∀ a i j, a ≠ i → a ≠ j → i ≠ j →
    ‖rotationAlpha (planeCompression (mixedPlane a i j) C)‖ ≤ L ∧
    ‖rotationBeta (planeCompression (mixedPlane a i j) C)‖ ≤ L)

private lemma diagonal_inverse_center {n : ℕ} (d : Fin n → ℂ) (U : Orth n)
    (hA : perturbationDet (Matrix.diagonal d) U ≠ 0) :
    (1 + Matrix.diagonal d * (complexMatrix U.val)ᵀ) * inverseProduct (Matrix.diagonal d) U = 1 := by
  dsimp [inverseProduct]
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    complexMatrix_orthogonal, Matrix.mul_one, add_comm]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)

private lemma diagonal_center_defect {n : ℕ} (d : Fin n → ℂ) (U : Orth n) :
    inverseDefect (1 + Matrix.diagonal d * (complexMatrix U.val)ᵀ) =
      Matrix.diagonal (fun i => d i ^ 2) - 1 := by
  dsimp [inverseDefect]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (complexMatrix U.val)ᵀ,
    complexMatrix_orthogonal, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  have hsq : Matrix.diagonal (fun i => d i * d i) = Matrix.diagonal (fun i => d i ^ 2) := by
    congr 1; funext i; simp [pow_two]
  rw [hsq]
  abel

private lemma diagonal_center_entry_bound {n : ℕ} (d : Fin n → ℂ) (U : Orth n)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i, ‖d i‖ ≤ K) :
    ∀ i j, ‖(1 + Matrix.diagonal d * (complexMatrix U.val)ᵀ) i j‖ ≤ K + 1 := by
  intro i j
  have hu : ‖complexMatrix U.val j i‖ ≤ 1 := by
    simpa [complexMatrix] using entry_norm_bound_of_unitary U.property j i
  have hI : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hmul : ‖d i * complexMatrix U.val j i‖ ≤ K := by
    rw [norm_mul]
    simpa using mul_le_mul (hd i) hu (norm_nonneg _) hK
  exact (norm_add_le _ _).trans (by linarith)

private lemma square_gap_from_one {n : ℕ} (d : Fin n → ℂ) {δ : ℝ}
    (h : ∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖) : ∃ i, δ / 2 ≤ ‖d i ^ 2 - 1‖ := by
  obtain ⟨i, j, h⟩ := h
  have hb := norm_sub_le_norm_sub_add_norm_sub (d i ^ 2) 1 (d j ^ 2)
  rw [norm_sub_rev 1] at hb
  by_cases hi : δ / 2 ≤ ‖d i ^ 2 - 1‖
  · exact ⟨i, hi⟩
  · exact ⟨j, by linarith⟩

private lemma inverse_bound_arithmetic (N K L δ : ℝ) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hL : 1 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    N ^ 2 * (2 * (40 * (N + 2) ^ 2 * (K + 1) ^ 2 * (L + 1) ^ 2 / δ +
      3 * (L + 1) ^ 2 + 1) + L + 1) ≤
      1000 * (N + 2) ^ 4 * (K + 1) ^ 2 * (L + 1) ^ 2 / δ := by
  let A := (N + 2) ^ 2 * (K + 1) ^ 2 * (L + 1) ^ 2
  have hN2 : 1 ≤ (N + 2) ^ 2 := by nlinarith
  have hK2 : 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hL2 : 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hfactor : 1 ≤ (N + 2) ^ 2 * (K + 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (N + 2) ^ 2 - 1)
      (by linarith : 0 ≤ (K + 1) ^ 2 - 1)]
  have hbase : (L + 1) ^ 2 ≤ A := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_right hfactor (sq_nonneg (L + 1))]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hadiv : A ≤ A / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hsq : (L + 1) ^ 2 ≤ A / δ := hbase.trans hadiv
  have hone : 1 ≤ A / δ := hL2.trans hsq
  have hlin : L + 1 ≤ A / δ := (by nlinarith : L + 1 ≤ (L + 1) ^ 2).trans hsq
  have hb : 2 * (40 * A / δ + 3 * (L + 1) ^ 2 + 1) + L + 1 ≤ 100 * (A / δ) := by
    rw [mul_div_assoc]
    linarith
  have hN' : N ^ 2 ≤ (N + 2) ^ 2 := by nlinarith
  have hpos : 0 ≤ A / δ := div_nonneg hA hδ.le
  calc
    _ = N ^ 2 * (2 * (40 * A / δ + 3 * (L + 1) ^ 2 + 1) + L + 1) := by dsimp [A]; ring
    _ ≤ N ^ 2 * (100 * (A / δ)) := mul_le_mul_of_nonneg_left hb (sq_nonneg N)
    _ ≤ (N + 2) ^ 2 * (100 * (A / δ)) := mul_le_mul_of_nonneg_right hN' (by positivity)
    _ ≤ (N + 2) ^ 2 * (1000 * (A / δ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    _ = _ := by dsimp [A]; ring

private lemma controlled_inverse_bound {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℂ)
    (U : Orth n) {K δ L : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 1 ≤ L) (hd : ∀ i, ‖d i‖ ≤ K)
    (hgap : ∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖)
    (hA : perturbationDet (Matrix.diagonal d) U ≠ 0)
    (hcontrols : goodPlaneControls (inverseProduct (Matrix.diagonal d) U) L) :
    ‖(Matrix.diagonal d + complexMatrix U.val)⁻¹‖ ≤
      1000 * ((n : ℝ) + 2) ^ 4 * (K + 1) ^ 2 * (L + 1) ^ 2 / δ := by
  let C := inverseProduct (Matrix.diagonal d) U
  let M := 1 + Matrix.diagonal d * (complexMatrix U.val)ᵀ
  let E := symmetricShift C
  have hMC : M * C = 1 := diagonal_inverse_center d U hA
  have hM : ∀ i j, ‖M i j‖ ≤ K + 1 := diagonal_center_entry_bound d U (by linarith) hd
  have hsk : ∀ i j, ‖C i j - C j i‖ ≤ L :=
    controlled_skew_entries C (by linarith) (fun i j hij => (hcontrols.1 i j hij).2)
  have hpm : ∀ p i j, ‖pivotMinor E p i j‖ ≤ 3 * (L + 1) ^ 2 :=
    controlled_pivotMinors C hL hcontrols.1 hcontrols.2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let H := 40 * ((n : ℝ) + 2) ^ 2 * (K + 1) ^ 2 * (L + 1) ^ 2 / δ
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hdiag : ∀ p, ‖E p p‖ ≤ H := by
    intro p
    by_cases hz : ‖E p p‖ = 0
    · rw [hz]; exact hH
    have hp : 0 < ‖E p p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    obtain ⟨i, hi⟩ := square_gap_from_one d hgap
    have hh := controlled_defect_entries (by omega : 1 ≤ n) C M hMC hL (by linarith)
      hp hM hsk hpm p le_rfl i i
    rw [diagonal_center_defect] at hh
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hh
    have hmul := (le_div_iff₀ hp).mp (hi.trans hh)
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have he : Eᵀ = E := symmetricShift_symm C
  have hE : ∀ i j, ‖E i j‖ ≤ 2 * (H + 3 * (L + 1) ^ 2 + 1) := by
    intro i j
    have hminor : ‖E i i * E j j - E i j * E j i‖ ≤ 3 * (L + 1) ^ 2 := by
      have h := hpm i j j
      have hs : E j i = E i j := congrFun (congrFun he i) j
      simpa only [pivotMinor, hs] using h
    exact (symmetric_entry_large_diagonal E he i j (by positivity) hminor).trans
      (by have hh := max_le (hdiag i) (hdiag j); linarith)
  have hC : ∀ i j, ‖C i j‖ ≤ 2 * (H + 3 * (L + 1) ^ 2 + 1) + L + 1 := by
    intro i j
    have hw := skewHalf_entry_bound C (by linarith) hsk i j
    have hI : ‖((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j‖ ≤ 1 := by
      by_cases h : i = j
      · simp [Matrix.smul_apply, h]
        norm_num
      · simp [Matrix.smul_apply, h]
    have hh := congrFun (congrFun (shifted_decomposition C) i) j
    rw [hh]
    have htri := (norm_add_le ((E + skewHalf C) i j) (((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j)).trans
      (add_le_add (norm_add_le (E i j) (skewHalf C i j)) le_rfl)
    exact htri.trans (by linarith [hE i j])
  have hop := matrix_opnorm_entry_bound C (by positivity) hC
  rw [← inverseProduct_norm (Matrix.diagonal d) U]
  apply hop.trans
  dsimp [H]
  exact inverse_bound_arithmetic n K L δ hn' hK hL hδ hδ1.le

private def pairBad {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (L : ℝ)
    (p : Fin n × Fin n) : Set (Orth n) :=
  {U | p.1 ≠ p.2 ∧
    (L < ‖perturbationAlpha D (coordinatePlane p.1 p.2) U‖ ∨
     L < ‖perturbationBeta D (coordinatePlane p.1 p.2) U‖)}

private def tripleBad {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (L : ℝ)
    (p : Fin n × Fin n × Fin n) : Set (Orth n) :=
  {U | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
    (L < ‖perturbationAlpha D (mixedPlane p.1 p.2.1 p.2.2) U‖ ∨
     L < ‖perturbationBeta D (mixedPlane p.1 p.2.1 p.2.2) U‖)}

private lemma controls_failure_subset {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (L : ℝ) :
    {U | ¬goodPlaneControls (inverseProduct D U) L} ⊆
      (⋃ p : Fin n × Fin n, pairBad D L p) ∪
      (⋃ p : Fin n × Fin n × Fin n, tripleBad D L p) := by
  intro U hU
  by_contra h
  have hp : ∀ i j, U ∉ pairBad D L (i, j) := by
    intro i j hh
    exact h (Or.inl (mem_iUnion.mpr ⟨(i, j), hh⟩))
  have ht : ∀ a i j, U ∉ tripleBad D L (a, i, j) := by
    intro a i j hh
    exact h (Or.inr (mem_iUnion.mpr ⟨(a, i, j), hh⟩))
  apply hU
  constructor
  · intro i j hij
    have hh : ¬ (L < ‖perturbationAlpha D (coordinatePlane i j) U‖ ∨
        L < ‖perturbationBeta D (coordinatePlane i j) U‖) := fun h => hp i j ⟨hij, h⟩
    exact ⟨le_of_not_gt (fun h => hh (.inl h)), le_of_not_gt (fun h => hh (.inr h))⟩
  · intro a i j hai haj hij
    have hh : ¬ (L < ‖perturbationAlpha D (mixedPlane a i j) U‖ ∨
        L < ‖perturbationBeta D (mixedPlane a i j) U‖) := fun h => ht a i j ⟨hai, haj, hij, h⟩
    exact ⟨le_of_not_gt (fun h => hh (.inl h)), le_of_not_gt (fun h => hh (.inr h))⟩

private lemma controls_failure_probability {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (μ : Measure (Orth n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    μ {U | ¬goodPlaneControls (inverseProduct D U) (10000 / ρ ^ 4)} ≤
      ENNReal.ofReal (8 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * ρ) := by
  let L := 10000 / ρ ^ 4
  have hp (p : Fin n × Fin n) : μ (pairBad D L p) ≤ ENNReal.ofReal (8 * ρ) := by
    by_cases hij : p.1 = p.2
    · have he : pairBad D L p = ∅ := by ext U; simp [pairBad, hij]
      rw [he, measure_empty]; exact bot_le
    · exact (measure_mono (s := pairBad D L p) (fun _ h => h.2)).trans (plane_coefficient_tail D μ
        (coordinatePlane p.1 p.2) (coordinatePlane_orthonormal p.1 p.2 hij) ρ hρ hρ1)
  have ht (p : Fin n × Fin n × Fin n) : μ (tripleBad D L p) ≤ ENNReal.ofReal (8 * ρ) := by
    by_cases h : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
    · exact (measure_mono (s := tripleBad D L p) (fun _ hh => hh.2.2.2)).trans (plane_coefficient_tail D μ
        (mixedPlane p.1 p.2.1 p.2.2)
        (mixedPlane_orthonormal p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2) ρ hρ hρ1)
    · have he : tripleBad D L p = ∅ := by
        ext U
        simp only [tripleBad, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1⟩
      rw [he, measure_empty]; exact bot_le
  calc
    _ ≤ μ ((⋃ p : Fin n × Fin n, pairBad D L p) ∪
        (⋃ p : Fin n × Fin n × Fin n, tripleBad D L p)) :=
      measure_mono (controls_failure_subset D L)
    _ ≤ μ (⋃ p : Fin n × Fin n, pairBad D L p) +
        μ (⋃ p : Fin n × Fin n × Fin n, tripleBad D L p) := measure_union_le _ _
    _ ≤ Fintype.card (Fin n × Fin n) * ENNReal.ofReal (8 * ρ) +
        Fintype.card (Fin n × Fin n × Fin n) * ENNReal.ofReal (8 * ρ) :=
      add_le_add (bound_finite_union μ _ _ hp) (bound_finite_union μ _ _ ht)
    _ = _ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      rw [← ENNReal.ofReal_natCast n]
      simp only [← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg n)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) * (n * n))]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private lemma parameterized_witness_bound {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℂ)
    (μ : Measure (Orth n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {K δ ρ t : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ i, ‖d i‖ ≤ K) (hgap : ∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖)
    (hreg : ∀ᵐ U : Orth n ∂μ, perturbationDet (Matrix.diagonal d) U ≠ 0)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t)
    (hsmall : t * (1000 * ((n : ℝ) + 2) ^ 4 * (K + 1) ^ 2 *
      (10000 / ρ ^ 4 + 1) ^ 2 / δ) < 1) :
    μ {U | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Matrix.diagonal d + complexMatrix U.val) x‖ ≤ t} ≤
      ENNReal.ofReal (8 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * ρ) := by
  let D := Matrix.diagonal d
  let L := 10000 / ρ ^ 4
  have hL : 1 ≤ L := by
    have h4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ.le hρ1
    apply (le_div_iff₀ (pow_pos hρ 4)).mpr
    nlinarith
  have hsubset : {U | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (D + complexMatrix U.val) x‖ ≤ t} ⊆
      {U | ¬goodPlaneControls (inverseProduct D U) L} ∪ {U | perturbationDet D U = 0} := by
    rintro U ⟨x, hx, hAx⟩
    by_cases hz : perturbationDet D U = 0
    · exact Or.inr hz
    apply Or.inl
    intro hg
    have hbound := controlled_inverse_bound hn d U hK hδ hδ1 hL hd hgap hz hg
    have hw := inverse_bound_from_witness (D + complexMatrix U.val) hz x hx
    have ht' := mul_le_mul_of_nonneg_left hAx (norm_nonneg (D + complexMatrix U.val)⁻¹)
    have hbound' := mul_le_mul_of_nonneg_right hbound ht
    have hfinal : 1 ≤ t * (1000 * ((n : ℝ) + 2) ^ 4 * (K + 1) ^ 2 * (L + 1) ^ 2 / δ) := by
      nlinarith
    exact (not_lt_of_ge hfinal) hsmall
  have hnull : μ {U | perturbationDet D U = 0} = 0 := by
    simpa only [not_not] using (ae_iff.mp hreg)
  calc
    _ ≤ μ ({U | ¬goodPlaneControls (inverseProduct D U) L} ∪ {U | perturbationDet D U = 0}) :=
      measure_mono hsubset
    _ ≤ μ {U | ¬goodPlaneControls (inverseProduct D U) L} + μ {U | perturbationDet D U = 0} :=
      measure_union_le _ _
    _ ≤ _ := by rw [hnull, add_zero]; exact controls_failure_probability D μ ρ hρ hρ1

private lemma diagonal_shift {n : ℕ} (d : Fin n → ℂ) (x : ℝ) :
    Matrix.diagonal (fun i => d i + (x : ℂ)) =
      Matrix.diagonal d + (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_add]

private lemma shifted_vector_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (A + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x‖ + |ε| := by
  rw [map_add, map_smul, map_one, _root_.add_apply, _root_.smul_apply]
  change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x + (ε : ℂ) • x‖ ≤ _
  apply (norm_add_le _ _).trans
  simp [norm_smul, hx]

private lemma parameterized_full_bound {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℂ)
    (μ : Measure (Orth n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {K δ ρ t : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ i, ‖d i‖ ≤ K) (hgap : ∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 < t)
    (hsmall : (2 * t) * (1000 * ((n : ℝ) + 2) ^ 4 * (K + 2) ^ 2 *
      (10000 / ρ ^ 4 + 1) ^ 2 / (δ / 2)) < 1) :
    μ {U | leastSingular (Matrix.diagonal d + complexMatrix U.val) ≤ t} ≤
      ENNReal.ofReal (8 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * ρ) := by
  let ε := min t (min 1 (δ / (8 * K)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨x, hx, hxε, hreg⟩ := small_scalar_regularization (Matrix.diagonal d) μ ε hε
  have hxt : x < t := hxε.trans_le (min_le_left _ _)
  have hx1 : x < 1 := hxε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxd : x ≤ δ / (8 * K) :=
    hxε.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let d' : Fin n → ℂ := fun i => d i + (x : ℂ)
  have hd' : ∀ i, ‖d' i‖ ≤ K + 1 := by
    intro i
    have hh := norm_add_le (d i) (x : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at hh
    exact hh.trans (by linarith [hd i])
  have hgap' : ∃ i j, δ / 2 ≤ ‖d' i ^ 2 - d' j ^ 2‖ :=
    square_gap_under_shift d hK hδ hd hgap hx.le hxd
  have hreg' : ∀ᵐ U : Orth n ∂μ, perturbationDet (Matrix.diagonal d') U ≠ 0 := by
    simpa only [d', diagonal_shift, perturbationDet] using hreg
  have hsubset : {U : Orth n | leastSingular (Matrix.diagonal d + complexMatrix U.val) ≤ t} ⊆
      {U : Orth n | ∃ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 ∧
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (Matrix.diagonal d' + complexMatrix U.val) v‖ ≤ 2 * t} := by
    intro U hU
    change leastSingular (Matrix.diagonal d + complexMatrix U.val) ≤ t at hU
    obtain ⟨v, hv, hav⟩ := leastSingular_witness (by omega) (Matrix.diagonal d + complexMatrix U.val)
    refine ⟨v, hv, ?_⟩
    have hh := shifted_vector_bound (Matrix.diagonal d + complexMatrix U.val) x v hv
    rw [hav, abs_of_pos hx] at hh
    rw [diagonal_shift, add_right_comm]
    exact hh.trans (by linarith)
  apply (measure_mono hsubset).trans
  apply parameterized_witness_bound hn d' μ (by linarith) (by positivity)
    (by linarith) hd' hgap' hreg' hρ hρ1 (by positivity)
  convert hsmall using 1
  ring

private lemma choose_tail_scale (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 16 = t ∧ ρ = t ^ (1 / 16 : ℝ) := by
  refine ⟨t ^ (1 / 16 : ℝ), Real.rpow_pos_of_pos ht _, ?_, rfl⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num

private lemma scale_arithmetic (N K δ ρ : ℝ) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hρ : 0 < ρ)
    (hscale : ρ * (K * N / δ) ^ 100 < 1) :
    ρ ≤ 1 ∧
    (2 * ρ ^ 16) * (1000 * (N + 2) ^ 4 * (K + 2) ^ 2 *
      (10000 / ρ ^ 4 + 1) ^ 2 / (δ / 2)) < 1 := by
  let B := K * N / δ
  have hB : 2 ≤ B := by
    apply (le_div_iff₀ hδ).mpr
    have hn : 2 ≤ K * N := by nlinarith
    nlinarith
  have hB1 : 1 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hpow : 1 ≤ B ^ 100 := one_le_pow₀ hB1
  have hρ1 : ρ < 1 := by nlinarith [mul_le_mul_of_nonneg_left hpow hρ.le]
  refine ⟨hρ1.le, ?_⟩
  have hNle : N ≤ B := by
    apply (le_div_iff₀ hδ).mpr
    have h := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ N)
    nlinarith
  have hKle : K ≤ B := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hN (by linarith : 0 ≤ K)]
  have hδinv : 1 / δ ≤ B := by
    apply (div_le_div_iff_of_pos_right hδ).mpr
    nlinarith
  have hρ4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have he : (2 * ρ ^ 16) * (1000 * (N + 2) ^ 4 * (K + 2) ^ 2 *
      (10000 / ρ ^ 4 + 1) ^ 2 / (δ / 2)) =
      4000 * (N + 2) ^ 4 * (K + 2) ^ 2 * (10000 + ρ ^ 4) ^ 2 * ρ ^ 8 / δ := by
    field_simp
    ring
  rw [he]
  have hNa : N + 2 ≤ 2 * B := by linarith
  have hKa : K + 2 ≤ 2 * B := by linarith
  have htop : (10000 + ρ ^ 4) ^ 2 ≤ (10001 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hρ8 : ρ ^ 8 ≤ ρ := by
    exact (pow_le_pow_of_le_one hρ.le hρ1.le (by norm_num : 1 ≤ 8)).trans_eq (pow_one ρ)
  have hcoeff : 4000 * (N + 2) ^ 4 * (K + 2) ^ 2 * (10000 + ρ ^ 4) ^ 2 / δ ≤ B ^ 100 := by
    have hn4 := pow_le_pow_left₀ (by linarith : 0 ≤ N + 2) hNa 4
    have hk2 := pow_le_pow_left₀ (by linarith : 0 ≤ K + 2) hKa 2
    have hc1 : 4000 * (N + 2) ^ 4 * (K + 2) ^ 2 * (10000 + ρ ^ 4) ^ 2 / δ ≤
        (4000 * 16 * 4 * 10001 ^ 2) * B ^ 7 := by
      calc
        _ = 4000 * (N + 2) ^ 4 * (K + 2) ^ 2 * (10000 + ρ ^ 4) ^ 2 * (1 / δ) := by ring
        _ ≤ 4000 * (2 * B) ^ 4 * (2 * B) ^ 2 * (10001 : ℝ) ^ 2 * B := by clear hpow hscale; gcongr
        _ = _ := by ring
    have hc2 : (4000 * 16 * 4 * 10001 ^ 2 : ℝ) ≤ B ^ 93 := by
      have hh : (2 : ℝ) ^ 93 ≤ B ^ 93 := pow_le_pow_left₀ (by norm_num) hB 93
      norm_num at hh ⊢
      linarith
    exact hc1.trans (by
      calc
        _ ≤ B ^ 93 * B ^ 7 := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = B ^ 100 := by rw [← pow_add])
  have hmain := mul_le_mul hcoeff hρ8 (by positivity : 0 ≤ ρ ^ 8) (by positivity : 0 ≤ B ^ 100)
  have hh : 4000 * (N + 2) ^ 4 * (K + 2) ^ 2 * (10000 + ρ ^ 4) ^ 2 * ρ ^ 8 / δ ≤
      ρ * B ^ 100 := by
    convert hmain using 1 <;> ring
  linarith

private lemma tail_prefactor_bound (N K δ : ℝ) (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ < 1) : 8 * (N ^ 2 + N ^ 3) ≤ (K * N / δ) ^ 100 := by
  let B := K * N / δ
  have hNB : N ≤ B := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ N)]
  have hB : 2 ≤ B := hN.trans hNB
  have hB1 : 1 ≤ B := by linarith
  have hn2 : N ^ 2 ≤ B ^ 3 :=
    (pow_le_pow_left₀ (by linarith) hNB 2).trans (pow_le_pow_right₀ hB1 (by norm_num))
  have hn3 : N ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by linarith) hNB 3
  have h16 : (16 : ℝ) ≤ B ^ 97 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 97
    norm_num at hh
    linarith
  calc
    _ ≤ 16 * B ^ 3 := by linarith
    _ ≤ B ^ 97 * B ^ 3 := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = _ := by rw [← pow_add]

/-- For some absolute constants `c, C > 0`, the probability that the least singular value of
`diagonal d + U` is at most `t` is bounded by `t ^ c * (K * n / δ) ^ C`. Here `n ≥ 2`,
`U` is sampled from a measure `μ` on the full real orthogonal group with
`μ.IsHaarMeasure` and `IsProbabilityMeasure μ`, and its entries are cast to `ℂ`.
The bound holds for `t > 0`, `1 ≤ K`, `0 < δ < 1`, and `d : Fin n → ℂ` such that
each `‖d i‖ ≤ K` and some `i, j` satisfy `δ ≤ ‖d i ^ 2 - d j ^ 2‖`. The least
singular value is the zero-indexed singular value at `n - 1`. -/
public theorem orthogonal_perturbation_lower_tail :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (d : Fin n → ℂ) (K δ : ℝ),
        1 ≤ K → 0 < δ → δ < 1 →
        (∀ i, ‖d i‖ ≤ K) →
        (∃ i j, δ ≤ ‖d i ^ 2 - d j ^ 2‖) →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)), μ.IsHaarMeasure → IsProbabilityMeasure μ →
      ∀ (t : ℝ), 0 < t →
        (μ {U | (Matrix.toEuclideanLin (Matrix.diagonal d + U.val.map Complex.ofReal)).singularValues
          (n - 1) ≤ t}).toReal ≤
          t ^ c * (K * (n : ℝ) / δ) ^ C := by
  refine ⟨1 / 16, 100, by norm_num, by norm_num, ?_⟩
  intro n hn d K δ hK hδ hδ1 hd hgap μ hμ hprob t ht
  let _ := hμ
  let _ := hprob
  obtain ⟨ρ, hρ, hρt, hρeq⟩ := choose_tail_scale t ht
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : (K * (n : ℝ) / δ) ^ (100 : ℝ) = (K * (n : ℝ) / δ) ^ (100 : ℕ) :=
    Real.rpow_natCast _ 100
  rw [hC, ← hρeq]
  by_cases htrivial : 1 ≤ ρ * (K * (n : ℝ) / δ) ^ (100 : ℕ)
  · exact measureReal_le_one.trans htrivial
  have hsmall := scale_arithmetic (n : ℝ) K δ ρ hn' hK hδ hδ1 hρ (not_le.mp htrivial)
  have hp := parameterized_full_bound hn d μ hK hδ hδ1 hd hgap hρ hsmall.1 ht
    (by simpa only [hρt] using hsmall.2)
  have hpr : (μ {U | leastSingular (Matrix.diagonal d + complexMatrix U.val) ≤ t}).toReal ≤
      8 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * ρ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hp
  exact hpr.trans (by
    have hh := mul_le_mul_of_nonneg_right (tail_prefactor_bound n K δ hn' hK hδ hδ1) hρ.le
    simpa only [mul_comm] using hh)

end Matrix
