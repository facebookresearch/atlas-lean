/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Basic

/-!
# Reduction of positive definite integral ternary forms

Every positive definite integral ternary form, given by a symmetric matrix `G ∈ M₃(ℤ)`, is
`GL₃(ℤ)`-equivalent to a form `H = Uᵀ G U` whose entries satisfy explicit bounds in terms of
`d = det G` (`exists_isReduced`). Writing `a = H₀₀` and
`f = (a H_{ij} - H_{0i} H_{0j})_{1 ≤ i, j ≤ 2}` for the binary form left after completing the
square (`schur H`), the bounds are
`0 < a`, `|2 H₀₁| ≤ a`, `|2 H₀₂| ≤ a`, `a ≤ H₁₁`, `a ≤ H₂₂`, `0 < f₁₁`, `|2 f₁₂| ≤ f₁₁ ≤ f₂₂`,
`3 f₁₁² ≤ 4 a d` and `27 a³ ≤ 64 d`, together with `f₁₁ f₂₂ - f₁₂² = a d`. In particular, for
fixed `d` only finitely many `H` occur, which makes class-number computations for a given
determinant a finite check.

The proof is Hermite's: `a` is the least value `(Uᵀ G U)₀₀` over `U ∈ GL₃(ℤ)`; the binary form
`f` is reduced in the same way over `GL₂(ℤ)` acting on the last two basis vectors, and the last
two basis vectors are then translated by multiples of the first. The bound `27 a³ ≤ 64 d` is
Hermite's inequality `a³ ≤ (4/3)³ d` in dimension three.

## References

* C. Hermite, *Extraits de lettres de M. Ch. Hermite à M. Jacobi sur différents objets de la
  théorie des nombres*, J. Reine Angew. Math. 40 (1850), 261–315.
* J. W. S. Cassels, *Rational Quadratic Forms*, Academic Press, 1978, Chapter 12, Section 1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- The binary form left after completing the square on the first variable: the entries
`H₀₀ H_{i+1, j+1} - H_{0, i+1} H_{0, j+1}`. For symmetric `H`,
`H₀₀ · qform H (x₀, x₁, x₂) = (H₀₀ x₀ + H₀₁ x₁ + H₀₂ x₂)² + qform (schur H) (x₁, x₂)`. -/
def schur (H : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => H 0 0 * H i.succ j.succ - H 0 i.succ * H 0 j.succ

/-- The reduction conditions on a ternary form `H` of determinant `d`. -/
structure IsReduced (H : Matrix (Fin 3) (Fin 3) ℤ) (d : ℤ) : Prop where
  pos : 0 < H 0 0
  abs_two_mul_01 : |2 * H 0 1| ≤ H 0 0
  abs_two_mul_02 : |2 * H 0 2| ≤ H 0 0
  le_11 : H 0 0 ≤ H 1 1
  le_22 : H 0 0 ≤ H 2 2
  schur_pos : 0 < schur H 0 0
  abs_two_mul_schur : |2 * schur H 0 1| ≤ schur H 0 0
  schur_le : schur H 0 0 ≤ schur H 1 1
  schur_det : schur H 0 0 * schur H 1 1 - schur H 0 1 ^ 2 = H 0 0 * d
  schur_sq_le : 3 * schur H 0 0 ^ 2 ≤ 4 * H 0 0 * d
  cube_le : 27 * H 0 0 ^ 3 ≤ 64 * d

section Moves

/-- The matrix acting by `W` on the last two coordinates. -/
def blockOne (W : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, W 0 0, W 0 1; 0, W 1 0, W 1 1]

/-- The matrix adding `t₁` (resp. `t₂`) times the first basis vector to the second (resp.
third). -/
def translate3 (t₁ t₂ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, t₁, t₂; 0, 1, 0; 0, 0, 1]

/-- The binary matrix adding `t` times the first basis vector to the second. -/
def translate2 (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, t; 0, 1]

/-- The permutation matrix exchanging the first two coordinates. -/
def swap01 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The permutation matrix exchanging the first and the last coordinate. -/
def swap02 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The binary permutation matrix. -/
def swap2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem det_blockOne (W : Matrix (Fin 2) (Fin 2) ℤ) : (blockOne W).det = W.det := by
  simp [blockOne, det_fin_three, det_fin_two]

theorem det_translate3 (t₁ t₂ : ℤ) : (translate3 t₁ t₂).det = 1 := by
  simp [translate3, det_fin_three]

theorem det_translate2 (t : ℤ) : (translate2 t).det = 1 := by
  simp [translate2, det_fin_two]

theorem det_swap01 : swap01.det = -1 := by
  simp [swap01, det_fin_three]

theorem det_swap02 : swap02.det = -1 := by
  simp [swap02, det_fin_three]

theorem det_swap2 : swap2.det = -1 := by
  simp [swap2, det_fin_two]

theorem blockOne_congr_00 (H : Matrix (Fin 3) (Fin 3) ℤ) (W : Matrix (Fin 2) (Fin 2) ℤ) :
    ((blockOne W)ᵀ * H * blockOne W) 0 0 = H 0 0 := by
  simp only [blockOne, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp

theorem schur_blockOne (H : Matrix (Fin 3) (Fin 3) ℤ) (W : Matrix (Fin 2) (Fin 2) ℤ) :
    schur ((blockOne W)ᵀ * H * blockOne W) = Wᵀ * schur H * W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [schur, blockOne, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.transpose_apply,
      of_apply] <;> simp <;> ring

theorem translate3_congr_00 (H : Matrix (Fin 3) (Fin 3) ℤ) (t₁ t₂ : ℤ) :
    ((translate3 t₁ t₂)ᵀ * H * translate3 t₁ t₂) 0 0 = H 0 0 := by
  simp only [translate3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp

theorem translate3_congr_01 (H : Matrix (Fin 3) (Fin 3) ℤ) (t₁ t₂ : ℤ) :
    ((translate3 t₁ t₂)ᵀ * H * translate3 t₁ t₂) 0 1 = H 0 1 + t₁ * H 0 0 := by
  simp only [translate3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp; ring

theorem translate3_congr_02 (H : Matrix (Fin 3) (Fin 3) ℤ) (t₁ t₂ : ℤ) :
    ((translate3 t₁ t₂)ᵀ * H * translate3 t₁ t₂) 0 2 = H 0 2 + t₂ * H 0 0 := by
  simp only [translate3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp; ring

theorem schur_translate3 {H : Matrix (Fin 3) (Fin 3) ℤ} (hH : H.IsSymm) (t₁ t₂ : ℤ) :
    schur ((translate3 t₁ t₂)ᵀ * H * translate3 t₁ t₂) = schur H := by
  have h10 : H 1 0 = H 0 1 := hH.apply 0 1
  have h20 : H 2 0 = H 0 2 := hH.apply 0 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [schur, translate3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      of_apply] <;>
    simp [h10, h20] <;> ring

theorem swap01_congr_00 (H : Matrix (Fin 3) (Fin 3) ℤ) :
    (swap01ᵀ * H * swap01) 0 0 = H 1 1 := by
  simp only [swap01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp

theorem swap02_congr_00 (H : Matrix (Fin 3) (Fin 3) ℤ) :
    (swap02ᵀ * H * swap02) 0 0 = H 2 2 := by
  simp only [swap02, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp

theorem swap2_congr_00 (S : Matrix (Fin 2) (Fin 2) ℤ) :
    (swap2ᵀ * S * swap2) 0 0 = S 1 1 := by
  simp only [swap2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp

theorem translate2_congr_00 (S : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    ((translate2 t)ᵀ * S * translate2 t) 0 0 = S 0 0 := by
  simp only [translate2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp

theorem translate2_congr_01 (S : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    ((translate2 t)ᵀ * S * translate2 t) 0 1 = S 0 1 + t * S 0 0 := by
  simp only [translate2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp; ring

end Moves

theorem det_schur {H : Matrix (Fin 3) (Fin 3) ℤ} (hH : H.IsSymm) :
    (schur H).det = H 0 0 * H.det := by
  have h10 : H 1 0 = H 0 1 := hH.apply 0 1
  have h20 : H 2 0 = H 0 2 := hH.apply 0 2
  have h21 : H 2 1 = H 1 2 := hH.apply 1 2
  simp [schur, det_fin_two, det_fin_three, h10, h20, h21]
  ring

theorem isSymm_congr {H : Matrix (Fin 3) (Fin 3) ℤ} (hH : H.IsSymm)
    (U : Matrix (Fin 3) (Fin 3) ℤ) : (Uᵀ * H * U).IsSymm := by
  simp [Matrix.IsSymm, transpose_mul, hH.eq, Matrix.mul_assoc]

theorem mulVec_ne_zero_of_isUnit_det {k : ℕ} {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsUnit U.det) {x : Fin k → ℤ} (hx : x ≠ 0) : U *ᵥ x ≠ 0 := by
  intro h
  apply hx
  have := congrArg (U⁻¹ *ᵥ ·) h
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

/-- A congruent form of a positive definite form is positive definite. -/
theorem pos_congr {k : ℕ} {G : Matrix (Fin k) (Fin k) ℤ}
    (hpos : ∀ x : Fin k → ℤ, x ≠ 0 → 0 < qform G x) {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsUnit U.det) : ∀ x : Fin k → ℤ, x ≠ 0 → 0 < qform (Uᵀ * G * U) x := by
  intro x hx
  rw [← qform_mulVec]
  exact hpos _ (mulVec_ne_zero_of_isUnit_det hU hx)

theorem pos_diag {k : ℕ} {G : Matrix (Fin k) (Fin k) ℤ}
    (hpos : ∀ x : Fin k → ℤ, x ≠ 0 → 0 < qform G x) (i : Fin k) : 0 < G i i := by
  have h := hpos (Pi.single i 1) (by simp)
  rwa [qform_single] at h

/-- The binary form left after completing the square is positive definite. -/
theorem pos_schur {H : Matrix (Fin 3) (Fin 3) ℤ} (hH : H.IsSymm)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qform H x) :
    ∀ w : Fin 2 → ℤ, w ≠ 0 → 0 < qform (schur H) w := by
  intro w hw
  have ha := pos_diag hpos 0
  have h10 : H 1 0 = H 0 1 := hH.apply 0 1
  have h20 : H 2 0 = H 0 2 := hH.apply 0 2
  have h21 : H 2 1 = H 1 2 := hH.apply 1 2
  set v : Fin 3 → ℤ := ![-(H 0 1 * w 0 + H 0 2 * w 1), H 0 0 * w 0, H 0 0 * w 1] with hv
  have hv0 : v ≠ 0 := by
    intro h
    apply hw
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [hv, Fin.isValue, neg_add_rev, cons_val_one, cons_val_zero, Pi.zero_apply,
      mul_eq_zero, ha.ne', false_or, cons_val] at h1 h2
    ext i
    fin_cases i
    exacts [h1, h2]
  have key : qform H v = H 0 0 * qform (schur H) w := by
    rw [qform_three]
    simp only [qform_apply, Fin.sum_univ_two, schur, hv, Matrix.of_apply]
    simp [h10, h20, h21]
    ring
  have := hpos v hv0
  rw [key] at this
  exact pos_of_mul_pos_right this ha.le

/-- For `0 < a`, some `u + t a` has `|2 (u + t a)| ≤ a`. -/
theorem exists_abs_two_mul_add_le (u a : ℤ) (ha : 0 < a) : ∃ t : ℤ, |2 * (u + t * a)| ≤ a := by
  refine ⟨-((2 * u + a) / (2 * a)), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * u + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * u + a) (by omega : 2 * a ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * u + a) (by omega : 0 < 2 * a)
  rw [abs_le]
  constructor <;> nlinarith

private theorem exists_min_congr {k : ℕ} (G : Matrix (Fin k) (Fin k) ℤ)
    (hpos : ∀ x : Fin k → ℤ, x ≠ 0 → 0 < qform G x) (i : Fin k) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin k) (Fin k) ℤ, IsUnit V.det → (Uᵀ * G * U) i i ≤ (Vᵀ * G * V) i i := by
  classical
  have hex : ∃ n : ℕ, ∃ U : Matrix (Fin k) (Fin k) ℤ, IsUnit U.det ∧ (Uᵀ * G * U) i i = n :=
    ⟨(G i i).toNat, 1, by simp, by simp [(pos_diag hpos i).le]⟩
  obtain ⟨U, hU, hUn⟩ := Nat.find_spec hex
  refine ⟨U, hU, fun V hV => ?_⟩
  have hVpos : 0 < (Vᵀ * G * V) i i := pos_diag (pos_congr hpos hV) i
  have := Nat.find_min' hex ⟨V, hV, (Int.toNat_of_nonneg hVpos.le).symm⟩
  rw [hUn]
  omega

/-- **Hermite reduction of positive definite integral ternary forms.** Every positive definite
symmetric `G ∈ M₃(ℤ)` is `GL₃(ℤ)`-equivalent to a reduced form of the same determinant. -/
theorem exists_isReduced {G : Matrix (Fin 3) (Fin 3) ℤ} (hG : G.IsSymm)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qform G x) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ IsReduced (Uᵀ * G * U) G.det := by
  -- the least first diagonal entry
  obtain ⟨U₀, hU₀, hmin⟩ := exists_min_congr G hpos 0
  set H₀ := U₀ᵀ * G * U₀ with hH₀
  have hH₀s : H₀.IsSymm := isSymm_congr hG U₀
  have hH₀pos := pos_congr hpos hU₀
  -- the binary form and its least first diagonal entry
  obtain ⟨W₀, hW₀, hmin₂⟩ := exists_min_congr (schur H₀) (pos_schur hH₀s hH₀pos) 0
  set S₁ := W₀ᵀ * schur H₀ * W₀ with hS₁
  have hS₁pos : 0 < S₁ 0 0 := pos_diag (pos_congr (pos_schur hH₀s hH₀pos) hW₀) 0
  obtain ⟨t, ht⟩ := exists_abs_two_mul_add_le (S₁ 0 1) (S₁ 0 0) hS₁pos
  set W₁ := W₀ * translate2 t with hW₁
  have hW₁u : IsUnit W₁.det := by
    rw [hW₁, det_mul, det_translate2, mul_one]; exact hW₀
  have hS₂ : W₁ᵀ * schur H₀ * W₁ = (translate2 t)ᵀ * S₁ * translate2 t := by
    simp [hW₁, hS₁, transpose_mul, Matrix.mul_assoc]
  set H₁ := (blockOne W₁)ᵀ * H₀ * blockOne W₁ with hH₁
  have hH₁s : H₁.IsSymm := isSymm_congr hH₀s _
  have ha : 0 < H₀ 0 0 := pos_diag hH₀pos 0
  have hH₁00 : H₁ 0 0 = H₀ 0 0 := blockOne_congr_00 _ _
  obtain ⟨t₁, ht₁⟩ := exists_abs_two_mul_add_le (H₁ 0 1) (H₀ 0 0) ha
  obtain ⟨t₂, ht₂⟩ := exists_abs_two_mul_add_le (H₁ 0 2) (H₀ 0 0) ha
  set H := (translate3 t₁ t₂)ᵀ * H₁ * translate3 t₁ t₂ with hH
  set U := U₀ * blockOne W₁ * translate3 t₁ t₂ with hU
  have hUu : IsUnit U.det := by
    rw [hU, det_mul, det_mul, det_translate3, det_blockOne, mul_one]
    exact hU₀.mul hW₁u
  have hUH : Uᵀ * G * U = H := by
    simp [hU, hH, hH₁, hH₀, transpose_mul, Matrix.mul_assoc]
  refine ⟨U, hUu, ?_⟩
  rw [hUH]
  have hHs : H.IsSymm := isSymm_congr hH₁s _
  have h00 : H 0 0 = H₀ 0 0 := by rw [hH, translate3_congr_00, hH₁00]
  have h01 : H 0 1 = H₁ 0 1 + t₁ * H₀ 0 0 := by rw [hH, translate3_congr_01, hH₁00]
  have h02 : H 0 2 = H₁ 0 2 + t₂ * H₀ 0 0 := by rw [hH, translate3_congr_02, hH₁00]
  have hschur : schur H = (translate2 t)ᵀ * S₁ * translate2 t := by
    rw [hH, schur_translate3 hH₁s, hH₁, schur_blockOne, hS₂]
  -- the minimality conditions
  have hle11 : H 0 0 ≤ H 1 1 := by
    have := hmin (U * swap01) (by rw [det_mul, det_swap01]; exact hUu.mul (by simp))
    rw [show (U * swap01)ᵀ * G * (U * swap01) = swap01ᵀ * (Uᵀ * G * U) * swap01 by
      simp [transpose_mul, Matrix.mul_assoc], hUH, swap01_congr_00] at this
    rw [h00]; exact this
  have hle22 : H 0 0 ≤ H 2 2 := by
    have := hmin (U * swap02) (by rw [det_mul, det_swap02]; exact hUu.mul (by simp))
    rw [show (U * swap02)ᵀ * G * (U * swap02) = swap02ᵀ * (Uᵀ * G * U) * swap02 by
      simp [transpose_mul, Matrix.mul_assoc], hUH, swap02_congr_00] at this
    rw [h00]; exact this
  have hf00 : schur H 0 0 = S₁ 0 0 := by rw [hschur, translate2_congr_00]
  have hf01 : schur H 0 1 = S₁ 0 1 + t * S₁ 0 0 := by rw [hschur, translate2_congr_01]
  have hf11 : schur H 0 0 ≤ schur H 1 1 := by
    have := hmin₂ (W₁ * swap2) (by rw [det_mul, det_swap2]; exact hW₁u.mul (by simp))
    rw [show (W₁ * swap2)ᵀ * schur H₀ * (W₁ * swap2) = swap2ᵀ * (W₁ᵀ * schur H₀ * W₁) * swap2
      by simp [transpose_mul, Matrix.mul_assoc], hS₂, ← hschur, swap2_congr_00] at this
    rw [hf00]; exact this
  -- the determinant of the binary form
  have hdet : schur H 0 0 * schur H 1 1 - schur H 0 1 ^ 2 = H 0 0 * G.det := by
    have h := det_schur hHs
    have hdetH : H.det = G.det := by
      rw [← hUH, det_mul, det_mul, det_transpose]
      rcases Int.isUnit_iff.mp hUu with h1 | h1 <;> rw [h1] <;> ring
    have hsym : schur H 1 0 = schur H 0 1 := by
      simp only [schur, Matrix.of_apply]
      have := hHs.apply 1 2
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at this ⊢
      rw [this]; ring
    rw [det_fin_two, hsym, hdetH] at h
    linarith
  have hf00def : schur H 0 0 = H 0 0 * H 1 1 - H 0 1 ^ 2 := by
    simp [schur]; ring
  have hapos : 0 < H 0 0 := h00 ▸ ha
  have hb1 : |2 * H 0 1| ≤ H 0 0 := by rw [h01, h00]; exact ht₁
  have hb2 : |2 * H 0 2| ≤ H 0 0 := by rw [h02, h00]; exact ht₂
  have hf01le : |2 * schur H 0 1| ≤ schur H 0 0 := by rw [hf01, hf00]; exact ht
  have hfpos : 0 < schur H 0 0 := hf00 ▸ hS₁pos
  have hsq : 3 * schur H 0 0 ^ 2 ≤ 4 * H 0 0 * G.det := by
    have := abs_le.mp hf01le
    nlinarith
  refine ⟨hapos, hb1, hb2, hle11, hle22, hfpos, hf01le, hf11, hdet, hsq, ?_⟩
  -- Hermite's inequality
  have h4 : 3 * H 0 0 ^ 2 ≤ 4 * schur H 0 0 := by
    have := abs_le.mp hb1
    nlinarith
  have h5 : 27 * H 0 0 ^ 4 ≤ 64 * H 0 0 * G.det := by nlinarith
  nlinarith

end MathlibExt.NumberTheory.TernaryGenus
