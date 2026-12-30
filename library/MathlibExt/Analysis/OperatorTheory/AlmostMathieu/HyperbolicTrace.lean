/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.ExtensionBounds
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.TransferMatrix

/-!
# Traces of transfer matrices and hyperbolic distance

An invariant section of the Riccati recursion with values in the upper half-plane for the
frequency `α` is almost invariant for a nearby rational frequency. This bounds the trace of the
transfer matrix over a period by `2 cosh (q η / 2)`, where `η` is the hyperbolic distance between
the values of the section at phases differing by the change of the frequency.
-/

@[expose] public section

open Filter Topology Complex Set Matrix UpperHalfPlane
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The map `m ↦ -1 / m + c` of the upper half-plane. -/
noncomputable def ricMap (c : ℝ) (m : ℍ) : ℍ :=
  ⟨-1 / (m : ℂ) + c, by
    have h1 : 0 < (m : ℂ).im := m.im_pos
    have h2 : (m : ℂ) ≠ 0 := m.ne_zero
    rw [Complex.add_im, im_neg_one_div, Complex.ofReal_im, add_zero]
    have h3 : 0 < ‖-1 / (m : ℂ)‖ := norm_pos_iff.mpr (div_ne_zero (by norm_num) h2)
    positivity⟩

private theorem coe_ricMap (c : ℝ) (m : ℍ) : (ricMap c m : ℂ) = -1 / (m : ℂ) + c := rfl

/- `m ↦ -1 / m + c` is an isometry of the hyperbolic plane. -/
private theorem dist_ricMap (c : ℝ) (a b : ℍ) : dist (ricMap c a) (ricMap c b) = dist a b := by
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  have hb : (b : ℂ) ≠ 0 := b.ne_zero
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr hb
  have him : ∀ m : ℍ, (ricMap c m).im = m.im * (1 / ‖(m : ℂ)‖) ^ 2 := by
    intro m
    change (ricMap c m : ℂ).im = (m : ℂ).im * _
    rw [coe_ricMap, Complex.add_im, im_neg_one_div, Complex.ofReal_im, add_zero, norm_div, norm_neg,
      norm_one]
  have h1 : dist (ricMap c a : ℂ) (ricMap c b) = dist (a : ℂ) b * (1 / ‖(a : ℂ)‖) *
      (1 / ‖(b : ℂ)‖) := by
    rw [Complex.dist_eq, Complex.dist_eq, coe_ricMap, coe_ricMap]
    have h2 : -1 / (a : ℂ) + c - (-1 / (b : ℂ) + c) = ((a : ℂ) - b) * (1 / a) * (1 / b) := by
      field_simp
      ring
    rw [h2, norm_mul, norm_mul, norm_div, norm_div, norm_one]
  have h2 : √((ricMap c a).im * (ricMap c b).im) = √(a.im * b.im) * (1 / ‖(a : ℂ)‖) *
      (1 / ‖(b : ℂ)‖) := by
    have h3 : (ricMap c a).im * (ricMap c b).im =
        (a.im * b.im) * ((1 / ‖(a : ℂ)‖) * (1 / ‖(b : ℂ)‖)) ^ 2 := by
      rw [him, him]; ring
    rw [h3, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have h3 : 0 < √(a.im * b.im) := Real.sqrt_pos.mpr (mul_pos a.im_pos b.im_pos)
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, h1, h2]
  congr 2
  field_simp

/- The trace of a real matrix of determinant one is controlled by the displacement of a point of
the hyperbolic plane. -/
private theorem norm_trace_le_cosh {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hreal : ∀ i j, conj (A i j) = A i j) (hdet : A.det = 1) {m m' : ℍ} {κ : ℂ}
    (h : A *ᵥ ![1, -(m : ℂ)] = κ • ![1, -(m' : ℂ)]) :
    ‖A.trace‖ ≤ 2 * Real.cosh (dist m' m / 2) := by
  have h0 : A 0 0 + -(A 0 1 * (m : ℂ)) = κ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : A 1 0 + -(A 1 1 * (m : ℂ)) = -(κ * (m' : ℂ)) := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two]
  -- the entries are real
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp (hreal 0 0)
  obtain ⟨b, hb⟩ := Complex.conj_eq_iff_real.mp (hreal 0 1)
  obtain ⟨c, hc⟩ := Complex.conj_eq_iff_real.mp (hreal 1 0)
  obtain ⟨d, hd⟩ := Complex.conj_eq_iff_real.mp (hreal 1 1)
  rw [ha, hb] at h0
  rw [hc, hd] at h1
  rw [ha, hb, hc, hd] at hdet
  rw [ha, hd]
  have hdet' : a * d - b * c = 1 := by exact_mod_cast hdet
  set n : ℝ := m.im with hn
  set n' : ℝ := m'.im with hn'
  have hnpos : 0 < n := m.im_pos
  have hnpos' : 0 < n' := m'.im_pos
  have hκ : κ = a - b * (m : ℂ) := by linear_combination -h0
  have hκm : κ * (m' : ℂ) = d * (m : ℂ) - c := by linear_combination h1
  -- `|κ|² n' = n`
  have hκn : ‖κ‖ ^ 2 * n' = n := by
    have h2 : (κ * (m' : ℂ) * conj κ).im = ‖κ‖ ^ 2 * n' := by
      have h3 : κ * (m' : ℂ) * conj κ = ((‖κ‖ ^ 2 : ℝ) : ℂ) * (m' : ℂ) := by
        rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h3, Complex.im_ofReal_mul]
      rfl
    rw [← h2, hκm, hκ]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    change _ = (m : ℂ).im
    linear_combination (m : ℂ).im * hdet'
  -- the imaginary part of `κ (m' - conj m)`
  have him : (κ * ((m' : ℂ) - conj (m : ℂ))).im = (a + d) * n := by
    rw [mul_sub, hκm, hκ]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    change _ = (a + d) * (m : ℂ).im
    ring
  have h2 : |a + d| * n ≤ ‖κ‖ * ‖(m' : ℂ) - conj (m : ℂ)‖ := by
    rw [← norm_mul]
    calc |a + d| * n = |(a + d) * n| := by rw [abs_mul, abs_of_pos hnpos]
      _ ≤ _ := by rw [← him]; exact Complex.abs_im_le_norm _
  rw [UpperHalfPlane.cosh_half_dist, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    Complex.dist_eq]
  have hsq : 0 < √(m'.im * m.im) := Real.sqrt_pos.mpr (mul_pos m'.im_pos m.im_pos)
  have h3 : ‖κ‖ * √(m'.im * m.im) = n := by
    have h4 : (‖κ‖ * √(m'.im * m.im)) ^ 2 = n ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos m'.im_pos m.im_pos).le]
      change ‖κ‖ ^ 2 * (n' * n) = n ^ 2
      rw [← mul_assoc, hκn]; ring
    exact (pow_left_inj₀ (by positivity) hnpos.le two_ne_zero).mp h4
  rw [show 2 * (‖(m' : ℂ) - conj (m : ℂ)‖ / (2 * √(m'.im * m.im))) =
    ‖(m' : ℂ) - conj (m : ℂ)‖ / √(m'.im * m.im) by field_simp, le_div_iff₀ hsq]
  have hκpos : 0 < ‖κ‖ := by
    rcases (norm_nonneg κ).eq_or_lt with h4 | h4
    · rw [← h4] at hκn; norm_num at hκn; linarith
    · exact h4
  have h5 : ‖κ‖ * (|a + d| * √(m'.im * m.im)) ≤ ‖κ‖ * ‖(m' : ℂ) - conj (m : ℂ)‖ := by
    calc ‖κ‖ * (|a + d| * √(m'.im * m.im)) = |a + d| * (‖κ‖ * √(m'.im * m.im)) := by ring
      _ = |a + d| * n := by rw [h3]
      _ ≤ _ := h2
  exact le_of_mul_le_mul_left h5 hκpos

private theorem conj_transA (v : ℝ → ℝ) (α x E : ℝ) (n : ℕ) (i j : Fin 2) :
    conj (transA v α x E n i j) = transA v α x E n i j := by
  induction n generalizing i j with
  | zero =>
    rw [transA, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [transA, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, ih, ih]
    fin_cases i <;> simp [transT]

/-- The orbit of the point `m` of the upper half-plane under the maps
`ricMap (v (x + (j + 1) α) - E)`, `j ≥ 0`. -/
noncomputable def ricOrbit (v : ℝ → ℝ) (α x E : ℝ) (m : ℍ) : ℕ → ℍ
  | 0 => m
  | j + 1 => ricMap (v (x + (j + 1) * α) - E) (ricOrbit v α x E m j)

private theorem transA_mulVec_ricOrbit (v : ℝ → ℝ) (α x E : ℝ) (m : ℍ) (n : ℕ) :
    ∃ κ : ℂ, transA v α x E n *ᵥ ![1, -(m : ℂ)] = κ • ![1, -(ricOrbit v α x E m n : ℂ)] := by
  induction n with
  | zero => exact ⟨1, by simp [transA, ricOrbit]⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    refine ⟨κ * -(ricOrbit v α x E m n : ℂ), ?_⟩
    rw [transA, ← Matrix.mulVec_mulVec, hκ, Matrix.mulVec_smul, mul_smul]
    congr 1
    have hne : (ricOrbit v α x E m n : ℂ) ≠ 0 := (ricOrbit v α x E m n).ne_zero
    rw [ricOrbit, coe_ricMap, transT]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

namespace KotExt

variable {v : ℝ → ℝ} {B α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

/-- The value at a real energy of an extension of the Weyl function (`KotExt`), as a point of the
upper half-plane. -/
noncomputable def pt (h : KotExt v α E₀ ρ M) {E : ℝ} (hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ)
    (x : ℝ) : ℍ := ⟨M x E, h.im_pos x E hE⟩

private theorem coe_pt (h : KotExt v α E₀ ρ M) {E : ℝ} (hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ)
    (x : ℝ) : (h.pt hE x : ℂ) = M x E := rfl

private theorem pt_add (h : KotExt v α E₀ ρ M) {E : ℝ} (hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ)
    (x : ℝ) : h.pt hE (x + α) = ricMap (v (x + α) - E) (h.pt hE x) := by
  apply UpperHalfPlane.ext
  rw [coe_ricMap, coe_pt, coe_pt]
  have h1 := h.ric x E hE
  have h2 : M x E ≠ 0 := by
    intro h0
    have := h.im_pos x E hE
    rw [h0] at this
    simp at this
  push_cast
  field_simp
  linear_combination h1

private theorem pt_add_int (h : KotExt v α E₀ ρ M) {E : ℝ} (hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ)
    (x : ℝ) (p : ℤ) : h.pt hE (x + p) = h.pt hE x := by
  have h1 : Function.Periodic M 1 := h.per
  have h2 := h1.int_mul p x
  rw [mul_one] at h2
  apply UpperHalfPlane.ext
  rw [coe_pt, coe_pt, h2]

/-- Let `M` extend the Weyl function of `v` at the frequency `α` to the disc of radius `ρ` around
`E₀` (`KotExt`), let `E` be a real point of this disc and let `q α' = p` for a natural number `q`
and an integer `p`. If the points `M x E` and `M (x + (α' - α)) E` of the upper half-plane have
hyperbolic distance at most `η` for every `x`, then at every phase the trace of the transfer matrix
over `q` steps at the frequency `α'` and the energy `E` has modulus at most `2 cosh (q η / 2)`. -/
theorem norm_trace_le (h : KotExt v α E₀ ρ M) {E : ℝ} (hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ)
    {α' : ℝ} {p : ℤ} {q : ℕ} (hα' : q * α' = p) {η : ℝ}
    (hη : ∀ x, dist (h.pt hE x) (h.pt hE (x + (α' - α))) ≤ η) (x : ℝ) :
    ‖(transA v α' x E q).trace‖ ≤ 2 * Real.cosh (q * η / 2) := by
  obtain ⟨κ, hκ⟩ := transA_mulVec_ricOrbit v α' x E (h.pt hE x) q
  refine (norm_trace_le_cosh (conj_transA v α' x E q) (det_transA v α' x E q) hκ).trans ?_
  have h1 : ∀ n : ℕ, dist (ricOrbit v α' x E (h.pt hE x) n) (h.pt hE (x + n * α')) ≤ n * η := by
    intro n
    induction n with
    | zero => simp [ricOrbit]
    | succ n ih =>
      have h2 : h.pt hE (x + ((n + 1 : ℕ) : ℝ) * α') =
          ricMap (v (x + ((n : ℝ) + 1) * α') - E) (h.pt hE (x + n * α' + (α' - α))) := by
        have h3 := h.pt_add hE (x + n * α' + (α' - α))
        rw [show x + n * α' + (α' - α) + α = x + ((n : ℝ) + 1) * α' by ring] at h3
        rw [← h3]
        congr 1
        push_cast
        ring
      rw [h2, ricOrbit, dist_ricMap]
      calc _ ≤ dist (ricOrbit v α' x E (h.pt hE x) n) (h.pt hE (x + n * α')) +
            dist (h.pt hE (x + n * α')) (h.pt hE (x + n * α' + (α' - α))) := dist_triangle _ _ _
        _ ≤ n * η + η := add_le_add ih (hη _)
        _ = _ := by push_cast; ring
  have h2 := h1 q
  rw [hα', h.pt_add_int] at h2
  have h3 : 0 ≤ dist (ricOrbit v α' x E (h.pt hE x) q) (h.pt hE x) := dist_nonneg
  gcongr
  rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  linarith

/-- Let `v` be bounded and Lipschitz with a constant `Cv ≥ 0`, and let `M` extend its Weyl function
to the disc of radius `ρ > 0` around `E₀` (`KotExt`). There is a constant `C > 0` such that for all
phases `x, y` and all real points `E` of the disc with `|E - E₀| ≤ ρ / 4` the hyperbolic distance
`d` of `M x E` and `M y E` satisfies `d ^ 5 ≤ C |x - y| ^ 4`. -/
theorem exists_dist_le (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ) (hB : ∀ x, |v x| ≤ B) {Cv : ℝ}
    (hCv : 0 ≤ Cv) (hLip : ∀ a b, |v a - v b| ≤ Cv * |a - b|) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, ∀ hE : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ, |E - E₀| ≤ ρ / 4 →
      ∀ x y, dist (h.pt hE x) (h.pt hE y) ^ 5 ≤ C * |x - y| ^ 4 := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hb⟩ := h.exists_bounds hρ
  obtain ⟨C₂, hC₂, hh⟩ := h.exists_holder hρ hB hCv hLip
  refine ⟨C₂ / c₁ ^ 5, by positivity, fun E hE hE' x y ↦ ?_⟩
  have hmem : (E : ℂ) ∈ Metric.closedBall (E₀ : ℂ) (ρ / 2) := by
    rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  have h1 : dist (h.pt hE x) (h.pt hE y) ≤ ‖M x E - M y E‖ / c₁ := by
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    rw [Complex.dist_eq, coe_pt, coe_pt]
    gcongr
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two]
    exact mul_le_mul (hb x E hmem).2 (hb y E hmem).2 hc₁.le (h.im_pos x E hE).le
  calc dist (h.pt hE x) (h.pt hE y) ^ 5 ≤ (‖M x E - M y E‖ / c₁) ^ 5 := by gcongr
    _ = ‖M x E - M y E‖ ^ 5 / c₁ ^ 5 := div_pow _ _ _
    _ ≤ C₂ * |x - y| ^ 4 / c₁ ^ 5 := by gcongr; exact hh x y E hE'
    _ = _ := by ring

end KotExt

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
