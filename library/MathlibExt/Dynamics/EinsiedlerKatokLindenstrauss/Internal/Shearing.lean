/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.TrivialRoots

/-!
# Exceptions to Littlewood's conjecture: shearing along a root subgroup

Let `a` be a diagonal element whose exponents at `i` and `j` are equal and positive, so that it
centralizes the root subgroup `U_{ij}`. If `aⁿ x = g x` for a lattice `x`, `n ≥ 1` and a matrix `g`
whose entry `g_{ii}` lies strictly between `0` and `exp e`, `e` being the common exponent, then `g`
does not centralize `U_{ij}`: otherwise `g⁻¹ aⁿ` would be conjugate to an element of `SL₃(ℤ)` with
eigenvalues `l, l, m`, `0 < l ≠ 1` (`shear_ne_zero`). The entry formula
`conj_rootG_apply` gives the linear and quadratic terms in the root parameter used in the shearing
argument.

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (§4, Theorem 5.1 and Proposition 5.2)][einsiedler2006invariant], for
  the absence of such *exceptional returns*; formalized here for `SL₃(ℤ)`
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix

/-- For integral `m`, a positive rational root of `2 X³ - m X² + 1` is `1` or `1/2`. -/
private theorem rat_root_cases {r : ℚ} {m : ℤ} (hr : 0 < r) (h : 2 * r ^ 3 - m * r ^ 2 + 1 = 0) :
    r = 1 ∨ r = 1 / 2 := by
  set p := r.num with hp
  set q : ℤ := (r.den : ℤ) with hq
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast r.den_pos
  have hq0' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hrpq : r = (p : ℚ) / (q : ℚ) := by rw [hp, hq]; push_cast; exact (Rat.num_div_den r).symm
  have hint : 2 * p ^ 3 - m * p ^ 2 * q + q ^ 3 = 0 := by
    have h' : (2 * p ^ 3 - m * p ^ 2 * q + q ^ 3 : ℚ) =
        (q : ℚ) ^ 3 * (2 * r ^ 3 - m * r ^ 2 + 1) := by
      rw [hrpq]
      field_simp
    rw [h, mul_zero] at h'
    exact_mod_cast h'
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [Int.gcd, hp, hq] using this
  have hdvd : p ∣ q ^ 3 := ⟨p * (m * q - 2 * p), by linear_combination hint⟩
  have hp1 : IsUnit p := hcop.pow_right.isUnit_of_dvd' (dvd_refl p) hdvd
  have hdvd2 : q ∣ 2 * p ^ 3 := ⟨m * p ^ 2 - q ^ 2, by linear_combination hint⟩
  have hq2 : q ∣ 2 := hcop.symm.pow_right.dvd_of_dvd_mul_right hdvd2
  have hppos : 0 < p := Rat.num_pos.2 hr
  have hpeq : p = 1 := by
    rcases Int.isUnit_iff.1 hp1 with h | h
    · exact h
    · omega
  have hqle : q ≤ 2 := Int.le_of_dvd (by norm_num) hq2
  have hqcases : q = 1 ∨ q = 2 := by omega
  rcases hqcases with h1 | h1
  · left
    rw [hrpq, hpeq, h1]
    norm_num
  · right
    rw [hrpq, hpeq, h1]
    norm_num

/-- If `l² m = 1`, `l > 0` and `l ≠ 1`, the trace `2 l + m` and the trace of the square `2 l² + m²`
cannot both be integers. -/
private theorem trace_contra {l m : ℝ} (hl : 0 < l) (hl1 : l ≠ 1) (hdet : l ^ 2 * m = 1) (m₁ m₂ : ℤ)
    (h1 : 2 * l + m = m₁) (h2 : 2 * l ^ 2 + m ^ 2 = m₂) : False := by
  set k : ℤ := m₁ ^ 2 - m₂ with hk
  have hm : m = m₁ - 2 * l := by linarith
  have hQ : 6 * l ^ 2 - 4 * m₁ * l + k = 0 := by
    rw [hk]; push_cast; rw [← h2, hm]; ring
  have hP : 2 * l ^ 3 - m₁ * l ^ 2 + 1 = 0 := by
    rw [hm] at hdet; linear_combination -hdet
  have hlin : (4 * m₁ ^ 2 - 6 * k) * l = m₁ * k - 18 := by
    linear_combination 18 * hP - (6 * l + (m₁ : ℝ)) * hQ
  by_cases hD : (4 * m₁ ^ 2 - 6 * k : ℝ) = 0
  · have hmk : (m₁ : ℝ) * k = 18 := by rw [hD, zero_mul] at hlin; linarith
    have hk' : (k : ℝ) = 2 / 3 * m₁ ^ 2 := by linarith
    have hm3 : (m₁ : ℝ) ^ 3 = 27 := by rw [hk'] at hmk; nlinarith
    have hm₁ : (m₁ : ℝ) = 3 := by
      have h0 : ((m₁ : ℝ) - 3) * ((m₁ : ℝ) ^ 2 + 3 * m₁ + 9) = 0 := by nlinarith
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · nlinarith [sq_nonneg ((m₁ : ℝ) + 3 / 2)]
    have hk6 : (k : ℝ) = 6 := by rw [hk', hm₁]; norm_num
    rw [hm₁, hk6] at hQ
    have : (l - 1) ^ 2 = 0 := by nlinarith
    exact hl1 (by
      nlinarith [sq_nonneg (l - 1), pow_eq_zero_iff (n := 2) (a := l - 1) two_ne_zero |>.1 this])
  · set r : ℚ := ((m₁ * k - 18 : ℤ) : ℚ) / ((4 * m₁ ^ 2 - 6 * k : ℤ) : ℚ) with hr
    have hrl : (r : ℝ) = l := by
      rw [hr]
      push_cast
      rw [div_eq_iff hD]
      linear_combination -hlin
    have hr0 : 0 < r := by
      have : (0 : ℝ) < r := by rw [hrl]; exact hl
      exact_mod_cast this
    have hPr : 2 * r ^ 3 - m₁ * r ^ 2 + 1 = 0 := by
      have : ((2 * r ^ 3 - m₁ * r ^ 2 + 1 : ℚ) : ℝ) = 0 := by
        push_cast
        rw [hrl]
        exact hP
      exact_mod_cast this
    rcases rat_root_cases hr0 hPr with h | h
    · apply hl1
      rw [← hrl, h]
      norm_num
    · have hl2 : l = 1 / 2 := by rw [← hrl, h]; norm_num
      have hm4 : m = 4 := by rw [hl2] at hdet; linarith
      rw [hl2, hm4] at h2
      have : (m₂ : ℝ) * 2 = 33 := by linarith
      have : m₂ * 2 = 33 := by exact_mod_cast this
      omega

/-- A sum over three distinct indices. -/
private theorem sum_fin_three_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (f : Fin 3 → ℝ) : ∑ l, f l = f i + f k + f j := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hkj
    | rfl
    | (dsimp; ring)

private theorem prod_fin_three_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (f : Fin 3 → ℝ) : f 0 * f 1 * f 2 = f i * f k * f j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hkj
    | rfl
    | (dsimp; ring)

/-- A matrix fixing a lattice has integral trace, and so has its square. -/
private theorem exists_int_trace_of_smul_eq {h : G} {x : X} (hx : h • x = x) :
    ∃ m₁ m₂ : ℤ, (h : Matrix (Fin 3) (Fin 3) ℝ).trace = m₁ ∧
      ((h : Matrix (Fin 3) (Fin 3) ℝ) * (h : Matrix (Fin 3) (Fin 3) ℝ)).trace = m₂ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : (QuotientGroup.mk (h * g) : X) = QuotientGroup.mk g := hx
  have hγ : g⁻¹ * (h * g) ∈ Γ := by
    have := Γ.inv_mem (QuotientGroup.eq.1 h1)
    simpa [mul_inv_rev] using this
  obtain ⟨γ, hγ⟩ := hγ
  set gm : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  set gi : Matrix (Fin 3) (Fin 3) ℝ := ((g⁻¹ : G) : Matrix (Fin 3) (Fin 3) ℝ)
  set hm : Matrix (Fin 3) (Fin 3) ℝ := (h : Matrix (Fin 3) (Fin 3) ℝ)
  have hgg : gm * gi = 1 := by
    change ((g * g⁻¹ : G) : Matrix (Fin 3) (Fin 3) ℝ) = 1
    rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  set M : Matrix (Fin 3) (Fin 3) ℤ := (γ : Matrix (Fin 3) (Fin 3) ℤ)
  have hM : M.map (Int.castRingHom ℝ) = gi * (hm * gm) :=
    congrArg (fun u : G ↦ (u : Matrix (Fin 3) (Fin 3) ℝ)) hγ
  have htr : ∀ N : Matrix (Fin 3) (Fin 3) ℤ,
      (N.map (Int.castRingHom ℝ)).trace = ((N.trace : ℤ) : ℝ) := by
    intro N
    simp [Matrix.trace, Matrix.map_apply]
  refine ⟨M.trace, (M * M).trace, ?_, ?_⟩
  · rw [← htr, hM, Matrix.trace_mul_comm, Matrix.mul_assoc, hgg, Matrix.mul_one]
  · rw [← htr, Matrix.map_mul, hM]
    have h3 : gi * (hm * gm) * (gi * (hm * gm)) = gi * (hm * ((gm * gi) * (hm * gm))) := by
      simp only [Matrix.mul_assoc]
    rw [h3, hgg, Matrix.one_mul, Matrix.trace_mul_comm gi, Matrix.mul_assoc hm, Matrix.mul_assoc hm,
      hgg, Matrix.mul_one]

/-- The entries of a power of a diagonal element. -/
private theorem coe_aG_pow_apply (s t : ℝ) (n : ℕ) (l m : Fin 3) :
    ((aG s t ^ n : G) : Matrix (Fin 3) (Fin 3) ℝ) l m =
      if l = m then Real.exp (n * ex s t l) else 0 := by
  rw [coe_aG_pow, Matrix.diagonal_apply]

/-- **No exceptional returns.** Let `i, j, k` be distinct. Let the exponents of `a = aG s t` at `i`
and `j` be equal and positive, and let `aⁿ x = g x` with `n ≥ 1` and `0 < g_{ii} < exp (ex s t i)`.
Then `g` does not centralize `U_{ij}`: the entries `g_{ji}`, `g_{ki}`, `g_{jk}` and the difference
`g_{jj} - g_{ii}` do not all vanish. -/
theorem shear_ne_zero {s t : ℝ} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (hcent : ex s t i = ex s t j) (hpos : 0 < ex s t i) {n : ℕ} (hn : 1 ≤ n) {x : X} {g : G}
    (hg : aG s t ^ n • x = g • x) (hg0 : 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i)
    (hg1 : (g : Matrix (Fin 3) (Fin 3) ℝ) i i < Real.exp (ex s t i)) :
    ¬ ((g : Matrix (Fin 3) (Fin 3) ℝ) j i = 0 ∧ (g : Matrix (Fin 3) (Fin 3) ℝ) k i = 0 ∧
      (g : Matrix (Fin 3) (Fin 3) ℝ) j k = 0 ∧
      (g : Matrix (Fin 3) (Fin 3) ℝ) j j = (g : Matrix (Fin 3) (Fin 3) ℝ) i i) := by
  rintro ⟨hji, hki, hjk, hjj⟩
  set h : G := g⁻¹ * aG s t ^ n with hh
  have hfix : h • x = x := by rw [hh, mul_smul, hg, inv_smul_smul]
  obtain ⟨m₁, m₂, ht1, ht2⟩ := exists_int_trace_of_smul_eq hfix
  set gm : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  set hm : Matrix (Fin 3) (Fin 3) ℝ := (h : Matrix (Fin 3) (Fin 3) ℝ)
  have hprod : ∀ l m, gm l i * hm i m + gm l k * hm k m + gm l j * hm j m =
      if l = m then Real.exp (n * ex s t l) else 0 := by
    intro l m
    have h1 : g * h = aG s t ^ n := by rw [hh, mul_inv_cancel_left]
    have h2 := congrFun (congrFun (congrArg
      (fun u : G ↦ (u : Matrix (Fin 3) (Fin 3) ℝ)) h1) l) m
    rw [coe_aG_pow_apply] at h2
    rw [← h2]
    change _ = (gm * hm) l m
    rw [Matrix.mul_apply, sum_fin_three_of_ne hij hik hkj fun u ↦ gm l u * hm u m]
  have hj0 : gm j j ≠ 0 := by rw [hjj]; exact hg0.ne'
  have hji' : hm j i = 0 := by
    have := hprod j i
    simp only [hji, hjk, hij.symm, ↓reduceIte, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hj0
  have hjk' : hm j k = 0 := by
    have := hprod j k
    simp only [hji, hjk, hkj.symm, ↓reduceIte, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hj0
  have hgdet : gm i i * gm k k * gm j j = 1 := by
    have := det_of_triangular (M := gm) hik hkj hij hki hjk hji
    rw [prod_fin_three_of_ne hij hik hkj fun u ↦ gm u u] at this
    rw [← this]
    exact g.2
  have hk0 : gm k k ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hgdet
    exact zero_ne_one hgdet
  have hki' : hm k i = 0 := by
    have := hprod k i
    simp only [hki, hji', hik.symm, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hk0
  have hii' : gm i i * hm i i = Real.exp (n * ex s t i) := by
    have := hprod i i
    simpa [hki', hji'] using this
  have hjj' : gm i i * hm j j = Real.exp (n * ex s t i) := by
    have := hprod j j
    simp only [hji, hjk, ↓reduceIte, zero_mul, zero_add] at this
    rw [← hjj, this, hcent]
  have hhdet : hm i i * hm k k * hm j j = 1 := by
    have := det_of_triangular (M := hm) hik hkj hij hki' hjk' hji'
    rw [prod_fin_three_of_ne hij hik hkj fun u ↦ hm u u] at this
    rw [← this]
    exact h.2
  set l := hm i i with hl
  have hlj : hm j j = l := mul_left_cancel₀ hg0.ne' (hjj'.trans hii'.symm)
  have hlpos : 0 < l := by
    have : 0 < gm i i * l := by rw [hii']; exact Real.exp_pos _
    exact (mul_pos_iff_of_pos_left hg0).1 this
  have hl1 : l ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hii'
    have : Real.exp (ex s t i) ≤ Real.exp (n * ex s t i) := by
      refine Real.exp_le_exp.2 ?_
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith
  refine trace_contra (l := l) (m := hm k k) hlpos hl1 ?_ m₁ m₂ ?_ ?_
  · rw [← hhdet, hlj]; ring
  · rw [← ht1, Matrix.trace, sum_fin_three_of_ne hij hik hkj]
    simp only [Matrix.diag_apply, hlj]
    ring
  · rw [← ht2, Matrix.trace, sum_fin_three_of_ne hij hik hkj]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [sum_fin_three_of_ne hij hik hkj, sum_fin_three_of_ne hij hik hkj,
      sum_fin_three_of_ne hij hik hkj]
    simp only [hji', hjk', hki', hlj]
    ring

/-- The entries of the conjugate `u_{ij}(r) g u_{ij}(-r)` in terms of those of `g`. -/
theorem conj_rootG_apply {i j : Fin 3} (hij : i ≠ j) (r : ℝ) (g : G) (l m : Fin 3) :
    ((rootG hij r * g * rootG hij (-r) : G) : Matrix (Fin 3) (Fin 3) ℝ) l m =
      (g : Matrix (Fin 3) (Fin 3) ℝ) l m +
        (if l = i then r * (g : Matrix (Fin 3) (Fin 3) ℝ) j m else 0) -
        (if m = j then r * ((g : Matrix (Fin 3) (Fin 3) ℝ) l i +
          if l = i then r * (g : Matrix (Fin 3) (Fin 3) ℝ) j i else 0) else 0) := by
  set gm : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  change (Matrix.transvection i j r * gm * Matrix.transvection i j (-r)) l m = _
  have hleft : ∀ l m, (Matrix.transvection i j r * gm) l m =
      gm l m + if l = i then r * gm j m else 0 := by
    intro l m
    by_cases hl : l = i
    · subst hl
      rw [Matrix.transvection_mul_apply_same]
      simp
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hl]
      simp [hl]
  by_cases hm : m = j
  · subst hm
    rw [Matrix.mul_transvection_apply_same, hleft, hleft]
    simp only [↓reduceIte]
    ring
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hm, hleft]
    simp [hm]

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
