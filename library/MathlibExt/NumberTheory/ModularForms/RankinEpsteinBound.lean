/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZetaInvariance
public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaLambdaZeroContinuous
public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaCompletedBound
public import MathlibExt.NumberTheory.ModularForms.CuspFormDecayAtCusps
public import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# A bound for the Rankin–Epstein integrand

For cusp forms `f, g` of weight `k` on `Γ₀(N)` and `d ∣ N`, the function
`f(z) · conj (g(z)) · (Im z)ᵏ · Λ₀(Nz/d, s)` is bounded on the upper half-plane, uniformly for `s`
in a vertical strip, where `Λ₀(w, s)` is the entire part of the completed Epstein zeta function
(`MetaMathlibExt.exists_norm_mul_binaryThetaΛ₀_le`).
-/

@[expose] public section

open UpperHalfPlane Filter
open scoped MatrixGroups Real

namespace MetaMathlibExt

-- `u² - |uv| + v² ≥ 1` for integers `u, v` not both zero.
lemma one_le_sq_sub_abs_mul_add_sq {u v : ℤ} (huv : (u, v) ≠ (0, 0)) :
    1 ≤ u ^ 2 - |u * v| + v ^ 2 := by
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hc; push Not at hc; exact huv (by rw [hc.1, hc.2])
  rw [abs_mul, ← sq_abs u, ← sq_abs v]
  have ha := abs_nonneg u
  have hb := abs_nonneg v
  rcases eq_or_ne |u| |v| with h | h
  · rw [h]
    have : 0 < |v| := by
      rcases hne with hu | hv
      · rw [← h]; exact abs_pos.2 hu
      · exact abs_pos.2 hv
    nlinarith
  · have : 1 ≤ (|u| - |v|) ^ 2 := by
      have : |u| - |v| ≠ 0 := sub_ne_zero.2 h
      have := Int.one_le_abs this
      nlinarith [sq_abs (|u| - |v|)]
    nlinarith [mul_nonneg ha hb]

-- For integers `u, v` not both zero and `τ` in the standard fundamental domain, `|uτ + v| ≥ 1`.
-- This follows from Mathlib's description of `𝒟` (`ModularGroup.coe_fd`: `|τ| ≥ 1` and
-- `|Re τ| ≤ 1/2`), which has no such inequality for general integer pairs.
lemma one_le_normSq_mul_add {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {u v : ℤ}
    (huv : (u, v) ≠ (0, 0)) : 1 ≤ Complex.normSq ((u : ℂ) * τ + v) := by
  have h1 : 1 ≤ Complex.normSq (τ : ℂ) := hτ.1
  have h2 : |τ.re| ≤ 1 / 2 := hτ.2
  have hint : (1 : ℝ) ≤ (u : ℝ) ^ 2 - |(u : ℝ) * v| + (v : ℝ) ^ 2 := by
    exact_mod_cast one_le_sq_sub_abs_mul_add_sq huv
  have hexp : Complex.normSq ((u : ℂ) * τ + v) =
      (u : ℝ) ^ 2 * Complex.normSq (τ : ℂ) + 2 * u * v * τ.re + (v : ℝ) ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re]
    ring
  rw [hexp]
  have h3 : |2 * (u : ℝ) * v * τ.re| ≤ |(u : ℝ) * v| := by
    rw [show 2 * (u : ℝ) * v * τ.re = ((u : ℝ) * v) * (2 * τ.re) by ring, abs_mul]
    have : |2 * τ.re| ≤ 1 := by rw [abs_mul]; norm_num; linarith
    nlinarith [abs_nonneg ((u : ℝ) * v)]
  have h4 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 * Complex.normSq (τ : ℂ) := by
    nlinarith [sq_nonneg (u : ℝ)]
  nlinarith [neg_abs_le (2 * (u : ℝ) * v * τ.re)]

-- If `w = m · q τ` with `τ` in the standard fundamental domain and `q, γ ∈ SL₂(ℤ)`, then
-- `Im (γ w) ≤ m · Im τ` (here `m ≥ 1`, since `w` lies in the upper half-plane).
lemma im_smul_le_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (q γ : SL(2, ℤ)) {m : ℕ}
    (w : ℍ) (hw : (w : ℂ) = m * ((q • τ : ℍ) : ℂ)) :
    (γ • w).im ≤ m * τ.im := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have h0 := congrArg Complex.im hw
      simp only [Nat.cast_zero, zero_mul, Complex.zero_im, UpperHalfPlane.coe_im] at h0
      exact absurd h0 w.im_pos.ne'
    · exact h
  set a := q 0 0; set b := q 0 1; set c := q 1 0; set d := q 1 1
  set c' := γ 1 0; set d' := γ 1 1
  have hq : a * d - b * c = 1 := by
    have := q.2; rw [Matrix.det_fin_two] at this; exact this
  have hγ : γ 0 0 * d' - γ 0 1 * c' = 1 := by
    have := γ.2; rw [Matrix.det_fin_two] at this; exact this
  set Dq : ℂ := (c : ℂ) * τ + d with hDq
  have hDq0 : Dq ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) q)) τ
    rwa [ModularGroup.denom_apply] at this
  have hz_raw : ((q • τ : ℍ) : ℂ) * (((q 1 0 : ℤ) : ℂ) * τ + ((q 1 1 : ℤ) : ℂ)) =
      ((q 0 0 : ℤ) : ℂ) * τ + ((q 0 1 : ℤ) : ℂ) := by
    have hD' : (τ : ℂ) * ((q 1 0 : ℤ) : ℂ) + ((q 1 1 : ℤ) : ℂ) ≠ 0 := by
      rw [mul_comm]; exact hDq0
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
  have hz : ((q • τ : ℍ) : ℂ) * Dq = (a : ℂ) * τ + b := hz_raw
  set u : ℤ := c' * m * a + d' * c
  set v : ℤ := c' * m * b + d' * d
  have hkey : ((c' : ℂ) * w + d') * Dq = (u : ℂ) * τ + v := by
    rw [add_mul, mul_assoc, hw, mul_assoc, hz]
    push_cast [u, v, hDq]
    ring
  have huv : (u, v) ≠ (0, 0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have hd' : d' = 0 := by
      have : d' * (a * d - b * c) = a * v - b * u := by simp only [u, v]; ring
      rw [hq, h.1, h.2] at this; simpa using this
    have hc' : c' * m = 0 := by
      have : c' * m * (a * d - b * c) = d * u - c * v := by simp only [u, v]; ring
      rw [hq, h.1, h.2] at this; simpa using this
    have hc'0 : c' = 0 := by
      rcases mul_eq_zero.1 hc' with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hm.ne')
    rw [hd', hc'0] at hγ; simp at hγ
  have h1 := one_le_normSq_mul_add hτ huv
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have hwim : w.im = m * (q • τ).im := by
    have := congrArg Complex.im hw
    simpa [Complex.mul_im] using this
  rw [hwim, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  set A := Complex.normSq ((c' : ℂ) * w + d')
  set B := Complex.normSq Dq
  have hAB : A * B = Complex.normSq ((u : ℂ) * τ + v) := by
    rw [← Complex.normSq_mul, hkey]
  have hB : 0 < B := Complex.normSq_pos.2 hDq0
  have hA : 0 < A := by
    have : 0 < A * B := by rw [hAB]; linarith
    exact pos_of_mul_pos_left this hB.le
  have hτim := τ.im_pos
  rw [div_le_iff₀ hA]
  have key : (m : ℝ) * τ.im / B ≤ m * τ.im * A := by
    rw [div_le_iff₀ hB, mul_assoc, hAB]
    have : 0 ≤ (m : ℝ) * τ.im := by positivity
    nlinarith
  exact (mul_div_assoc _ _ _).symm.le.trans key

-- The polynomial bound for `Λ₀(m z, s)` in terms of `Im τ`, where `τ = σ z` lies in `𝒟`.
lemma exists_norm_binaryThetaΛ₀_mul_le (σ₀ σ₁ : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ {m : ℕ}, 0 < m → ∀ (z : ℍ) (σ : SL(2, ℤ)),
      σ • z ∈ ModularGroup.fd → ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
        ‖binaryThetaΛ₀ ((m : ℂ) * z) s‖ ≤ C * (m * (σ • z).im) ^ A := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_binaryThetaFEPair_Λ₀_le σ₀ σ₁
    (y₀ := Real.sqrt 3 / 2) (by positivity)
  refine ⟨C, A, hC, hA, fun {m} hm z σ hτ s hs₀ hs₁ => ?_⟩
  set w : ℍ := ⟨(m : ℂ) * z, by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) z.im_pos⟩ with hw
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd w
  have hy : Real.sqrt 3 / 2 ≤ (γ • w).im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
    have hpos := (γ • w).im_pos
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    rw [Real.sqrt_le_left (by positivity)]
    · nlinarith
  have hle : (γ • w).im ≤ m * (σ • z).im := by
    refine im_smul_le_of_mem_fd hτ σ⁻¹ γ w ?_
    rw [inv_smul_smul]
  have hz : ((m : ℂ) * z) = (w : ℂ) := rfl
  have hΛγ : binaryThetaΛ₀ (w : ℂ) s = binaryThetaΛ₀ ((γ • w : ℍ) : ℂ) s := by
    rw [← binaryThetaFEPair_Λ₀_eq (γ • w).im_pos, ← binaryThetaFEPair_Λ₀_eq w.im_pos]
    exact (congrFun (binaryThetaFEPair_Λ₀_smul γ w _ _) s).symm
  rw [hz, hΛγ, ← binaryThetaFEPair_Λ₀_eq (γ • w).im_pos]
  refine (h _ (γ • w).im_pos hy s hs₀ hs₁).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (γ • w).im_pos.le hle hA) hC

-- The Petersson product of two cusp forms on `Γ₁(N)` with `|f ḡ yᵏ|` invariant under `Γ₀(N)` is
-- bounded, and decays exponentially in `Im (σ z)` uniformly in `σ ∈ SL₂(ℤ)`.
lemma exists_norm_petersson_le_exp {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ,
      ‖petersson k f g (γ • z)‖ = ‖petersson k f g z‖) :
    ∃ B C A : ℝ, (∀ z : ℍ, ‖petersson k f g z‖ ≤ B) ∧ ∀ (z : ℍ) (σ : SL(2, ℤ)), A ≤ (σ • z).im →
      ‖petersson k f g z‖ ≤ C * Real.exp (-(2 * π / N) * (σ • z).im) := by
  have : NeZero N := ⟨hN.ne'⟩
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  obtain ⟨B, hB⟩ := CuspFormClass.petersson_bounded_left k
    (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) f g
  have hq := fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N =>
    CuspForm.exists_bound_petersson_smul hN f g (Quotient.out q)⁻¹
  choose C A hCA using hq
  refine ⟨B, ∑ q, |C q|, ∑ q, |A q|, hB, fun z σ hz => ?_⟩
  set q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N := QuotientGroup.mk σ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) σ
  have hzτ : z = (h : SL(2, ℤ)) • ((Quotient.out q)⁻¹ • (σ • z)) := by
    rw [show Quotient.out q = σ * h from hh, smul_smul, smul_smul, mul_inv_rev]
    simp
  have hnorm : ‖petersson k f g z‖ = ‖petersson k f g ((Quotient.out q)⁻¹ • (σ • z))‖ := by
    conv_lhs => rw [hzτ]
    exact hinv _ h.2 _
  have hAq : A q ≤ (σ • z).im := (le_abs_self _).trans
    ((Finset.single_le_sum (fun i _ => abs_nonneg (A i)) (Finset.mem_univ q)).trans hz)
  have h1 := hCA q (σ • z) hAq
  rw [hnorm]
  refine h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ q)))
    (Real.exp_pos _).le)

/-- **The Rankin–Epstein integrand is bounded.** Let `N ≥ 1`, let `f, g` be cusp forms of weight `k`
on `Γ₁(N)` such that `|f ḡ yᵏ|` is invariant under `Γ₀(N)` (for example cusp forms on `Γ₀(N)`,
`exists_norm_mul_binaryThetaΛ₀_le`; cusp forms of type `(k, ε)` for a common Dirichlet
character `ε` of `f` and `g` are another example, not treated here), and let `d ∣ N`. For `w` in
the upper half-plane let `Q_w(m, n) = |m + nw|² / Im w`, and let `Λ₀(w, s)` (`binaryThetaΛ₀`) be
the entire part `Λ(w, s) + 1/s + 1/(1 - s)` of the completed Epstein zeta function `Λ(w, s)` of
`Q_w`: the Mellin transform of `Θ_w(t) - 1` on `t > 1` and of `Θ_w(t) - t^{-1}` on `0 < t < 1`,
where `Θ_w(t) = ∑_{(m, n) ∈ ℤ²} e^{-π t Q_w(m, n)}`. For real `σ₀, σ₁` there is a constant `K` with
$$\left| f(z)\, \overline{g(z)}\, (\operatorname{Im} z)^k\, \Lambda_0(Nz/d, s) \right| \le K$$
for every `z` in the upper half-plane and every `s` with `σ₀ ≤ Re s ≤ σ₁`.

Pick `σ ∈ SL₂(ℤ)` with `τ = σ z` in the standard fundamental domain `𝒟`. The product `f ḡ yᵏ` at `z`
equals, in absolute value, its value at `q⁻¹ τ` for the representative `q` of the coset of `σ` in
`SL₂(ℤ)/Γ₀(N)`; at each of these finitely many cusps it decays like `e^{-2π Im τ / N}`
(`CuspForm.exists_bound_petersson_smul`), and it is bounded everywhere
(`CuspFormClass.petersson_bounded_left`). By the `SL₂(ℤ)`-invariance of `Λ₀(·, s)`
(`binaryThetaFEPair_Λ₀_smul`), `Λ₀(Nz/d, s) = Λ₀(γ (Nz/d), s)` with `γ (Nz/d) ∈ 𝒟`, and
`√3/2 ≤ Im γ (Nz/d) ≤ (N/d) Im τ` (`im_smul_le_of_mem_fd`, from `|uτ + v| ≥ 1` on `𝒟`), so the
uniform bound for `Λ₀` (`exists_norm_binaryThetaFEPair_Λ₀_le`) gives
`|Λ₀(Nz/d, s)| ≤ C ((N/d) Im τ)^A`. The exponential decay beats this polynomial growth.

Source: worked out from the bounds above. -/
theorem exists_norm_mul_binaryThetaΛ₀_le_of_gamma1 {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ,
      ‖petersson k f g (γ • z)‖ = ‖petersson k f g z‖) {d : ℕ} (hd : d ∣ N) (σ₀ σ₁ : ℝ) :
    ∃ K : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ∀ z : ℍ,
      ‖f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k * binaryThetaΛ₀ ((N : ℂ) * z / d) s‖ ≤
        K := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  obtain ⟨B, C, A₀, hB, hC⟩ := exists_norm_petersson_le_exp hN f g hinv
  obtain ⟨C', A, hC', hA, hΛ⟩ := exists_norm_binaryThetaΛ₀_mul_le σ₀ σ₁
  set c : ℝ := 2 * π / (d * m : ℕ) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨A₁, hA₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A c hc0).eventually (gt_mem_nhds one_pos))
  set A₂ := max A₁ (max A₀ 1) with hA₂
  refine ⟨|C| * C' * (m : ℝ) ^ A + |B| * C' * ((m : ℝ) * A₂) ^ A, fun s hs₀ hs₁ z => ?_⟩
  obtain ⟨σ, hσ⟩ := ModularGroup.exists_smul_mem_fd z
  set y := (σ • z).im with hy
  have hy0 : 0 < y := (σ • z).im_pos
  have hz : ((d * m : ℕ) : ℂ) * z / d = (m : ℂ) * z := by
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    push_cast; field_simp
  have hF : ‖f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k‖ = ‖petersson k f g z‖ := by
    rw [CuspForm.norm_petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  rw [norm_mul, hF, hz]
  have hL := hΛ hm0 z σ hσ s hs₀ hs₁
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpowy : ((m : ℝ) * y) ^ A = (m : ℝ) ^ A * y ^ A := Real.mul_rpow hm hy0.le
  have hnn1 := norm_nonneg (petersson k f g z)
  have hnn2 := norm_nonneg (binaryThetaΛ₀ ((m : ℂ) * z) s)
  have hT1 : 0 ≤ |C| * C' * (m : ℝ) ^ A := by positivity
  have hT2 : 0 ≤ |B| * C' * ((m : ℝ) * A₂) ^ A := by positivity
  rcases le_or_gt A₂ y with hyA | hyA
  · have h1 := hC z σ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hyA)
    have h2 := hA₁ y (le_trans (le_max_left _ _) hyA)
    calc ‖petersson k f g z‖ * ‖binaryThetaΛ₀ ((m : ℂ) * z) s‖
        ≤ (|C| * Real.exp (-c * y)) * (C' * ((m : ℝ) ^ A * y ^ A)) := by
          rw [← hpowy]
          refine mul_le_mul (h1.trans ?_) hL hnn2 (by positivity)
          rw [hc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ = |C| * C' * (m : ℝ) ^ A * (y ^ A * Real.exp (-c * y)) := by ring
      _ ≤ |C| * C' * (m : ℝ) ^ A * 1 := by
          gcongr
      _ ≤ _ := by linarith
  · have hyle : (m : ℝ) * y ≤ m * A₂ := mul_le_mul_of_nonneg_left hyA.le hm
    calc ‖petersson k f g z‖ * ‖binaryThetaΛ₀ ((m : ℂ) * z) s‖
        ≤ |B| * (C' * ((m : ℝ) * A₂) ^ A) := by
          refine mul_le_mul ((hB z).trans (le_abs_self _)) (hL.trans ?_) hnn2 (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hyle hA) hC'
      _ = |B| * C' * ((m : ℝ) * A₂) ^ A := by ring
      _ ≤ _ := by linarith

/-- **The Rankin–Epstein integrand is bounded, on `Γ₀(N)`.** Let `N ≥ 1`, let `f, g` be cusp forms
of weight `k` on `Γ₀(N)` and let `d ∣ N`. For real `σ₀, σ₁` there is a constant `K` with
`|f(z) conj(g(z)) (Im z)^k Λ₀(Nz/d, s)| ≤ K` for every `z` in the upper half-plane and every `s`
with `σ₀ ≤ Re s ≤ σ₁`, where `Λ₀` is `binaryThetaΛ₀`. This is
`exists_norm_mul_binaryThetaΛ₀_le_of_gamma1` for the restrictions of `f` and `g` to `Γ₁(N)`
(`CuspForm.restrict`), for which `|f ḡ yᵏ|` is `Γ₀(N)`-invariant
(`SlashInvariantFormClass.norm_petersson_smul`). -/
theorem exists_norm_mul_binaryThetaΛ₀_le {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {d : ℕ} (hd : d ∣ N) (σ₀ σ₁ : ℝ) :
    ∃ K : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ∀ z : ℍ,
      ‖f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k * binaryThetaΛ₀ ((N : ℂ) * z / d) s‖ ≤
        K := by
  have hle := Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma1_in_Gamma0 N)
  have h := exists_norm_mul_binaryThetaΛ₀_le_of_gamma1 hN (CuspForm.restrict hle f)
    (CuspForm.restrict hle g) (fun γ hγ z => by
      simp only [CuspForm.coe_restrict]
      exact SlashInvariantFormClass.norm_petersson_smul (Subgroup.mem_map_of_mem _ hγ)) hd σ₀ σ₁
  simpa only [CuspForm.coe_restrict] using h

end MetaMathlibExt
