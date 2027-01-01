/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm
import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
import MathlibExt.NumberTheory.ModularForms.NormalizedEigenform
import MathlibExt.NumberTheory.RamanujanSum.Identities

/-!
# Cusp forms of level one have no self-twist

Let `f = ∑ aₙ qⁿ` be a cusp form of weight `k` for `SL(2, ℤ)`, and let `χ` be a primitive Dirichlet
character modulo `N > 1`.

* `CuspForm.exists_coprime_apply_ne_one_and_coeff_ne_zero`: if `a₁ ≠ 0`, some `n` prime to `N` has
  `χ(n) ≠ 1` and `aₙ ≠ 0`, so the twist `∑ χ(n) aₙ qⁿ` and `f` differ at a coefficient prime
  to `N`.
* `CuspForm.exists_prime_apply_ne_one_and_coeff_ne_zero`: if `f ≠ 0` is an eigenvector of every
  Hecke operator `T_p` and `χ` is quadratic, such an `n` can be taken to be a prime.

## References

* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Inventiones Mathematicae (1978), for twists of newforms.

## Proof

For a Dirichlet character `ψ` modulo `N`, with discrete Fourier transform `ψ̂` and Gauss sum `g(ψ)`,
the function `F_ψ(z) = ∑_a ψ̂(a) f(z + a/N)` is `N ∑ ψ(n) aₙ qⁿ`. For `a` modulo `N`, write
`g = gcd(a, N)` and `N = g h`; for some integer `d`,
`f(a/N - 1/(N² z)) = (g N z)ᵏ f(g² z - d/h)`. As `Im z → ∞`, only the terms with `g = 1`
contribute to the coefficient of `q`, and `F_ψ(-1/(N² z)) / ((N z)ᵏ q)` tends to `a₁ g(ψ)²`.

If `χ(n) = 1` whenever `n` is prime to `N` and `aₙ ≠ 0`, then `F_χ = F_ψ` for the principal
character `ψ` modulo `N`, so `g(χ)² = g(ψ)²`. This is impossible: `|g(χ)|² = N`, as `χ` is
primitive, while `g(ψ) = μ(N)` and so `|g(ψ)|² ≤ 1 < N`.

For the second result, if `a_p = 0` for every prime `p ∤ N` with `χ(p) ≠ 1`, then `T_p f = 0` for
these `p`, so `aₙ = 0` as soon as one of them has an odd exponent in `n`. Every other `n` prime to
`N` has `χ(n) = 1`, against the first result.
-/

@[expose] public section

open Filter Topology UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups

namespace CuspForm

section GaussSums

variable {N : ℕ} [NeZero N]

-- The Gauss sum of the principal character modulo `N` is `μ(N)`.
private lemma gaussSum_one_eq_moebius :
    gaussSum (1 : DirichletCharacter ℂ N) ZMod.stdAddChar = (ArithmeticFunction.moebius N : ℂ) := by
  rw [← MetaMathlibExt.ramanujanSum_one, MetaMathlibExt.ramanujanSum, gaussSum]
  refine (Fintype.sum_of_injective _ Units.val_injective _ _ (fun a ha => ?_) fun u => ?_).symm
  · rw [MulChar.map_nonunit _ fun h => ha ⟨h.unit, h.unit_spec⟩, zero_mul]
  · rw [MulChar.one_apply u.isUnit, one_mul, Int.cast_one, mul_one]

-- The limit in `tendsto_apply_shift` for a form with `a₁ = 1`: `e(-a⁻¹ / N)` when `a` is a unit
-- modulo `N`, and `0` otherwise.
private noncomputable def cuspPhase (a : ZMod N) : ℂ :=
  if IsUnit a then ZMod.stdAddChar (-a⁻¹) else 0

-- `∑_a χ̂(a) cuspPhase(a) = g(χ)²`, for every character `χ` modulo `N`.
private lemma sum_dft_mul_cuspPhase (χ : DirichletCharacter ℂ N) :
    ∑ a, ZMod.dft χ a * cuspPhase a = gaussSum χ ZMod.stdAddChar ^ 2 := by
  have hunits : gaussSum χ ZMod.stdAddChar =
      ∑ u : (ZMod N)ˣ, χ u * ZMod.stdAddChar (u : ZMod N) := by
    rw [gaussSum]
    refine (Fintype.sum_of_injective _ Units.val_injective _ _ (fun a ha => ?_) fun _ => rfl).symm
    rw [MulChar.map_nonunit _ fun h => ha ⟨h.unit, h.unit_spec⟩, zero_mul]
  have hphase : ∑ a, ZMod.dft χ a * cuspPhase a =
      ∑ u : (ZMod N)ˣ, ZMod.dft χ u * ZMod.stdAddChar (-(u : ZMod N)⁻¹) := by
    refine (Fintype.sum_of_injective _ Units.val_injective _ _ (fun a ha => ?_) fun u => ?_).symm
    · rw [cuspPhase, ite_eq_right fun h => ha ⟨h.unit, h.unit_spec⟩, mul_zero]
    · rw [cuspPhase, ite_eq_left u.isUnit]
  rw [hphase, sq]
  nth_rw 1 [hunits]
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.neg _)) _ _ fun u => ?_
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, ← Units.val_neg,
    gaussSum_mulShift_eq, Equiv.trans_apply, Equiv.inv_apply, Equiv.neg_apply, ZMod.inv_coe_unit,
    ← Units.val_neg, MulChar.inv_apply, Ring.inverse_unit, inv_neg]
  ring

end GaussSums

section Cusps

variable {N : ℕ} [NeZero N] {k : ℤ}

-- `z ↦ z + a / N`.
private noncomputable def shift (a : ZMod N) (z : ℍ) : ℍ := ((a.val : ℝ) / N) +ᵥ z

-- `e(m (z + a / N)) = e(a m / N) e(z)ᵐ`.
private lemma qParam_shift (a : ZMod N) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 (shift a z) ^ m =
      ZMod.stdAddChar (a * (m : ZMod N)) * Function.Periodic.qParam 1 z ^ m := by
  rw [mul_comm a, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← mul_pow, shift, coe_vadd,
    Function.Periodic.qParam, Function.Periodic.qParam, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

-- `∑_a χ̂(a) f(z + a / N) = N ∑ χ(n) aₙ qⁿ`.
private lemma hasSum_dft_mul_shift (f : CuspForm 𝒮ℒ k) (χ : DirichletCharacter ℂ N) (z : ℍ) :
    HasSum (fun n : ℕ => (N : ℂ) * χ n * (qExpansion 1 f).coeff n *
      Function.Periodic.qParam 1 z ^ n) (∑ a, ZMod.dft χ a * f (shift a z)) := by
  have h (a : ZMod N) (_ : a ∈ Finset.univ) :=
    (ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL (shift a z)).mul_left
      (ZMod.dft χ a)
  refine (hasSum_sum h).congr_fun fun n => ?_
  have hχ : ∑ a, ZMod.dft χ a * ZMod.stdAddChar (a * (n : ZMod N)) = N * χ n := by
    have h := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (-(n : ZMod N))
    rw [ZMod.dft_apply] at h
    simpa only [mul_neg, neg_neg, smul_eq_mul, mul_comm (ZMod.dft χ _)] using h
  rw [← hχ, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qParam_shift]
  ring

-- For `a` modulo `N`: `N = g h` and `a = g r` with `g = gcd(a, N)`, a matrix `!![r, b; h, d]` of
-- determinant `1`, and `d = a⁻¹` when `g = 1`.
private lemma exists_cusp_data (a : ZMod N) :
    ∃ g h r d : ℕ, ∃ b : ℤ, 0 < g ∧ 0 < h ∧ N = g * h ∧ a.val = g * r ∧
      (r : ℤ) * d - b * h = 1 ∧ (g = 1 ↔ IsUnit a) ∧ (g = 1 → d = a⁻¹.val) := by
  set g := Nat.gcd a.val N with hgdef
  have hN := NeZero.pos N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hh : 0 < N / g := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)) hg
  have : NeZero (N / g) := ⟨hh.ne'⟩
  set r := a.val / g with hrdef
  set d := ((r : ZMod (N / g))⁻¹).val with hddef
  have hinv : (r : ZMod (N / g)) * d = 1 := by
    rw [hddef, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one _ (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨b, hb⟩ : ((N / g : ℕ) : ℤ) ∣ (r : ℤ) * d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hinv
  refine ⟨g, N / g, r, d, b, hg, hh, (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm, by linarith, ?_, fun h1 => ?_⟩
  · simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val N).symm
  · have key : ∀ m s : ℕ, m = N → s = a.val → ((s : ZMod m)⁻¹).val = a⁻¹.val := by
      rintro m s rfl rfl
      rw [ZMod.natCast_zmod_val]
    exact key _ _ (by rw [h1, Nat.div_one]) (by rw [hrdef, h1, Nat.div_one])

-- `f(a / N - 1 / (N² z)) = (g N z)ᵏ f(g² z - d / h)`.
private lemma apply_shift_frickeGL_smul (f : CuspForm 𝒮ℒ k) (a : ZMod N) {g h r d : ℕ} {b : ℤ}
    (hg : 0 < g) (hh : 0 < h) (hN : N = g * h) (ha : a.val = g * r)
    (hdet : (r : ℤ) * d - b * h = 1) (z : ℍ) :
    f (shift a (frickeGL (N ^ 2) • z)) =
      ((g : ℂ) * N * z) ^ k * f ((-((d : ℝ) / h)) +ᵥ (heckeDiagMatrix (g ^ 2) • z)) := by
  set γ : SL(2, ℤ) := ⟨!![(r : ℤ), b; (h : ℤ), (d : ℤ)], by rw [det_fin_two_of]; exact hdet⟩
  set w : ℍ := (-((d : ℝ) / h)) +ᵥ (heckeDiagMatrix (g ^ 2) • z) with hw
  have hγ : SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hval : (SpecialLinearGroup.mapGL ℝ γ).val = !![(r : ℝ), (b : ℝ); (h : ℝ), (d : ℝ)] := by
    change γ.val.map (algebraMap ℤ ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ]
  have hpos : 0 < (SpecialLinearGroup.mapGL ℝ γ).det.val := by
    rw [Subgroup.HasDetOne.det_eq hγ, Units.val_one]
    exact one_pos
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hz := ne_zero z
  have hwc : (w : ℂ) = -((d : ℂ) / h) + (g : ℂ) ^ 2 * z := by
    rw [hw, coe_vadd, coe_heckeDiagMatrix_smul (pow_ne_zero 2 hg.ne')]
    push_cast
    ring
  have hden : denom (SpecialLinearGroup.mapGL ℝ γ) w = (g : ℂ) * N * z := by
    rw [denom, hval]
    change ((h : ℝ) : ℂ) * (w : ℂ) + ((d : ℝ) : ℂ) = _
    rw [hwc, hN]
    push_cast
    field_simp
    ring
  have hsmul : shift a (frickeGL (N ^ 2) • z) = SpecialLinearGroup.mapGL ℝ γ • w := by
    apply UpperHalfPlane.ext
    rw [shift, coe_vadd, coe_frickeGL_smul, coe_smul_of_det_pos hpos, hden, num, hval]
    change _ = (((r : ℝ) : ℂ) * (w : ℂ) + ((b : ℝ) : ℂ)) / _
    rw [hwc, ha, hN]
    have hdet' : (r : ℂ) * d - b * h = 1 := by exact_mod_cast hdet
    push_cast
    field_simp
    linear_combination hdet'
  rw [hsmul, SlashInvariantForm.slash_action_eqn'' f hγ, hden]

-- `f(z) / q → a₁`: `f(z) = q φ(q)` with `φ → a₁` at `0`.
private lemma exists_eq_qParam_mul (f : CuspForm 𝒮ℒ k) :
    ∃ φ : ℂ → ℂ, Tendsto φ (𝓝 0) (𝓝 ((qExpansion 1 f).coeff 1)) ∧
      ∀ z : ℍ, f z = Function.Periodic.qParam 1 z * φ (Function.Periodic.qParam 1 z) := by
  refine ⟨dslope (cuspFunction 1 f) 0, ?_, fun z => ?_⟩
  · have h := continuousAt_dslope_same.mpr (ModularFormClass.analyticAt_cuspFunction_zero f one_pos
      one_mem_strictPeriods_SL).differentiableAt
    simpa [ContinuousAt, qExpansion_coeff] using h
  · have h := sub_smul_dslope (cuspFunction 1 f) 0 (Function.Periodic.qParam 1 z)
    rw [CuspFormClass.cuspFunction_apply_zero f one_pos one_mem_strictPeriods_SL, sub_zero,
      sub_zero, smul_eq_mul,
      SlashInvariantFormClass.eq_cuspFunction f z one_mem_strictPeriods_SL one_ne_zero] at h
    exact h.symm

-- As `Im z → ∞`, `f(a / N - 1 / (N² z)) / ((N z)ᵏ q)` tends to `cuspPhase a * a₁`.
private lemma tendsto_apply_shift (f : CuspForm 𝒮ℒ k) (a : ZMod N) :
    Tendsto (fun z : ℍ => f (shift a (frickeGL (N ^ 2) • z)) /
      (((N : ℂ) * z) ^ k * Function.Periodic.qParam 1 z)) atImInfty
      (𝓝 (cuspPhase a * (qExpansion 1 f).coeff 1)) := by
  obtain ⟨g, h, r, d, b, hg, hh, hN, ha, hdet, hunit, hd⟩ := exists_cusp_data a
  obtain ⟨φ, hφ, hfφ⟩ := exists_eq_qParam_mul f
  set e : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * d / h)) with he
  have hq (z : ℍ) : Function.Periodic.qParam 1
      (((-((d : ℝ) / h)) +ᵥ (heckeDiagMatrix (g ^ 2) • z) : ℍ) : ℂ) =
        e * Function.Periodic.qParam 1 z ^ (g ^ 2) := by
    rw [coe_vadd, coe_heckeDiagMatrix_smul (pow_ne_zero 2 hg.ne'), Function.Periodic.qParam,
      Function.Periodic.qParam, ← Complex.exp_nat_mul, he, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase : (g : ℂ) ^ k * e * 0 ^ (g ^ 2 - 1) = cuspPhase a := by
    by_cases h1 : g = 1
    · have hNh : h = N := by rw [hN, h1, one_mul]
      rw [cuspPhase, ite_eq_left (hunit.mp h1), AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply,
        ZMod.toCircle_apply, he, hd h1, hNh, h1, ← Complex.exp_neg]
      simp
    · have hg2 : g ^ 2 - 1 ≠ 0 := by
        have : 2 ≤ g := by omega
        exact Nat.sub_ne_zero_of_lt (by nlinarith)
      rw [cuspPhase, ite_eq_right (mt hunit.mpr h1), zero_pow hg2, mul_zero]
  have hq0 : Tendsto (fun z : ℍ => Function.Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have hw : Tendsto (fun z : ℍ => e * Function.Periodic.qParam 1 (z : ℂ) ^ (g ^ 2)) atImInfty
      (𝓝 0) := by
    have h0 := (hq0.pow (g ^ 2)).const_mul e
    rwa [zero_pow (pow_pos hg 2).ne', mul_zero] at h0
  rw [← hphase]
  refine (((hq0.pow (g ^ 2 - 1)).const_mul ((g : ℂ) ^ k * e)).mul (hφ.comp hw)).congr fun z => ?_
  have hq1 := Function.Periodic.qParam_ne_zero (h := 1) (z : ℂ)
  have hNz : (N : ℂ) * z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ne_zero z)
  rw [apply_shift_frickeGL_smul f a hg hh hN ha hdet z, hfφ, hq, mul_assoc (g : ℂ), mul_zpow,
    eq_div_iff (mul_ne_zero (zpow_ne_zero k hNz) hq1), Function.comp_apply]
  have hpow : Function.Periodic.qParam 1 (z : ℂ) ^ (g ^ 2) =
      Function.Periodic.qParam 1 (z : ℂ) ^ (g ^ 2 - 1) * Function.Periodic.qParam 1 (z : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (pow_pos hg 2)]
  generalize φ _ = y
  rw [hpow]
  ring

-- As `Im z → ∞`, `F_χ(-1 / (N² z)) / ((N z)ᵏ q)` tends to `g(χ)² a₁`.
private lemma tendsto_sum_dft_mul (f : CuspForm 𝒮ℒ k) (χ : DirichletCharacter ℂ N) :
    Tendsto (fun z : ℍ => (∑ a, ZMod.dft χ a * f (shift a (frickeGL (N ^ 2) • z))) /
      (((N : ℂ) * z) ^ k * Function.Periodic.qParam 1 z)) atImInfty
      (𝓝 (gaussSum χ ZMod.stdAddChar ^ 2 * (qExpansion 1 f).coeff 1)) := by
  rw [← sum_dft_mul_cuspPhase, Finset.sum_mul]
  simp_rw [Finset.sum_div, mul_div_assoc, mul_assoc]
  exact tendsto_finsetSum _ fun a _ => by
    simpa only [mul_assoc] using (tendsto_apply_shift f a).const_mul (ZMod.dft χ a)

end Cusps

/-- **A cusp form of level one is not its own twist.** Let $k$ be an integer and let
$f = \sum_{n \ge 0} a_n q^n$, with $q = e^{2\pi i z}$, be a cusp form of weight $k$ for
$\mathrm{SL}_2(\mathbb{Z})$ with $a_1 \ne 0$. Let $\chi$ be a primitive Dirichlet character modulo
$N > 1$, of any order, extended by $0$ to the integers not prime to $N$. Then there is a natural
number $n$ prime to $N$ with $\chi(n) \ne 1$ and $a_n \ne 0$. So $\chi(n) a_n \ne a_n$, and the
twist $\sum_n \chi(n) a_n q^n$ differs from $f$ at a coefficient prime to $N$.

Source: A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of
$W$-operators*, Inventiones Mathematicae (1978), for twists of newforms. The form stated here, for
any cusp form of level one with $a_1 \ne 0$, and its proof, which compares expansions at the points
$a/N$, are formalized here. -/
theorem exists_coprime_apply_ne_one_and_coeff_ne_zero {k : ℤ} {f : CuspForm 𝒮ℒ k}
    (hf : (qExpansion 1 f).coeff 1 ≠ 0) {N : ℕ} (hN : 1 < N) {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ∃ n : ℕ, n.Coprime N ∧ χ n ≠ 1 ∧ (qExpansion 1 f).coeff n ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  by_contra! h
  have hsum (z : ℍ) : ∑ a, ZMod.dft χ a * f (shift a z) =
      ∑ a, ZMod.dft (1 : DirichletCharacter ℂ N) a * f (shift a z) := by
    refine (hasSum_dft_mul_shift f χ z).unique
      ((hasSum_dft_mul_shift f 1 z).congr_fun fun n => ?_)
    by_cases hn : n.Coprime N
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hn)]
      by_cases h1 : χ n = 1
      · rw [h1]
      · rw [h n hn h1, mul_zero, mul_zero]
    · have hn' := mt (ZMod.isUnit_iff_coprime n N).mp hn
      rw [MulChar.map_nonunit χ hn', MulChar.map_nonunit _ hn']
  have hlim := tendsto_sum_dft_mul f χ
  simp_rw [hsum] at hlim
  have hgauss := congrArg norm
    (mul_right_cancel₀ hf (tendsto_nhds_unique hlim (tendsto_sum_dft_mul f 1)))
  rw [norm_pow, norm_pow, DirichletCharacter.norm_gaussSum_stdAddChar hχ,
    Real.sq_sqrt (Nat.cast_nonneg N), gaussSum_one_eq_moebius, Complex.norm_intCast] at hgauss
  have hμ : |((ArithmeticFunction.moebius N : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hN1 : (N : ℝ) ≤ 1 := hgauss.trans_le (pow_le_one₀ (abs_nonneg _) hμ)
  exact hN.not_ge (by exact_mod_cast hN1)

-- If the coefficient operator `T_p` sends `a` to `0`, then `aₙ = 0` whenever `p` has an odd
-- exponent in `n`.
private lemma eq_zero_of_coeffHeckeT_eq_zero {k : ℤ} {p : ℕ} (hp : p.Prime) {a : ℕ → ℂ}
    (h : ∀ n, coeffHeckeT k p a n = 0) {m : ℕ} (hm : ¬ p ∣ m) (j : ℕ) :
    a (p ^ (2 * j + 1) * m) = 0 := by
  induction j with
  | zero =>
    have h0 := h m
    rw [coeffHeckeT_of_not_dvd k hm] at h0
    rwa [mul_zero, zero_add, pow_one, mul_comm]
  | succ j ih =>
    have h0 := h (p ^ (2 * j + 2) * m)
    have hdiv : p ^ (2 * j + 2) * m / p = p ^ (2 * j + 1) * m := by
      rw [pow_succ' p (2 * j + 1), mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [coeffHeckeT_of_dvd k (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m), hdiv, ih, mul_zero,
      add_zero] at h0
    rwa [show p ^ (2 * (j + 1) + 1) * m = p ^ (2 * j + 2) * m * p by ring]

/-- **A Hecke eigenform of level one has no quadratic self-twist.** Let $k$ be an integer and let
$f = \sum_{n \ge 0} a_n q^n$, with $q = e^{2\pi i z}$, be a nonzero cusp form of weight $k$ for
$\mathrm{SL}_2(\mathbb{Z})$ that is an eigenvector of the Hecke operator $T_p$ for every prime $p$,
where $(T_p f)(z) = p^{-1} \sum_{j=0}^{p-1} f((z + j)/p) + p^{k-1} f(pz)$. Let $\chi$ be a
primitive quadratic Dirichlet character modulo $N > 1$: its values lie in $\{0, 1, -1\}$. Then there
is a prime $p$ not dividing $N$ with $\chi(p) \ne 1$ and $a_p \ne 0$. So $\chi(p) a_p \ne a_p$ for
this $p$.

Source: A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of
$W$-operators*, Inventiones Mathematicae (1978), for twists of newforms. The statement at level one
is formalized here from the result for any cusp form of level one with $a_1 \ne 0$. -/
theorem exists_prime_apply_ne_one_and_coeff_ne_zero {k : ℤ} {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0)
    (hT : ∀ p : ℕ, p.Prime → ∃ c : ℂ, ModularForm.heckeT k p ⇑f = c • ⇑f) {N : ℕ} (hN : 1 < N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime N ∧ χ p ≠ 1 ∧ (qExpansion 1 f).coeff p ≠ 0 := by
  by_contra! h
  choose! c hc using hT
  have hcoeff (p : ℕ) (hp : p.Prime) := (ModularFormClass.heckeT_eq_smul_iff f
    one_mem_strictPeriods_SL hp.ne_zero (c p)).mp (hc p hp)
  simp only [funext (ModularFormClass.qCoeff_eq ⇑f)] at hcoeff
  have h1 : (qExpansion 1 f).coeff 1 ≠ 0 := fun h0 => hf <| by
    have hzero : qExpansion 1 ⇑f = 0 := PowerSeries.ext fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · exact CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
      · exact ModularForm.eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero k 1 _ c
          (fun p hp _ => hcoeff p hp) (fun p hp hp1 => absurd (Nat.dvd_one.mp hp1) hp.ne_one)
          h0 n hn
    have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
    exact DFunLike.coe_injective ((qExpansion_eq_zero_iff one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).mp hzero)
  obtain ⟨n, hn, hχn, han⟩ := exists_coprime_apply_ne_one_and_coeff_ne_zero h1 hN hχ
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact han (CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL)
  refine hχn ?_
  rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.cast_prod, map_prod]
  refine Finset.prod_eq_one fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p.Coprime N := hn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.cast_pow, map_pow]
  by_cases hp1 : χ p = 1
  · rw [hp1, one_pow]
  have hp2 : χ p = -1 := by
    rcases hquad p with h0 | h0 | h0
    · exact absurd h0 (((ZMod.isUnit_iff_coprime p N).mpr hpN).map χ).ne_zero
    · exact absurd h0 hp1
    · exact h0
  rcases Nat.even_or_odd (n.factorization p) with he | ⟨j, hj⟩
  · rw [hp2, he.neg_one_pow]
  · have hcp : c p = 0 := by
      have h0 := hcoeff p hpp 1
      rw [coeffHeckeT_of_not_dvd k hpp.not_dvd_one, one_mul, h p hpp hpN hp1] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right h1
    have hfac : p ^ (2 * j + 1) * (n / p ^ n.factorization p) = n := by
      rw [← hj, Nat.ordProj_mul_ordCompl_eq_self]
    refine absurd ?_ han
    rw [← hfac]
    exact eq_zero_of_coeffHeckeT_eq_zero hpp (fun m => by rw [hcoeff p hpp m, hcp, zero_mul])
      (Nat.not_dvd_ordCompl hpp hn0) j

end CuspForm

end
