/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

/-!
# Torsion of `y² = x³ + λ²/4` over `ℚ(ζ₃)`

This module proves `MetaMathlibExt.eisensteinTwist_torsion`.

The proof uses the `2`-adic valuation `v` of `K = ℚ(ζ₃)`, where `2` is inert with residue field
of order `4`. The steps are:

* there is no point of order `2`, since `v(x³) = v(λ²/4) = 2` is impossible;
* the kernel of reduction modulo `2` (points with `v(x) < 0`) has no point of odd order: the
  duplication formula raises the order of the pole of `x` by exactly `2`, so halving a point of
  odd order gives an infinite descent;
* for a point `P` that is integral at `2`, `2P ≡ -P` modulo `2` (every nonzero residue class has
  cube `1`), so `3P` lies in the kernel of reduction;
* the `3`-torsion points are `O` and `(0, ±λ/2)`, because `x³ = -λ²` would make `λ` a cube,
  contradicting that its norm is prime.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField

section Helpers

open IsDedekindDomain WithZero

section NF

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private lemma finrank_eq_two : Module.finrank ℤ (𝓞 K) = 2 := by
  rw [RingOfIntegers.rank,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))]
  decide

private lemma norm_two : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
  have : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := by simp
  rw [this, Algebra.norm_algebraMap, finrank_eq_two]
  norm_num

private lemma card_quot_two : Nat.card (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = 4 := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton, norm_two]
  rfl

private lemma eta_cube : (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger ^ 3 = 1 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_cube_eq_one

private lemma eta_sq_add :
    (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger ^ 2 +
      (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger + 1 = 0 := by
  have h1 : (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger ≠ 1 :=
    (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot.ne_one (by norm_num)
  have h : ((IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1) *
      ((IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger ^ 2 +
        (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger + 1) = 0 := by
    linear_combination (eta_cube (K := K))
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1)

/-- Every nonzero class modulo `2` has cube `1`. -/
private lemma cube_sub_one_mem (r : 𝓞 K) (hr : r ∉ Ideal.span {(2 : 𝓞 K)}) :
    r ^ 3 - 1 ∈ Ideal.span {(2 : 𝓞 K)} := by
  classical
  set I := Ideal.span {(2 : 𝓞 K)}
  set q := Ideal.Quotient.mk I
  have hfin : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card_quot_two]; norm_num)
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  have hcard : Fintype.card (𝓞 K ⧸ I) = 4 := by rw [← Nat.card_eq_fintype_card, card_quot_two]
  have hnt : Nontrivial (𝓞 K ⧸ I) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  set e := q (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger
  have h2 : (2 : 𝓞 K ⧸ I) = 0 := by
    rw [← map_ofNat q 2]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have he3 : e ^ 3 = 1 := by rw [← map_pow, eta_cube, map_one]
  have he2 : e ^ 2 + e + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one q, ← map_add, eta_sq_add, map_zero]
  have h10 : (1 : 𝓞 K ⧸ I) ≠ 0 := one_ne_zero
  have he0 : e ≠ 0 := by
    intro h; apply h10; rw [← he3, h]; ring
  have he10 : e + 1 ≠ 0 := by
    intro h; apply h10; linear_combination (-e) * h + he2
  have he1 : e ≠ 1 := by
    intro h; apply he10; rw [h]; linear_combination h2
  have hmem : q r ∈ ({0, 1, e, e + 1} : Finset (𝓞 K ⧸ I)) := by
    have hS : ({0, 1, e, e + 1} : Finset (𝓞 K ⧸ I)) = Finset.univ := by
      have n3 : e ∉ ({e + 1} : Finset (𝓞 K ⧸ I)) := by
        simp only [Finset.mem_singleton]
        exact fun h => h10 (by linear_combination -h)
      have n2 : (1 : 𝓞 K ⧸ I) ∉ ({e, e + 1} : Finset (𝓞 K ⧸ I)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨he1.symm, fun h => he0 (by linear_combination -h)⟩
      have n1 : (0 : 𝓞 K ⧸ I) ∉ ({1, e, e + 1} : Finset (𝓞 K ⧸ I)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h10.symm, he0.symm, he10.symm⟩
      apply Finset.eq_univ_of_card
      rw [hcard, Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
        Finset.card_pair (fun h => n3 (Finset.mem_singleton.2 h))]
    rw [hS]; exact Finset.mem_univ _
  have hq0 : q r ≠ 0 := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.1 h)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact absurd h hq0
  · rw [h]; ring
  · rw [h, he3]; ring
  · rw [h]; linear_combination he3 + 3 * he2 - h2

private lemma quot_two_nontrivial : Nontrivial (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) := by
  have hfin : Finite (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) :=
    Nat.finite_of_card_ne_zero (by rw [card_quot_two]; norm_num)
  exact Finite.one_lt_card_iff_nontrivial.1 (by rw [card_quot_two]; norm_num)

private lemma one_notMem_two : (1 : 𝓞 K) ∉ Ideal.span {(2 : 𝓞 K)} := by
  have := quot_two_nontrivial (K := K)
  intro h
  exact one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 h)

private lemma isPrime_two : (Ideal.span {(2 : 𝓞 K)}).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun h => one_notMem_two (K := K) (h ▸ Submodule.mem_top), ?_⟩
  intro x y hxy
  by_contra hc
  push Not at hc
  have hx := cube_sub_one_mem x hc.1
  have hy := cube_sub_one_mem y hc.2
  apply one_notMem_two (K := K)
  have h1 : (x * y) ^ 3 ∈ Ideal.span {(2 : 𝓞 K)} := Ideal.pow_mem_of_mem _ hxy 3 (by norm_num)
  have h2 : (x ^ 3 - 1) * y ^ 3 + (y ^ 3 - 1) ∈ Ideal.span {(2 : 𝓞 K)} :=
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) hy
  have := Ideal.sub_mem _ h1 h2
  convert this using 1
  ring

/-- The prime `2 𝓞_K` as a point of the height-one spectrum. -/
private noncomputable def v2 : HeightOneSpectrum (𝓞 K) :=
  ⟨Ideal.span {(2 : 𝓞 K)}, isPrime_two, by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero⟩

private lemma v2_two : (v2 (K := K)).valuation K 2 = exp (-1) := by
  rw [← map_ofNat (algebraMap (𝓞 K) K) 2, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ two_ne_zero rfl]

private lemma v2_cube (z : K) (hz : (v2 (K := K)).valuation K z = 1) :
    (v2 (K := K)).valuation K (z ^ 3 - 1) < 1 := by
  obtain ⟨n, d, hnd⟩ := (v2 (K := K)).exists_primeCompl_mul_eq_of_integer z hz.le
  have hd : (v2 (K := K)).valuation K (algebraMap (𝓞 K) K d) = 1 :=
    (v2 (K := K)).valuation_eq_one_iff_notMem.2 d.2
  have hn : (v2 (K := K)).valuation K (algebraMap (𝓞 K) K n) = 1 := by
    rw [← hnd, map_mul, hz, hd, one_mul]
  have hn' : n ∉ Ideal.span {(2 : 𝓞 K)} := (v2 (K := K)).valuation_eq_one_iff_notMem.1 hn
  have hmem : n ^ 3 - (d : 𝓞 K) ^ 3 ∈ Ideal.span {(2 : 𝓞 K)} := by
    have := Ideal.sub_mem _ (cube_sub_one_mem n hn') (cube_sub_one_mem (d : 𝓞 K) d.2)
    convert this using 1
    ring
  have hlt : (v2 (K := K)).valuation K (algebraMap (𝓞 K) K (n ^ 3 - (d : 𝓞 K) ^ 3)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hmem
  have hd0 : algebraMap (𝓞 K) K d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd
    exact zero_ne_one hd
  have : z ^ 3 - 1 = algebraMap (𝓞 K) K (n ^ 3 - (d : 𝓞 K) ^ 3) / (algebraMap (𝓞 K) K d) ^ 3 := by
    rw [map_sub, map_pow, map_pow, ← hnd]
    field_simp
  rw [this, map_div₀, map_pow, hd, one_pow, div_one]
  exact hlt

private lemma lam_notMem (lam : 𝓞 K) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) :
    lam ∉ Ideal.span {(2 : 𝓞 K)} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨c, rfl⟩
  rw [map_mul, norm_two] at hN
  have h4 : (4 : ℤ) ∣ (ℓ : ℤ) := ⟨_, hN.symm⟩
  have h2 : 2 ∣ ℓ := Int.natCast_dvd_natCast.1 (dvd_trans ⟨2, by norm_num⟩ h4)
  rcases hℓ.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  · rw [← h] at h4
    norm_num at h4

private lemma v2_lam (lam : 𝓞 K) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) :
    (v2 (K := K)).valuation K (lam : K) = 1 :=
  (v2 (K := K)).valuation_eq_one_iff_notMem.2 (lam_notMem lam ℓ hℓ hN)

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma not_cube (lam : 𝓞 K) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) (x : K) :
    x ^ 3 ≠ -(lam : K) ^ 2 := by
  intro hx
  have hL0 : (lam : K) ≠ 0 := by
    intro h
    have : lam = 0 := RingOfIntegers.ext (by rw [h]; simp)
    rw [this, Algebra.norm_zero] at hN
    exact hℓ.ne_zero (by exact_mod_cast hN.symm)
  have hc : (x ^ 2 / (lam : K)) ^ 3 = (lam : K) := by
    rw [div_pow, ← pow_mul, show x ^ (2 * 3) = (x ^ 3) ^ 2 by ring, hx]
    field_simp
  have hci : IsIntegral ℤ (x ^ 2 / (lam : K)) :=
    IsIntegral.of_pow (n := 3) (by norm_num) (by rw [hc]; exact RingOfIntegers.isIntegral_coe lam)
  obtain ⟨c, hc'⟩ : ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = x ^ 2 / (lam : K) :=
    ⟨⟨_, (mem_integralClosure_iff ℤ K).2 hci⟩, rfl⟩
  have hc3 : c * c * c = lam := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, hc']
    exact (by ring : x ^ 2 / (lam : K) * (x ^ 2 / (lam : K)) * (x ^ 2 / (lam : K)) =
      (x ^ 2 / (lam : K)) ^ 3).trans hc
  rw [← hc3, map_mul, map_mul] at hN
  have hk : (Algebra.norm ℤ c).natAbs ^ 3 = ℓ := by
    have := congrArg Int.natAbs hN
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [← this]
    ring
  have hd : (Algebra.norm ℤ c).natAbs ∣ ℓ :=
    ⟨(Algebra.norm ℤ c).natAbs ^ 2, by rw [← hk]; ring⟩
  rcases hℓ.eq_one_or_self_of_dvd _ hd with h1 | h1
  · rw [h1] at hk
    exact hℓ.one_lt.ne (by simpa using hk)
  · rw [h1] at hk
    have h2 := hℓ.two_le
    have : 4 * ℓ ≤ ℓ ^ 3 :=
      calc 4 * ℓ = 2 * 2 * ℓ := by ring
        _ ≤ ℓ * ℓ * ℓ := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) le_rfl
        _ = ℓ ^ 3 := by ring
    omega

end NF

section ZM

private lemma zm_cases (a : ℤᵐ⁰) : a = 0 ∨ ∃ n : ℤ, a = exp n := by
  rcases eq_or_ne a 0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨log a, (exp_log h).symm⟩

private lemma zm_mul_lt_one {a b : ℤᵐ⁰} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 := by
  rcases zm_cases b with rfl | ⟨n, rfl⟩
  · simp
  rcases zm_cases a with rfl | ⟨m, rfl⟩
  · simp
  rw [← exp_zero, exp_lt_exp] at ha
  rw [← exp_zero, exp_le_exp] at hb
  rw [← exp_add, ← exp_zero, exp_lt_exp]
  omega

private lemma zm_mul_lt_one' {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]
  exact zm_mul_lt_one hb ha

private lemma zm_one_lt_inv {a : ℤᵐ⁰} (h0 : a ≠ 0) (ha : a < 1) : 1 < 1 / a := by
  rcases zm_cases a with rfl | ⟨m, rfl⟩
  · exact absurd rfl h0
  rw [← exp_zero, exp_lt_exp] at ha
  rw [← exp_zero, ← exp_sub, exp_lt_exp]
  omega

private lemma zm_one_lt_sq {a : ℤᵐ⁰} (ha : 1 < a) : 1 < a ^ 2 := by
  rcases zm_cases a with rfl | ⟨m, rfl⟩
  · simp at ha
  rw [← exp_zero, exp_lt_exp] at ha
  rw [← exp_nsmul, ← exp_zero, exp_lt_exp, nsmul_eq_mul]
  push_cast
  omega

end ZM

section Curve

open WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- The curve `y² = x³ + D`. -/
private abbrev Wc (D : F) : WeierstrassCurve F := ⟨0, 0, 0, 0, D⟩

private lemma wc_eqn {D x y : F} (h : (Wc D).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + D := by
  have := (equation_iff x y).1 h.1
  simpa using this

private lemma wc_negY (D x y : F) : (Wc D).toAffine.negY x y = -y := by
  simp

private lemma two_ne_zero_of_val {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) : (2 : F) ≠ 0 := by
  intro h
  rw [h, map_zero] at hV2
  exact exp_ne_zero hV2.symm

private lemma val_four {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) : V 4 = exp (-2) := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, hV2, ← exp_add]
  norm_num

private lemma val_two_lt {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) : V 2 < 1 := by
  rw [hV2, ← exp_zero, exp_lt_exp]
  norm_num

private lemma val_three_le {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) : V 3 ≤ 1 := by
  rw [show (3 : F) = 2 + 1 by norm_num]
  exact V.map_add_le (val_two_lt hV2).le (by rw [map_one])

private lemma val_cube_ne (V : Valuation F ℤᵐ⁰) (x : F) : V (x ^ 3) ≠ exp 2 := by
  rw [map_pow]
  rcases zm_cases (V x) with h | ⟨n, h⟩
  · rw [h, zero_pow (by norm_num)]
    exact exp_ne_zero.symm
  · rw [h, ← exp_nsmul, Ne, exp_inj, nsmul_eq_mul]
    push_cast
    omega

/-- The duplication formula on `y² = x³ + L²/4`. -/
private lemma dbl [DecidableEq F] {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1))
    {D M L x y x1 y1 : F} (hD : D = M ^ 2) (hLM : L = 2 * M)
    {h : (Wc D).toAffine.Nonsingular x y} {h1 : (Wc D).toAffine.Nonsingular x1 y1}
    (hP : (Point.some x y h : (Wc D).toAffine.Point) + .some x y h = .some x1 y1 h1) :
    y ≠ 0 ∧ x1 * (4 * x ^ 3 + L ^ 2) = x * (x ^ 3 - 2 * L ^ 2) ∧
      y1 = -(3 * x ^ 2 / (2 * y) * (x1 - x) + y) := by
  have h2 := two_ne_zero_of_val hV2
  have hy : y ≠ (Wc D).toAffine.negY x y := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at hP
    exact Point.some_ne_zero h1 hP.symm
  have hy0 : y ≠ 0 := by
    intro h0
    apply hy
    rw [wc_negY, h0, neg_zero]
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq] at hP
  obtain ⟨hx1, hy1⟩ := hP
  have hs : (Wc D).toAffine.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [slope_of_Y_ne rfl hy, wc_negY]
    simp only [mul_zero, add_zero, zero_mul, sub_zero]
    ring
  have hx1' : x1 = (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x := by
    rw [← hx1, hs]
    simp only [addX, zero_mul, add_zero, sub_zero]
    ring
  refine ⟨hy0, ?_, ?_⟩
  · have he := wc_eqn h
    rw [hD] at he
    have he4 : 4 * y ^ 2 = 4 * x ^ 3 + L ^ 2 := by rw [hLM]; linear_combination 4 * he
    have hsq : (3 * x ^ 2 / (2 * y)) ^ 2 * (4 * y ^ 2) = 9 * x ^ 4 := by
      field_simp
      ring
    rw [hx1']
    linear_combination hsq - (3 * x ^ 2 / (2 * y)) ^ 2 * he4
  · rw [← hy1, hs, hx1']
    simp only [addY, negAddY, negY, addX, zero_mul, add_zero, sub_zero]
    ring

private lemma val_M {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) {M L : F} (hLM : L = 2 * M)
    (hL : V L = 1) : V M = exp 1 := by
  rw [hLM, map_mul, hV2] at hL
  rw [eq_inv_of_mul_eq_one_right hL, ← exp_neg, neg_neg]

private lemma no_two_tors [DecidableEq F] {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1))
    {D M L : F} (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1)
    (P : (Wc D).toAffine.Point) (hP : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    by_cases hy : y = (Wc D).toAffine.negY x y
    · have h2 := two_ne_zero_of_val hV2
      rw [wc_negY] at hy
      have hy0 : y = 0 := by
        have : 2 * y = 0 := by linear_combination hy
        exact (mul_eq_zero.1 this).resolve_left h2
      have he := wc_eqn h
      rw [hy0, hD] at he
      have hx : x ^ 3 = -M ^ 2 := by linear_combination -he
      apply val_cube_ne V x
      rw [hx, Valuation.map_neg, map_pow, val_M hV2 hLM hL, ← exp_nsmul]
      rfl
    · rw [Point.add_self_of_Y_ne hy] at hP
      exact Point.some_ne_zero _ hP

/-- A point of the kernel of reduction modulo `2` has no odd order. -/
private lemma no_odd_E1 [DecidableEq F] {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1))
    {D M L : F} (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1) :
    ∀ (N : ℕ) (x y : F) (h : (Wc D).toAffine.Nonsingular x y) (c : ℕ), V x = exp (N : ℤ) →
      0 < N → (2 * c + 1) • (Point.some x y h : (Wc D).toAffine.Point) = 0 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x y h c hx hN hQ
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : (Wc D).toAffine.Point, Q1 = (c + 1) • Point.some x y h :=
    ⟨_, rfl⟩
  have h2 : Q1 + Q1 = Point.some x y h := by
    rw [hQ1, ← add_nsmul, show c + 1 + (c + 1) = (2 * c + 1) + 1 by ring, succ_nsmul, hQ,
      zero_add]
  have hm : (2 * c + 1) • Q1 = 0 := by
    rw [hQ1, smul_smul, mul_comm, ← smul_smul, hQ, smul_zero]
  have hL2 : V (L ^ 2) = 1 := by rw [map_pow, hL, one_pow]
  rcases Q1 with _ | ⟨x1, y1, h1⟩
  · exact Point.some_ne_zero h (h2.symm.trans rfl)
  · obtain ⟨-, hid, -⟩ := dbl hV2 hD hLM h2
    by_cases hv1 : V x1 ≤ 1
    · have hA : V (x1 ^ 3 - 2 * L ^ 2) ≤ 1 :=
        V.map_sub_le (by rw [map_pow]; exact pow_le_one' hv1 3)
          (by rw [map_mul, hL2, mul_one]; exact (val_two_lt hV2).le)
      have hB : V (4 * x1 ^ 3 + L ^ 2) = 1 := by
        rw [V.map_add_eq_of_lt_right, hL2]
        rw [hL2, map_mul, val_four hV2, map_pow]
        exact zm_mul_lt_one (by rw [← exp_zero, exp_lt_exp]; norm_num) (pow_le_one' hv1 3)
      have := congrArg V hid
      rw [map_mul, map_mul, hB, mul_one] at this
      have hle : V x ≤ 1 := this ▸ mul_le_one' hv1 hA
      rw [hx, ← exp_zero, exp_le_exp] at hle
      omega
    · rcases zm_cases (V x1) with h0 | ⟨a, ha⟩
      · rw [h0] at hv1
        exact hv1 zero_le_one
      have ha0 : 0 < a := by
        rw [ha, ← exp_zero, exp_le_exp] at hv1
        omega
      have hx13 : V (x1 ^ 3) = exp (3 * a) := by
        rw [map_pow, ha, ← exp_nsmul, nsmul_eq_mul]
        push_cast
        rfl
      have hA : V (x1 ^ 3 - 2 * L ^ 2) = exp (3 * a) := by
        rw [V.map_sub_eq_of_lt_left, hx13]
        rw [hx13, map_mul, hV2, hL2, mul_one, exp_lt_exp]
        omega
      have hB : V (4 * x1 ^ 3 + L ^ 2) = exp (3 * a - 2) := by
        rw [V.map_add_eq_of_lt_left, map_mul, val_four hV2, hx13, ← exp_add]
        · ring_nf
        rw [map_mul, val_four hV2, hx13, ← exp_add, hL2, ← exp_zero, exp_lt_exp]
        omega
      have := congrArg V hid
      rw [map_mul, map_mul, hB, hA, ha, hx, ← exp_add, ← exp_add, exp_inj] at this
      exact ih a.toNat (by omega) x1 y1 h1 c (by rw [ha]; congr 1; omega) (by omega) hm

/-- For a point that is integral at `2`, its triple lies in the kernel of reduction. -/
private lemma three_E1 [DecidableEq F] {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1))
    {D M L : F} (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1)
    (hF : ∀ z : F, V z = 1 → V (z ^ 3 - 1) < 1) {x y : F} (h : (Wc D).toAffine.Nonsingular x y)
    (hx : V x ≤ 1) :
    3 • (Point.some x y h : (Wc D).toAffine.Point) = 0 ∨
      ∃ x3 y3 h3, 3 • (Point.some x y h : (Wc D).toAffine.Point) = .some x3 y3 h3 ∧
        1 < V x3 := by
  have he := wc_eqn h
  rw [hD] at he
  have hL2 : V (L ^ 2) = 1 := by rw [map_pow, hL, one_pow]
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Wc D).toAffine.Point, P1 = .some x y h + .some x y h :=
    ⟨_, rfl⟩
  rcases P1 with _ | ⟨x1, y1, h1⟩
  · exact absurd (no_two_tors hV2 hD hLM hL _ hP1.symm) (Point.some_ne_zero h)
  obtain ⟨-, hid, hy1⟩ := dbl hV2 hD hLM hP1.symm
  have h3 : 3 • (Point.some x y h : (Wc D).toAffine.Point) = .some x1 y1 h1 + .some x y h := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, ← hP1]
  rw [h3]
  by_cases hxy : x1 = x ∧ y1 = (Wc D).toAffine.negY x y
  · left
    exact Point.add_of_Y_eq hxy.1 hxy.2
  right
  by_cases hxx : x1 = x
  · exfalso
    have hyy : y1 = y := Y_eq_of_Y_ne h1.1 h.1 hxx (fun h' => hxy ⟨hxx, h'⟩)
    subst hxx hyy
    apply Point.some_ne_zero h
    have h' : Point.some x1 y1 h + Point.some x1 y1 h = Point.some x1 y1 h + 0 := by
      rw [add_zero, ← hP1]
    exact add_left_cancel h'
  rw [Point.add_of_X_ne hxx]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_X_ne hxx]
  simp only [addX, zero_mul, add_zero, sub_zero]
  have hY : (y + M) ^ 2 - L * (y + M) = x ^ 3 := by rw [hLM]; linear_combination he
  have hx3 : V (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  have hVY : V (y + M) ≤ 1 := by
    by_contra hc
    rcases zm_cases (V (y + M)) with h0 | ⟨b, hb⟩
    · rw [h0] at hc
      exact hc zero_le_one
    have hb0 : 0 < b := by
      rw [hb, ← exp_zero, exp_le_exp] at hc
      omega
    have h2b : V ((y + M) ^ 2) = exp (2 * b) := by
      rw [map_pow, hb, ← exp_nsmul, nsmul_eq_mul]
      push_cast
      rfl
    have : V ((y + M) ^ 2 - L * (y + M)) = exp (2 * b) := by
      rw [V.map_sub_eq_of_lt_left, h2b]
      rw [map_mul, hL, one_mul, hb, h2b, exp_lt_exp]
      omega
    rw [hY] at this
    rw [this, ← exp_zero, exp_le_exp] at hx3
    omega
  have h4 : V (4 * x ^ 3 + L ^ 2) = 1 := by
    rw [V.map_add_eq_of_lt_right, hL2]
    rw [hL2, map_mul, val_four hV2]
    exact zm_mul_lt_one (by rw [← exp_zero, exp_lt_exp]; norm_num) hx3
  have hx1v : V x1 ≤ 1 := by
    have := congrArg V hid
    rw [map_mul, map_mul, h4, mul_one] at this
    rw [this]
    exact mul_le_one' hx
      (V.map_sub_le hx3 (by rw [map_mul, hL2, mul_one]; exact (val_two_lt hV2).le))
  have hdiff : (x1 - x) * (4 * x ^ 3 + L ^ 2) = -3 * (x * (x ^ 3 + L ^ 2)) := by
    linear_combination hid
  have hkey : V (x * (x ^ 3 + L ^ 2)) < 1 := by
    rcases lt_or_eq_of_le hx with hlt | heq
    · rw [map_mul]
      exact zm_mul_lt_one hlt (V.map_add_le hx3 hL2.le)
    · have hYL : V (y + M - L) ≤ 1 := V.map_sub_le hVY hL.le
      have hprod : V (y + M) * V (y + M - L) = 1 := by
        rw [← map_mul, show (y + M) * (y + M - L) = x ^ 3 by linear_combination hY,
          map_pow, heq, one_pow]
      have hY1 : V (y + M) = 1 := eq_one_of_one_le_mul_left hVY hYL hprod.ge
      have hYL1 : V (y + M - L) = 1 := eq_one_of_one_le_mul_right hVY hYL hprod.ge
      have hc : V ((y + M) ^ 3 - L ^ 3) < 1 := by
        rw [show (y + M) ^ 3 - L ^ 3 = ((y + M) ^ 3 - 1) - (L ^ 3 - 1) by ring]
        exact V.map_sub_lt (hF _ hY1) (hF L hL)
      have hq : V ((y + M) ^ 2 + L * (y + M) + L ^ 2) < 1 := by
        have := congrArg V (show (y + M - L) * ((y + M) ^ 2 + L * (y + M) + L ^ 2)
          = (y + M) ^ 3 - L ^ 3 by ring)
        rw [map_mul, hYL1, one_mul] at this
        rwa [this]
      have hq' : V (x ^ 3 + L ^ 2) < 1 := by
        rw [show x ^ 3 + L ^ 2 = ((y + M) ^ 2 + L * (y + M) + L ^ 2) -
          2 * (L * (y + M)) by linear_combination -hY]
        refine V.map_sub_lt hq ?_
        rw [map_mul, map_mul, hL, hY1, one_mul, mul_one]
        exact val_two_lt hV2
      rw [map_mul, heq, one_mul]
      exact hq'
  have hd : V (x1 - x) < 1 := by
    have := congrArg V hdiff
    rw [map_mul, map_mul, h4, mul_one, Valuation.map_neg] at this
    rw [this]
    exact zm_mul_lt_one' (val_three_le hV2) hkey
  have hd0 : V (x1 - x) ≠ 0 := (Valuation.ne_zero_iff V).2 (sub_ne_zero.2 hxx)
  have h2y : V (2 * y) = 1 := by
    rw [show 2 * y = 2 * (y + M) - L by rw [hLM]; ring, V.map_sub_eq_of_lt_right, hL]
    rw [hL, map_mul]
    exact zm_mul_lt_one (val_two_lt hV2) hVY
  have hs0 : V (3 * x ^ 2 / (2 * y)) ≤ 1 := by
    rw [map_div₀, h2y, div_one, map_mul, map_pow]
    exact mul_le_one' (val_three_le hV2) (pow_le_one' hx 2)
  have hyy : V (y1 - y) = 1 := by
    rw [show y1 - y = -(3 * x ^ 2 / (2 * y) * (x1 - x)) - 2 * y by rw [hy1]; ring,
      V.map_sub_eq_of_lt_right, h2y]
    rw [h2y, Valuation.map_neg, map_mul]
    exact zm_mul_lt_one' hs0 hd
  have hs : 1 < V ((y1 - y) / (x1 - x)) := by
    rw [map_div₀, hyy]
    exact zm_one_lt_inv hd0 hd
  have hsum : V (x1 + x) ≤ 1 := V.map_add_le hx1v hx
  rw [show ((y1 - y) / (x1 - x)) ^ 2 - x1 - x = ((y1 - y) / (x1 - x)) ^ 2 - (x1 + x) by ring,
    V.map_sub_eq_of_lt_left]
  · rw [map_pow]
    exact zm_one_lt_sq hs
  · rw [map_pow]
    exact lt_of_le_of_lt hsum (zm_one_lt_sq hs)

end Curve

section Main

open WeierstrassCurve.Affine

variable {F : Type*} [Field F]

private lemma val_three {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) : V 3 = 1 := by
  rw [show (3 : F) = 2 + 1 by norm_num, V.map_add_eq_of_lt_right, map_one]
  rw [map_one]
  exact val_two_lt hV2

variable [DecidableEq F]

private lemma three_zero {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) {D M L : F}
    (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1) (y : F)
    (h : (Wc D).toAffine.Nonsingular 0 y) :
    3 • (Point.some 0 y h : (Wc D).toAffine.Point) = 0 := by
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Wc D).toAffine.Point, P1 = .some 0 y h + .some 0 y h :=
    ⟨_, rfl⟩
  have h3 : 3 • (Point.some 0 y h : (Wc D).toAffine.Point) = P1 + .some 0 y h := by
    rw [hP1, show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  rcases P1 with _ | ⟨x1, y1, h1⟩
  · exact absurd (no_two_tors hV2 hD hLM hL _ hP1.symm) (Point.some_ne_zero h)
  obtain ⟨-, hid, hy1⟩ := dbl hV2 hD hLM hP1.symm
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hL
    exact zero_ne_one hL
  have hx1 : x1 = 0 := by
    have : x1 * L ^ 2 = 0 := by linear_combination hid
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hL0)
  have hP1' : (Point.some x1 y1 h1 : (Wc D).toAffine.Point) = -Point.some 0 y h := by
    rw [Point.neg_some, Point.some.injEq, wc_negY]
    exact ⟨hx1, by rw [hy1, hx1]; ring⟩
  rw [h3, hP1', neg_add_cancel]

private lemma fin_order_three {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) {D M L : F}
    (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1)
    (hF : ∀ z : F, V z = 1 → V (z ^ 3 - 1) < 1) (P : (Wc D).toAffine.Point)
    (hP : IsOfFinAddOrder P) : 3 • P = 0 := by
  have hn := hP.addOrderOf_pos
  have hnP : addOrderOf P • P = 0 := addOrderOf_nsmul_eq_zero P
  have hodd : Odd (addOrderOf P) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨k, hk⟩ := hev
    have hk0 : 0 < k := by omega
    have hkP : k • P = 0 :=
      no_two_tors hV2 hD hLM hL (k • P) (by rw [← add_nsmul, ← hk, hnP])
    have := addOrderOf_le_of_nsmul_eq_zero hk0 hkP
    omega
  obtain ⟨c, hc⟩ := hodd
  rw [hc] at hnP
  have hE1 : ∀ (x3 y3 : F) (h3 : (Wc D).toAffine.Nonsingular x3 y3), 1 < V x3 →
      (2 * c + 1) • (Point.some x3 y3 h3 : (Wc D).toAffine.Point) = 0 → False := by
    intro x3 y3 h3 hv hz
    rcases zm_cases (V x3) with h0 | ⟨N, hN⟩
    · rw [h0] at hv
      exact (not_lt.2 zero_le_one) hv
    have hN0 : 0 < N := by
      rw [hN] at hv
      exact one_lt_exp_iff.1 hv
    exact no_odd_E1 hV2 hD hLM hL N.toNat x3 y3 h3 c (by rw [hN]; congr 1; omega) (by omega) hz
  rcases P with _ | ⟨x, y, h⟩
  · exact smul_zero 3
  by_cases hx : V x ≤ 1
  · rcases three_E1 hV2 hD hLM hL hF h hx with h3 | ⟨x3, y3, h3', h3, hv3⟩
    · exact h3
    · exfalso
      apply hE1 x3 y3 h3' hv3
      rw [← h3, smul_smul, mul_comm, ← smul_smul, hnP, smul_zero]
  · exact (hE1 x y h (not_le.1 hx) hnP).elim

private lemma three_iff {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) {D M L : F}
    (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1) (hcube : ∀ x : F, x ^ 3 ≠ -L ^ 2)
    {M' : F} (hM' : M' = -M) (P : (Wc D).toAffine.Point) :
    3 • P = 0 ↔ P = 0 ∨ (∃ h, P = .some 0 M h) ∨ ∃ h, P = .some 0 M' h := by
  constructor
  · intro h3
    rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    right
    obtain ⟨P1, hP1⟩ : ∃ P1 : (Wc D).toAffine.Point, P1 = .some x y h + .some x y h :=
      ⟨_, rfl⟩
    have hP1' : P1 = -Point.some x y h := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, ← hP1] at h3
      exact eq_neg_of_add_eq_zero_left h3
    rcases P1 with _ | ⟨x1, y1, h1⟩
    · exact absurd (no_two_tors hV2 hD hLM hL _ hP1.symm) (Point.some_ne_zero h)
    obtain ⟨-, hid, -⟩ := dbl hV2 hD hLM hP1.symm
    rw [Point.neg_some, Point.some.injEq] at hP1'
    rw [hP1'.1] at hid
    have h3ne : (3 : F) ≠ 0 := by
      intro h0
      have := val_three hV2
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have hxx : x * (3 * (x ^ 3 + L ^ 2)) = 0 := by linear_combination hid
    rcases mul_eq_zero.1 hxx with hx0 | hx'
    · subst hx0
      have he := wc_eqn h
      rw [hD] at he
      have hyy : (y - M) * (y - M') = 0 := by rw [hM']; linear_combination he
      rcases mul_eq_zero.1 hyy with hy | hy
      · left
        have hy' : y = M := by linear_combination hy
        subst hy'
        exact ⟨h, rfl⟩
      · right
        have hy' : y = M' := by linear_combination hy
        subst hy'
        exact ⟨h, rfl⟩
    · exfalso
      have : x ^ 3 + L ^ 2 = 0 := (mul_eq_zero.1 hx').resolve_left h3ne
      exact hcube x (by linear_combination this)
  · rintro (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact smul_zero 3
    · exact three_zero hV2 hD hLM hL M h
    · exact three_zero hV2 hD hLM hL M' h

private lemma card_three {V : Valuation F ℤᵐ⁰} (hV2 : V 2 = exp (-1)) {D M L : F}
    (hD : D = M ^ 2) (hLM : L = 2 * M) (hL : V L = 1)
    (hF : ∀ z : F, V z = 1 → V (z ^ 3 - 1) < 1) (hcube : ∀ x : F, x ^ 3 ≠ -L ^ 2)
    {M' : F} (hM' : M' = -M) :
    Nat.card {P : (Wc D).toAffine.Point // IsOfFinAddOrder P} = 3 := by
  have h2 := two_ne_zero_of_val hV2
  have hM0 : M ≠ 0 := by
    intro h0
    have := val_M hV2 hLM hL
    rw [h0, map_zero] at this
    exact exp_ne_zero this.symm
  have hT : ∀ m : F, m ≠ 0 → m ^ 2 = D → (Wc D).toAffine.Nonsingular 0 m := by
    intro m hm0 hm
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simpa using hm, Or.inr ?_⟩
    simp only [mul_zero, add_zero]
    exact mul_ne_zero h2 hm0
  have hM'0 : M' ≠ 0 := by rw [hM']; exact neg_ne_zero.2 hM0
  have hS : {P : (Wc D).toAffine.Point | IsOfFinAddOrder P} =
      {0, Point.some 0 M (hT M hM0 hD.symm),
        Point.some 0 M' (hT M' hM'0 (by rw [hM', hD]; ring))} := by
    ext P
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change IsOfFinAddOrder P ↔ _
    rw [show IsOfFinAddOrder P ↔ 3 • P = 0 from ⟨fin_order_three hV2 hD hLM hL hF P,
      fun h => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨3, by norm_num, h⟩⟩,
      three_iff hV2 hD hLM hL hcube hM' P]
    exact or_congr Iff.rfl (or_congr ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
      ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩)
  change Nat.card ↥{P : (Wc D).toAffine.Point | IsOfFinAddOrder P} = 3
  rw [hS, Nat.card_coe_set_eq, Set.ncard_eq_three]
  refine ⟨_, _, _, (Point.some_ne_zero _).symm, (Point.some_ne_zero _).symm, ?_, rfl⟩
  intro h
  rw [Point.some.injEq] at h
  apply hM0
  have : 2 * M = 0 := by linear_combination h.2 + hM'
  exact (mul_eq_zero.1 this).resolve_left h2

end Main

end Helpers

set_option linter.unusedVariables false in
/-- **Torsion of $y^2 = x^3 + \lambda^2/4$ over $\mathbb{Q}(\zeta_3)$.** Let $K$ be the cyclotomic
field generated by a primitive cube root of unity, with ring of integers $\mathcal{O}_K$, and let
$\lambda \in \mathcal{O}_K$ satisfy $\lambda \equiv 1 \pmod 3$, with norm from $\mathcal{O}_K$ to
$\mathbb{Z}$ a prime number. Let $E$ be the Weierstrass curve $y^2 = x^3 + \lambda^2/4$ over $K$,
with point at infinity $O$. Then a point $P \in E(K)$ has finite order if and only if $3P = O$;
$3P = O$ if and only if $P$ is $O$, $(0, \lambda/2)$ or $(0, -\lambda/2)$; and $E(K)$ has exactly
$3$ points of finite order.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 14 (`integers-2026-A112-lem-14`), part (f). -/
public theorem eisensteinTwist_torsion (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] [DecidableEq K] (lam : 𝓞 K) (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) :
    let W : WeierstrassCurve K := ⟨0, 0, 0, 0, (lam : K) ^ 2 / 4⟩
    (∀ P : W.toAffine.Point, IsOfFinAddOrder P ↔ 3 • P = 0) ∧
    (∀ P : W.toAffine.Point, 3 • P = 0 ↔ P = 0 ∨
      (∃ h, P = .some 0 ((lam : K) / 2) h) ∨ ∃ h, P = .some 0 (-(lam : K) / 2) h) ∧
    Nat.card {P : W.toAffine.Point // IsOfFinAddOrder P} = 3
    := by
  intro W
  have hV2 := v2_two (K := K)
  have hL := v2_lam lam ℓ hℓ hN
  have hF := v2_cube (K := K)
  have hD : (lam : K) ^ 2 / 4 = ((lam : K) / 2) ^ 2 := by ring
  have hLM : (lam : K) = 2 * ((lam : K) / 2) := by ring
  have hM' : -(lam : K) / 2 = -((lam : K) / 2) := neg_div _ _
  have hcube := not_cube lam ℓ hℓ hN
  exact ⟨fun P => ⟨fin_order_three hV2 hD hLM hL hF P,
      fun h => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨3, by norm_num, h⟩⟩,
    three_iff hV2 hD hLM hL hcube hM', card_three hV2 hD hLM hL hF hcube hM'⟩

end

end MetaMathlibExt
