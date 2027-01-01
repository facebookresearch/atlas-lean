/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.LargeIndex
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.Frobenius
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Ideal.Int

/-!
# Van der Waerden's conjecture: counting the remaining fields

For `n ≥ 3`, if `p ∈ fromField F n H` and `noSwap p`, each ramified prime divides the discriminant
of `F` at least twice. The number of fields of the remaining polynomials of degree four or five
with absolute field discriminant at most `X` is `O(X ^ ((n + 2) / 4 - 1 / 2 + 1 / 1000))`.

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- The root fields of the polynomials of `smallRemainder`. -/
def remainderFields (n H : ℕ) : Set NF :=
  {E | Module.finrank ℚ E.val = n ∧ ∃ p ∈ smallRemainder n H, p ∈ fromField E.val n H}

/-- A bound on the sum of the valuations of the absolute discriminant and the absolute norm of
`redIdeal F` at a discriminant prime. -/
private lemma disc_red_val (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p ∈ (NumberField.discr F).natAbs.primeFactors) :
    (NumberField.discr F).natAbs.factorization p + (Ideal.absNorm (redIdeal F)).factorization p ≤
      Module.finrank ℚ F * (1 + (Module.finrank ℚ F).factorial.factorization p) := by
  classical
  set N := (NumberField.discr F).natAbs with hNdef
  set m := Module.finrank ℚ F
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have hd := map_dvd Ideal.absNorm (different_radical F)
  rw [map_mul, NumberField.absNorm_differentIdeal F, Ideal.absNorm_span_singleton,
    Algebra.norm_natCast, NumberField.RingOfIntegers.rank, ← Nat.cast_pow, Int.natAbs_natCast] at hd
  have hpos : (radD F * m.factorial) ^ m ≠ 0 :=
    pow_ne_zero _ (Nat.mul_pos (radD_pos F) (Nat.factorial_pos _)).ne'
  have hR0 : Ideal.absNorm (redIdeal F) ≠ 0 := by
    intro h; rw [h, mul_zero, zero_dvd_iff] at hd; exact hpos hd
  have h1 := (Nat.factorization_le_iff_dvd (mul_ne_zero hN0 hR0) hpos).mpr hd p
  rw [Nat.factorization_mul hN0 hR0, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, Nat.factorization_mul (radD_pos F).ne' (Nat.factorial_pos _).ne',
    Finsupp.add_apply] at h1
  have hrad : (radD F).factorization p = 1 := by
    have hpf : ∀ q ∈ N.primeFactors, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
    have := factorization_prod_pow hpf (fun _ ↦ 1) p
    simp only [pow_one, ite_eq_left hp] at this
    exact this
  rw [hrad] at h1
  exact h1

/-- For `n ≥ 4` and `Y ≥ |D|`, a degree-`n` remainder field has an integral generator with
minimal polynomial in `hunterBox n c Y`. -/
private theorem remainder_generator (n : ℕ)
    (hn4 : 4 ≤ n) : ∃ c : ℝ, ∀ H : ℕ, ∀ E ∈ remainderFields n H,
    ∀ Y : ℝ, (|NumberField.discr E.val| : ℝ) ≤ Y →
    ∃ q ∈ hunterBox n c Y, (∃ x : 𝓞 E.val, q = minpoly ℤ x) ∧
      ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
  refine ⟨(4 * n : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ 2 * 2 ^ n, fun H E hE Y hDY ↦ ?_⟩
  obtain ⟨hd, p, hp, he⟩ := hE
  have hprim : primitiveField E.val := primitiveField_of_fromField (residual_sub hp.1).2.1 he hd
  have hD1 := one_le_abs_discr E
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  set x : ℝ := 2 ^ (n + 1) * Real.sqrt Y with hx
  have h2n : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le h2n hsY
  have hxpos : 0 < x := by linarith
  set m : ℕ := n - 1 with hmdef
  have hm : m ≠ 0 := by omega
  have hmR : (m : ℝ) = n - 1 := by
    rw [hmdef, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let B : ℝ≥0 := ⟨x ^ ((m : ℝ)⁻¹), by positivity⟩
  have hBr : (B : ℝ) = x ^ ((m : ℝ)⁻¹) := rfl
  have hB1 : 1 ≤ B := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hBr]
    exact Real.one_le_rpow hx1 (by positivity)
  have hBm : (B : ℝ) ^ m = x := by rw [hBr]; exact Real.rpow_inv_natCast_pow hxpos.le hm
  have hsmall : E ∈ smallFields n B := by
    refine ⟨hd, hprim, ?_⟩
    have key : Real.sqrt |(NumberField.discr E.val : ℝ)| * 2 ^ n < (B : ℝ) ^ (n - 1) := by
      rw [show n - 1 = m from rfl, hBm, hx]
      have h1 : Real.sqrt |(NumberField.discr E.val : ℝ)| ≤ Real.sqrt Y := Real.sqrt_le_sqrt hDY
      have h2 : (2 : ℝ) ^ n < 2 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have h3 : 0 ≤ Real.sqrt |(NumberField.discr E.val : ℝ)| := Real.sqrt_nonneg _
      calc Real.sqrt |(NumberField.discr E.val : ℝ)| * 2 ^ n ≤ Real.sqrt Y * 2 ^ n :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ < Real.sqrt Y * 2 ^ (n + 1) := mul_lt_mul_of_pos_left h2 (by linarith)
        _ = 2 ^ (n + 1) * Real.sqrt Y := by ring
    rw [← NNReal.coe_lt_coe]
    simpa [NNReal.coe_mul, NNReal.coe_pow, Real.coe_sqrt, Int.norm_eq_abs] using key
  obtain ⟨q, hqprof, hqm, hqd, hq0, z, hz, hEz, xq, hxq⟩ :=
    centred_profile (by omega : 3 ≤ n) hB1 hsmall
  refine ⟨q, ⟨hqm, hqd, hq0, fun i hi ↦ ?_⟩, ⟨xq, hxq⟩, z, hz, hEz⟩
  have h1 : |(q.coeff i : ℝ)| ≤ (4 * n * (B : ℝ)) ^ (n - i) * 2 ^ n := by
    have := hqprof.2 ⟨i, by omega⟩
    simpa [side] using this
  refine h1.trans ?_
  have hBpow : (B : ℝ) ^ (n - i) = x ^ (((n - i : ℕ) : ℝ) / m) := by
    rw [hBr, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hxsplit : x ^ (((n - i : ℕ) : ℝ) / m) =
      ((2 : ℝ) ^ (n + 1)) ^ (((n - i : ℕ) : ℝ) / m) * Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have e1 : x ^ (((n - i : ℕ) : ℝ) / m) = ((2 : ℝ) ^ (n + 1)) ^ (((n - i : ℕ) : ℝ) / m) *
        (Real.sqrt Y) ^ (((n - i : ℕ) : ℝ) / m) :=
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
    have e2 : (Real.sqrt Y) ^ (((n - i : ℕ) : ℝ) / m) = Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0]
      congr 1
      rw [hmR, Nat.cast_sub hi.le]
      have : (n : ℝ) - 1 ≠ 0 := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      field_simp
    rw [e1, e2]
  have h2exp : ((2 : ℝ) ^ (n + 1)) ^ (((n - i : ℕ) : ℝ) / m) ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (n + 1)) 2]
    apply Real.rpow_le_rpow_of_exponent_le h2n
    rw [div_le_iff₀ (by positivity), hmR, Nat.cast_sub hi.le]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    linarith
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h4n : (4 * n : ℝ) ^ (n - i) ≤ (4 * n : ℝ) ^ n :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hYe : 0 ≤ Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by positivity
  calc (4 * n * (B : ℝ)) ^ (n - i) * 2 ^ n = (4 * n : ℝ) ^ (n - i) * (B : ℝ) ^ (n - i) * 2 ^ n := by
        rw [mul_pow]
    _ = (4 * n : ℝ) ^ (n - i) * (((2 : ℝ) ^ (n + 1)) ^ (((n - i : ℕ) : ℝ) / m) *
          Y ^ (((n : ℝ) - i) / (2 * n - 2))) * 2 ^ n := by rw [hBpow, hxsplit]
    _ ≤ (4 * n : ℝ) ^ n * (((2 : ℝ) ^ (n + 1)) ^ 2 * Y ^ (((n : ℝ) - i) / (2 * n - 2))) *
      2 ^ n := by
        gcongr
    _ = (4 * n : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ 2 * 2 ^ n * Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by
        ring

/-- For `n ≥ 3`, `p ∈ fromField F n H` with `noSwap p` and a prime `ℓ` dividing the discriminant
of `F`, the residue degrees above `ℓ` add up to at most `n - 2`. -/
private lemma sum_inertiaDeg_add_two_le {n H : ℕ} (hn : 3 ≤ n) {F : Type} [Field F] [NumberField F]
    {p : ℤ[X]} (hp : p ∈ fromField F n H) (hs : noSwap p)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : (ℓ : ℤ) ∣ NumberField.discr F)
    [Fintype ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F))] :
    ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), q.1.inertiaDeg ℤ + 2 ≤ n := by
  classical
  have hpF := hp
  obtain ⟨he, x, hx, hgen⟩ := hp
  have hmi := minpoly.eq_of_irreducible_of_monic he.2.1 hx (he.1.1.map _)
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsSeparable.isIntegral ℚ x) hgen
  have hpbx : pb.gen = x := rfl
  -- the embeddings of `F` into the splitting field, one for each root
  have hroot : ∀ r : R p, (aeval (inL r)) (minpoly ℚ pb.gen) = 0 := by
    intro r
    change (aeval (inL r)) (minpoly ℚ x) = 0
    rw [← hmi]
    have h := root_L r
    change (aeval (inL r)) (p.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap, aeval_def, ← eval_map]
    exact h
  let τ : R p → F →ₐ[ℚ] L p := fun r ↦ pb.lift (inL r) (hroot r)
  have hτx : ∀ r, τ r x = inL r := fun r ↦ PowerBasis.lift_gen _ _ _
  -- an inertia element
  have hdvdL : (ℓ : ℤ) ∣ NumberField.discr (L p) := hdvd.trans (split_discr hn hpF)
  obtain ⟨𝔓, h𝔓, hℓ𝔓, σ, hσ, hi⟩ := inertia_of_dvd (Nat.prime_iff_prime_int.mp hℓ) hdvdL
  let ψ : R p → (𝓞 F →+* 𝓞 (L p) ⧸ 𝔓) := fun r ↦
    (Ideal.Quotient.mk 𝔓).comp (NumberField.RingOfIntegers.mapRingHom (τ r).toRingHom)
  -- the action on roots
  have hact : ∀ (g : (qpoly p).Gal) (r : R p), inL (Gal.galActionHom (qpoly p) K g r) =
      g (inL r) := by
    intro g r
    change inL (g • r) = g (inL r)
    unfold inL
    rw [Gal.smul_def, Equiv.symm_apply_apply]
    rfl
  have hτact : ∀ (g : (qpoly p).Gal) (r : R p),
      τ (Gal.galActionHom (qpoly p) K g r) = (g : L p ≃ₐ[ℚ] L p).toAlgHom.comp (τ r) := by
    intro g r
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro y (rfl : y = x)
    rw [hτx, hact, AlgHom.comp_apply, hτx]
    rfl
  have hψact : ∀ (g : (qpoly p).Gal) (r : R p) (y : 𝓞 F),
      NumberField.RingOfIntegers.mapRingHom (τ (Gal.galActionHom (qpoly p) K g r)).toRingHom y =
      galRestrict ℤ ℚ (L p) (𝓞 (L p)) g
        (NumberField.RingOfIntegers.mapRingHom (τ r).toRingHom y) := by
    intro g r y
    apply NumberField.RingOfIntegers.ext
    have h1 := algebraMap_galRestrict_apply ℤ (show Gal(L p/ℚ) from g)
      (NumberField.RingOfIntegers.mapRingHom (τ r).toRingHom y)
    rw [NumberField.RingOfIntegers.mapRingHom_apply]
    rw [show ((galRestrict ℤ ℚ (L p) (𝓞 (L p)) g
        (NumberField.RingOfIntegers.mapRingHom (τ r).toRingHom y) : 𝓞 (L p)) : L p) =
      algebraMap (𝓞 (L p)) (L p) (galRestrict ℤ ℚ (L p) (𝓞 (L p)) g
        (NumberField.RingOfIntegers.mapRingHom (τ r).toRingHom y)) from rfl, h1]
    rw [hτact]
    rfl
  let π := Gal.galActionHom (qpoly p) K σ
  have hπ : π ≠ 1 := by
    intro h
    exact hσ (Gal.galActionHom_injective (qpoly p) K (h.trans (map_one _).symm))
  have hπs : ¬ π.IsSwap := hs π ⟨σ, rfl⟩
  have hinv : ∀ r, ψ (π r) = ψ r := by
    intro r
    ext y
    simp only [ψ, RingHom.comp_apply]
    have h1 := hψact σ r y
    change (Ideal.Quotient.mk 𝔓) ((NumberField.RingOfIntegers.mapRingHom
      (τ (Gal.galActionHom (qpoly p) K σ r)).toRingHom) y) = _
    erw [h1]
    apply Ideal.Quotient.eq.mpr
    exact hi _
  have hrange := drop_two ψ π hπ hπs hinv
  rw [root_card he] at hrange
  -- the residue degrees are bounded by the number of reductions
  have hsum : ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), q.1.inertiaDeg ℤ ≤
      (Set.range ψ).ncard := by
    let : MulSemiringAction Gal(L p/ℚ) (𝓞 (L p)) :=
      IsIntegralClosure.MulSemiringAction ℤ ℚ (L p) (𝓞 (L p))
    have : IsGaloisGroup Gal(L p/ℚ) ℤ (𝓞 (L p)) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ (L p)
    have hsmul : ∀ (g : Gal(L p/ℚ)) (z : 𝓞 (L p)),
        g • z = galRestrict ℤ ℚ (L p) (𝓞 (L p)) g z := fun _ _ ↦ rfl
    have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have hℓprime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hspan : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime hℓ0).mpr hℓprime).isMaximal
        (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hℓ0)
    have h𝔓under : 𝔓.under ℤ = Ideal.span {(ℓ : ℤ)} := by
      symm
      apply hspan.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap ℤ (𝓞 (L p)) ℓ ∈ 𝔓
      simpa using hℓ𝔓
    have : 𝔓.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨h𝔓under.symm⟩
    have h𝔓0 : 𝔓 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hℓ𝔓
      exact hℓ.ne_zero (by exact_mod_cast hℓ𝔓)
    have : Finite (𝓞 (L p) ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓0
    -- a Frobenius element
    obtain ⟨g₀, hg₀⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L p/ℚ) 𝔓
    have hcard : Nat.card (ℤ ⧸ 𝔓.under ℤ) = ℓ := by
      rw [h𝔓under]; exact Int.card_ideal_quot ℓ
    have hfrob : ∀ z : 𝓞 (L p), Ideal.Quotient.mk 𝔓 (galRestrict ℤ ℚ (L p) (𝓞 (L p)) g₀ z) =
        (Ideal.Quotient.mk 𝔓 z) ^ ℓ := by
      intro z
      have := hg₀.mk_apply z
      rw [hcard] at this
      exact this
    -- the iterates of the Frobenius on the roots
    let πF := Gal.galActionHom (qpoly p) K g₀
    have hψF : ∀ (j : ℕ) (r : R p) (y : 𝓞 F), ψ ((πF ^ j) r) y = (ψ r y) ^ (ℓ ^ j) := by
      intro j
      induction j with
      | zero => intro r y; simp
      | succ j ih =>
        intro r y
        rw [pow_succ', Equiv.Perm.mul_apply]
        have h1 : ψ (πF ((πF ^ j) r)) y = (ψ ((πF ^ j) r) y) ^ ℓ := by
          simp only [ψ, RingHom.comp_apply]
          have h2 := hψact g₀ ((πF ^ j) r) y
          change (Ideal.Quotient.mk 𝔓) ((NumberField.RingOfIntegers.mapRingHom
            (τ (Gal.galActionHom (qpoly p) K g₀ ((πF ^ j) r))).toRingHom) y) = _
          erw [h2]
          exact hfrob _
        rw [h1, ih, ← pow_mul, ← pow_succ]
    -- every prime above `ℓ` is the kernel of a reduction
    have hker : ∀ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), ∃ r : R p,
        RingHom.ker (ψ r) = q.1 := by
      intro q
      obtain ⟨r₀⟩ : Nonempty (R p) := Fintype.card_pos_iff.mp (by rw [root_card he]; omega)
      let φ₀ : 𝓞 F →+* 𝓞 (L p) := NumberField.RingOfIntegers.mapRingHom (τ r₀).toRingHom
      let : Algebra (𝓞 F) (𝓞 (L p)) := φ₀.toAlgebra
      have : IsScalarTower ℤ (𝓞 F) (𝓞 (L p)) :=
        IsScalarTower.of_algebraMap_eq (fun z ↦ by simp)
      have : Algebra.IsIntegral (𝓞 F) (𝓞 (L p)) :=
        ⟨fun z ↦ (NumberField.RingOfIntegers.isIntegral z).tower_top⟩
      have := q.2.1
      have hφinj : Injective φ₀ := by
        intro a b h
        apply NumberField.RingOfIntegers.ext
        have := congrArg (fun z : 𝓞 (L p) ↦ (z : L p)) h
        simp only [φ₀, NumberField.RingOfIntegers.mapRingHom_apply] at this
        exact (τ r₀).toRingHom.injective this
      obtain ⟨Q, -, hQ, hQq⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral q.1 (⊥ : Ideal (𝓞 (L p))) (by
        intro y hy
        rw [Ideal.mem_comap, Ideal.mem_bot] at hy
        have : y = 0 := hφinj (by rw [map_zero]; exact hy)
        rw [this]; exact q.1.zero_mem)
      have := hQ
      have : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
        constructor
        rw [← Ideal.under_under (B := 𝓞 F), hQq]
        exact q.2.2.over
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(ℓ : ℤ)}) Q 𝔓 Gal(L p/ℚ)
      refine ⟨Gal.galActionHom (qpoly p) K g r₀, ?_⟩
      ext y
      rw [RingHom.mem_ker]
      simp only [ψ, RingHom.comp_apply]
      erw [hψact g r₀ y, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hsmul, inv_smul_smul, ← hQq]
      rfl
    -- the residue field has characteristic `ℓ`
    have : IsDomain (𝓞 (L p) ⧸ 𝔓) := Ideal.Quotient.isDomain 𝔓
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hchar : CharP (𝓞 (L p) ⧸ 𝔓) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
      exact_mod_cast hℓ𝔓)
    have hinjpow : ∀ (j : ℕ) (a b : 𝓞 (L p) ⧸ 𝔓), a ^ (ℓ ^ j) = b ^ (ℓ ^ j) → a = b := by
      intro j a b h
      have h1 : (a - b) ^ (ℓ ^ j) = 0 := by rw [sub_pow_char_pow, h, sub_self]
      exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero _ hℓ.ne_zero)).mp h1)
    -- the size of the image of a reduction
    have hcardS : ∀ (q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F)) (r : R p),
        RingHom.ker (ψ r) = q.1 → (Set.range (ψ r)).ncard = ℓ ^ q.1.inertiaDeg ℤ := by
      intro q r hr
      have := q.2.1
      have := q.2.2
      rw [Ideal.pow_inertiaDeg ℓ q.1, Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hr,
        Nat.card_congr (RingHom.quotientKerEquivRange (ψ r)).toEquiv, ← Nat.card_coe_set_eq]
      rfl
    have hdistinct : ∀ (q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F)) (r : R p),
        RingHom.ker (ψ r) = q.1 → ∀ j j' : ℕ, j < q.1.inertiaDeg ℤ → j' < q.1.inertiaDeg ℤ →
        ψ ((πF ^ j) r) = ψ ((πF ^ j') r) → j = j' := by
      intro q r hr j j' hj hj' he
      by_contra hne
      wlog hlt : j < j' generalizing j j'
      · exact this j' j hj' hj he.symm (Ne.symm hne) (by omega)
      set m := j' - j with hm
      have hm1 : 1 ≤ m := by omega
      have hroot : ∀ z ∈ Set.range (ψ r), z ^ (ℓ ^ m) = z := by
        rintro _ ⟨y, rfl⟩
        have h1 : ψ ((πF ^ j) r) y = ψ ((πF ^ j') r) y := by rw [he]
        rw [hψF, hψF] at h1
        apply hinjpow j
        rw [← pow_mul, ← pow_add, show m + j = j' by omega]
        exact h1.symm
      set P : (𝓞 (L p) ⧸ 𝔓)[X] := X ^ (ℓ ^ m) - X with hP
      have hℓm : 2 ≤ ℓ ^ m := by
        calc 2 ≤ ℓ := hℓ.two_le
          _ ≤ ℓ ^ m := Nat.le_self_pow (by omega) ℓ
      have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < ℓ ^ m)
      have hsub : Set.range (ψ r) ⊆ (P.roots.toFinset : Set (𝓞 (L p) ⧸ 𝔓)) := by
        intro z hz
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub,
          eval_pow, eval_X, hroot z hz, sub_self]
      have hc1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, hcardS q r hr] at hc1
      have hc2 : P.roots.toFinset.card ≤ ℓ ^ m := by
        refine (Multiset.toFinset_card_le _).trans ((card_roots' P).trans ?_)
        refine (natDegree_sub_le _ _).trans ?_
        rw [natDegree_X_pow, natDegree_X]
        omega
      have hc3 : ℓ ^ m < ℓ ^ q.1.inertiaDeg ℤ := Nat.pow_lt_pow_right hℓ.one_lt (by omega)
      omega
    -- the injection
    choose rq hrq using hker
    let Φ : (Σ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), Fin (q.1.inertiaDeg ℤ)) →
        Set.range ψ := fun x ↦ ⟨ψ ((πF ^ (x.2 : ℕ)) (rq x.1)), ⟨_, rfl⟩⟩
    have hkerF : ∀ q (j : ℕ), RingHom.ker (ψ ((πF ^ j) (rq q))) = q.1 := by
      intro q j
      rw [← hrq q]
      ext y
      simp only [RingHom.mem_ker]
      rw [hψF]
      exact pow_eq_zero_iff (pow_ne_zero _ hℓ.ne_zero)
    have hΦ : Injective Φ := by
      rintro ⟨q, j⟩ ⟨q', j'⟩ h
      have h1 : ψ ((πF ^ (j : ℕ)) (rq q)) = ψ ((πF ^ (j' : ℕ)) (rq q')) :=
        congrArg Subtype.val h
      have hq : q = q' := by
        apply Subtype.ext
        rw [← hkerF q j, ← hkerF q' j', h1]
      subst hq
      have hj := hdistinct q (rq q) (hrq q) j j' j.2 j'.2 h1
      have : j = j' := Fin.ext hj
      subst this
      rfl
    have hc := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_coe_set_eq] at hc
    simpa using hc
  omega

/-- For a prime `ℓ`, if the residue degrees above `ℓ` add up to at most `[F : ℚ] - 2`, then
`ℓ ^ 2` divides the discriminant of `F`. -/
private lemma two_le_val_of_sum_inertiaDeg {F : Type} [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (p : Ideal ℤ) (hpdef : p = Ideal.span {(ℓ : ℤ)}) [Fintype (p.primesOver (𝓞 F))]
    (hsum : ∑ q : p.primesOver (𝓞 F), q.1.inertiaDeg ℤ + 2 ≤ Module.finrank ℚ F) :
    2 ≤ (NumberField.discr F).natAbs.factorization ℓ := by
  classical
  subst hpdef
  have hpprime : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hℓ)
  have hp0 : Ideal.span {(ℓ : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero
  have hpmax : (Ideal.span {(ℓ : ℤ)}).IsMaximal := hpprime.isMaximal hp0
  set N := (NumberField.discr F).natAbs with hNdef
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  -- the fundamental identity
  have hfund : ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
    q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℚ F := by
    rw [Ideal.sum_ramification_inertia_eq_finrank, NumberField.RingOfIntegers.rank]
  have hpS : (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  -- For each prime `𝔮` above `ℓ`, `𝔮 ^ (e - 1)` divides the different.
  have hdiff : ∀ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
      q.1 ^ (q.1.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro q
    have := q.2.1
    have := q.2.2
    apply pow_sub_one_dvd_differentIdeal ℤ q.1 _ hp0
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(ℓ : ℤ)}) q.1 hpS]
    exact pow_multiplicity_dvd _ _
  have hnorm : ∀ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), Ideal.absNorm q.1 =
      ℓ ^ q.1.inertiaDeg ℤ := by
    intro q
    have := q.2.1
    have := q.2.2
    exact (Ideal.pow_inertiaDeg ℓ q.1).symm
  have hfpos : ∀ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), 1 ≤ q.1.inertiaDeg ℤ := by
    intro q
    have := q.2.1
    exact Ideal.inertiaDeg_pos q.1 ℤ
  -- the excess is at least two
  have hexcess : 2 ≤ ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
      q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1) := by
    have h1 : ∀ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤
        q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1) + q.1.inertiaDeg ℤ := by
      intro q
      rcases Nat.eq_zero_or_pos (q.1.ramificationIdx ℤ) with h | h
      · rw [h, zero_mul]; exact Nat.zero_le _
      · rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h), mul_comm]
    have h2 : ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤
        ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
          q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1) +
          ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F), q.1.inertiaDeg ℤ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun q _ ↦ h1 q)
    rw [hfund] at h2
    have h3 := hsum
    linarith
  have hdvd2 : ℓ ^ 2 ∣ N := by
    by_cases hbig : ∃ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
      2 ≤ q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1)
    · obtain ⟨q, hq⟩ := hbig
      have h1 := map_dvd Ideal.absNorm (hdiff q)
      rw [map_pow, hnorm q, ← pow_mul, NumberField.absNorm_differentIdeal F] at h1
      exact (pow_dvd_pow ℓ hq).trans h1
    · push Not at hbig
      -- two distinct ramified primes
      have hcard : 2 ≤ (Finset.univ.filter fun q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F) ↦
          1 ≤ q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1)).card := by
        have : ∑ q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F),
          q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1) ≤
            ∑ q ∈ Finset.univ.filter (fun q : (Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 F) ↦
              1 ≤ q.1.inertiaDeg ℤ * (q.1.ramificationIdx ℤ - 1)), 1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs with h
          · have := hbig q; omega
          · omega
        rw [Finset.sum_const, smul_eq_mul, mul_one] at this
        omega
      obtain ⟨q, hq, q', hq', hne⟩ := Finset.one_lt_card.mp hcard
      have hqe : 2 ≤ q.1.ramificationIdx ℤ := by
        have := (Finset.mem_filter.mp hq).2
        rcases Nat.lt_or_ge (q.1.ramificationIdx ℤ) 2 with h | h
        · have : q.1.ramificationIdx ℤ - 1 = 0 := by omega
          simp_all
        · exact h
      have hqe' : 2 ≤ q'.1.ramificationIdx ℤ := by
        have := (Finset.mem_filter.mp hq').2
        rcases Nat.lt_or_ge (q'.1.ramificationIdx ℤ) 2 with h | h
        · have : q'.1.ramificationIdx ℤ - 1 = 0 := by omega
          simp_all
        · exact h
      have hd1 : q.1 ∣ differentIdeal ℤ (𝓞 F) :=
        (dvd_pow_self _ (by omega)).trans (hdiff q)
      have hd2 : q'.1 ∣ differentIdeal ℤ (𝓞 F) :=
        (dvd_pow_self _ (by omega)).trans (hdiff q')
      have := q.2.1
      have := q'.2.1
      have hq0 : q.1 ≠ ⊥ := ne_bot_of_le_ne_bot hpS
        (Ideal.map_le_of_le_comap (q.2.2.over).le)
      have hq0' : q'.1 ≠ ⊥ := ne_bot_of_le_ne_bot hpS
        (Ideal.map_le_of_le_comap (q'.2.2.over).le)
      have hmax : q.1.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hq0
      have hmax' : q'.1.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hq0'
      have hcop : IsCoprime q.1 q'.1 := by
        rw [Ideal.isCoprime_iff_sup_eq]
        exact Ideal.IsMaximal.coprime_of_ne hmax hmax' (fun h ↦ hne (Subtype.ext h))
      have hd := hcop.mul_dvd hd1 hd2
      have h1 := map_dvd Ideal.absNorm hd
      rw [map_mul, hnorm q, hnorm q', ← pow_add, NumberField.absNorm_differentIdeal F] at h1
      have := hfpos q
      have := hfpos q'
      exact (pow_dvd_pow ℓ (by omega)).trans h1
  exact (hℓ.pow_dvd_iff_le_factorization hN0).mp hdvd2

/-- For `n ≥ 3` and `E ∈ remainderFields n H`, each `ℓ ∈ goodDisc n E.val` divides the field
discriminant at least twice. -/
private theorem two_le_disc_val {n H : ℕ} (hn : 3 ≤ n) {E : NF} (hE : E ∈ remainderFields n H)
    {ℓ : ℕ} (hℓ : ℓ ∈ goodDisc n E.val) :
    2 ≤ (NumberField.discr E.val).natAbs.factorization ℓ := by
  obtain ⟨hd, p, hp, he⟩ := hE
  have hs : noSwap p := (residual_sub hp.1).2.2
  have hℓp : ℓ.Prime := goodDisc_prime n E.val ℓ hℓ
  have hdvd : (ℓ : ℤ) ∣ NumberField.discr E.val := by
    have : ℓ ∣ (NumberField.discr E.val).natAbs :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
    exact Int.natCast_dvd.mpr this
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓp.ne_zero
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hℓ0).mpr (Nat.prime_iff_prime_int.mp hℓp)).isMaximal
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hℓ0)
  have : Fintype ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 E.val)) :=
    Set.Finite.fintype (IsDedekindDomain.primesOver_finite _ _)
  have hsum := sum_inertiaDeg_add_two_le hn he hs hℓp hdvd
  rw [← hd] at hsum
  exact two_le_val_of_sum_inertiaDeg hℓp _ rfl hsum

/-- For a degree-`n` field with integral generator of minimal polynomial `q` and prime `ℓ > n`,
`v_ℓ(|D|) ≤ idx q ℓ`. -/
private theorem disc_val_le_idx {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hd : Module.finrank ℚ F = n)
    {q : ℤ[X]} (hq : q.Monic) (hdq : q.natDegree = n) (x : 𝓞 F) (hmin : q = minpoly ℤ x)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hlt : n < ℓ) :
    (NumberField.discr F).natAbs.factorization ℓ ≤ idx q ℓ := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set N := (NumberField.discr F).natAbs with hNdef
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  by_cases hdiv : ℓ ∣ N
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]; exact Nat.zero_le _
  have hpf : ℓ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hdiv, hN0⟩
  -- the box
  let H : ℕ := ∑ i ∈ Finset.range n, (q.coeff i).natAbs
  have hH : q ∈ box n H := by
    refine ⟨hq, (degree_eq_iff_natDegree_eq hq.ne_zero).mpr hdq, fun i hi ↦ ?_⟩
    have h1 : (q.coeff i).natAbs ≤ H :=
      Finset.single_le_sum (f := fun i ↦ (q.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hi)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have hrad : ℓ ∣ radD F := Finset.dvd_prod_of_mem _ hpf
  have h1 := local_rad_divides hH x hmin hrad
  have hR0 : Ideal.absNorm (redIdeal F) ≠ 0 := by
    intro h; rw [h] at h1
    have h2 := disc_red_val F hpf
    -- the reduced ideal has nonzero norm
    have hd' := map_dvd Ideal.absNorm (different_radical F)
    rw [map_mul, h, mul_zero, zero_dvd_iff] at hd'
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at hd'
    have : (radD F * (Module.finrank ℚ F).factorial : ℤ) ^ Module.finrank ℚ F ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.mul_pos (radD_pos F) (Nat.factorial_pos _)).ne')
    push_cast at hd'
    rw [NumberField.RingOfIntegers.rank] at hd'
    exact (Int.natAbs_eq_zero.not.mpr this) (by rw [hd'])
  have hv1 : n - localIndex q ℓ ≤ (Ideal.absNorm (redIdeal F)).factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization hR0).mp h1
  have hv2 := disc_red_val F hpf
  rw [hd] at hv2
  have hfac : (n.factorial).factorization ℓ = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := (Nat.Prime.dvd_factorial hℓ).mp h
    omega
  rw [hfac, ← hNdef] at hv2
  simp only [add_zero, mul_one] at hv2
  have hle : localIndex q ℓ ≤ n := by
    have := idx_le hH hℓ
    rw [idx_eq] at this
    exact this
  rw [idx_eq]
  omega

/-- For fixed degree `n ≥ 3`, the primes dividing `badPart n` contribute a bounded factor to the
absolute discriminant. -/
private theorem disc_le_good (n : ℕ) (hn : 3 ≤ n) : ∃ C : ℝ, ∀ E : NF, Module.finrank ℚ E.val = n →
    ((NumberField.discr E.val).natAbs : ℝ) ≤ C * ∏ ℓ ∈ goodDisc n E.val,
      (ℓ : ℝ) ^ ((NumberField.discr E.val).natAbs.factorization ℓ) := by
  classical
  refine ⟨∏ p ∈ (badPart n).primeFactors, (p : ℝ) ^ (n * (1 + n.factorial.factorization p)),
    fun E hE ↦ ?_⟩
  set N := (NumberField.discr E.val).natAbs with hNdef
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E.val)
  have hsplit : (N : ℝ) = (∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p ∣ badPart n),
      (p : ℝ) ^ N.factorization p) *
      ∏ p ∈ N.primeFactors.filter (fun p ↦ p ∣ badPart n), (p : ℝ) ^ N.factorization p := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN0]
    push_cast
    rfl
  have hgood : goodDisc n E.val = N.primeFactors.filter (fun p ↦ ¬ p ∣ badPart n) := rfl
  rw [hsplit, hgood, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hbad0 : badPart n ≠ 0 := (badPart_pos hn).ne'
  calc ∏ p ∈ N.primeFactors.filter (fun p ↦ p ∣ badPart n), (p : ℝ) ^ N.factorization p
      ≤ ∏ p ∈ N.primeFactors.filter (fun p ↦ p ∣ badPart n),
          (p : ℝ) ^ (n * (1 + n.factorial.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        intro p hp
        obtain ⟨hpN, -⟩ := Finset.mem_filter.mp hp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpN).one_lt.le
        apply pow_le_pow_right₀ hp1
        have := disc_red_val E.val hpN
        rw [hE, ← hNdef] at this
        omega
    _ ≤ ∏ p ∈ (badPart n).primeFactors, (p : ℝ) ^ (n * (1 + n.factorial.factorization p)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀
        · intro p hp
          obtain ⟨hpN, hpb⟩ := Finset.mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpN, hpb, hbad0⟩
        · intro p _; positivity
        · intro p hp _
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
          exact one_le_pow₀ hp1

/-- The product of the `goodDisc n F` prime powers in the absolute discriminant is at most the
absolute discriminant. -/
private lemma prod_good_le (n : ℕ) (F : Type) [Field F] [NumberField F] :
    ∏ ℓ ∈ goodDisc n F, (ℓ : ℝ) ^ ((NumberField.discr F).natAbs.factorization ℓ) ≤
      ((NumberField.discr F).natAbs : ℝ) := by
  set N := (NumberField.discr F).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have hsub : goodDisc n F ⊆ N.primeFactors := Finset.filter_subset _ _
  have hdvd : ∏ ℓ ∈ goodDisc n F, ℓ ^ (N.factorization ℓ) ∣ N := by
    have h1 : ∏ ℓ ∈ goodDisc n F, ℓ ^ (N.factorization ℓ) ∣
        ∏ ℓ ∈ N.primeFactors, ℓ ^ (N.factorization ℓ) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h2 : ∏ ℓ ∈ N.primeFactors, ℓ ^ (N.factorization ℓ) = N :=
      (Nat.prod_primeFactors_pow_factorization hN).symm
    rwa [h2] at h1
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  exact_mod_cast this

/-- The primes of `goodDisc n F` exceed `n`. -/
private lemma lt_of_goodDisc {n : ℕ} {F : Type} [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ∈ goodDisc n F) : n < ℓ := by
  have hp := goodDisc_prime n F ℓ hℓ
  by_contra h
  push Not at h
  exact (Finset.mem_filter.mp hℓ).2 (Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos h) _)

/-- For `n ≥ 4`, there are `c` and `C₀` such that each field `E` of `remainderFields n H` with
`|D_E| ≤ Y < 2 |D_E|` is generated by a complex root of some `q ∈ indexed n c C₀ Y`. -/
private theorem remainder_hunter (n : ℕ) (hn4 : 4 ≤ n) : ∃ c C₀ : ℝ, ∀ H : ℕ,
    ∀ E ∈ remainderFields n H, ∀ Y : ℝ, (|NumberField.discr E.val| : ℝ) ≤ Y →
    Y < 2 * (|NumberField.discr E.val| : ℝ) →
    ∃ q ∈ indexed n c C₀ Y, ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
  classical
  obtain ⟨c, hA1⟩ := remainder_generator n hn4
  obtain ⟨C₁, hA4⟩ := disc_le_good n (by omega)
  refine ⟨c, 2 * C₁, fun H E hE Y hY1 hY2 ↦ ?_⟩
  obtain ⟨q, hq, ⟨x, hx⟩, z, hz, he⟩ := hA1 H E hE Y hY1
  have hN : (|NumberField.discr E.val| : ℝ) = ((NumberField.discr E.val).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨q, ⟨hq, goodDisc n E.val, fun ℓ ↦ (NumberField.discr E.val).natAbs.factorization ℓ,
    ?_, ?_, ?_⟩, z, hz, he⟩
  · intro ℓ hℓ
    have hp := goodDisc_prime n E.val ℓ hℓ
    have hlt := lt_of_goodDisc hℓ
    exact ⟨hp, hlt, two_le_disc_val (by omega) hE hℓ,
      disc_val_le_idx hE.1 hq.1 hq.2.1 x hx hp hlt⟩
  · have h4 := hA4 E hE.1
    rw [hN] at hY2
    linarith
  · exact (prod_good_le n E.val).trans (hN ▸ hY1)

/-- The count of these fields by discriminant, for degrees four and five. -/
theorem remainderFields_count (n : ℕ) (hn4 : 4 ≤ n) (hn5 : n ≤ 5) : ∃ C : ℝ, ∀ H : ℕ, ∀ X : ℝ,
    1 ≤ X → (({E ∈ remainderFields n H | (|NumberField.discr E.val| : ℝ) ≤ X}).ncard : ℝ) ≤
      C * X ^ (((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by
  classical
  obtain ⟨c, C₀, hA⟩ := remainder_hunter n hn4
  obtain ⟨C, hB⟩ := indexed_count n hn4 hn5 c C₀
  set a : ℝ := ((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000 with ha
  have ha1 : 1 ≤ a := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    rw [ha]; linarith
  refine ⟨2 * n * max C 0, fun H X hX ↦ ?_⟩
  set J : ℕ := Nat.log 2 ⌊X⌋₊ + 1 with hJ
  let Yj : ℕ → ℝ := fun j ↦ X / 2 ^ j
  have hX0 : ⌊X⌋₊ ≠ 0 := (Nat.floor_pos.mpr hX).ne'
  have hYj1 : ∀ j < J, 1 ≤ Yj j := by
    intro j hj
    have hj' : j ≤ Nat.log 2 ⌊X⌋₊ := Nat.lt_succ_iff.mp hj
    have h1 : 2 ^ j ≤ ⌊X⌋₊ := (Nat.pow_le_pow_right (by norm_num) hj').trans
      (Nat.pow_log_le_self 2 hX0)
    have h2 : (2 : ℝ) ^ j ≤ X := by
      calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ X := Nat.floor_le (by linarith)
    simp only [Yj]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let Q := ⋃ j ∈ Finset.range J, indexed n c C₀ (Yj j)
  have hQf : Q.Finite := (Finset.range J).finite_toSet.biUnion
    (fun j hj ↦ (hB (Yj j) (hYj1 j (Finset.mem_range.mp hj))).1)
  have hdeg : ∀ q ∈ Q, q.natDegree ≤ n := by
    intro q hq
    obtain ⟨j, -, hq⟩ := Set.mem_iUnion₂.mp hq
    exact hq.1.2.1.le
  have hU : ∀ E ∈ {E ∈ remainderFields n H | (|NumberField.discr E.val| : ℝ) ≤ X},
      ∃ q ∈ Q, ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
    rintro E ⟨hE, hDX⟩
    set D : ℝ := (|NumberField.discr E.val| : ℝ) with hDdef
    have hD1 : 1 ≤ D := one_le_abs_discr E
    have hD0 : 0 < D := by linarith
    have hXD : 1 ≤ X / D := by rw [le_div_iff₀ hD0]; linarith
    set j := Nat.log 2 ⌊X / D⌋₊ with hjdef
    have hfl : ⌊X / D⌋₊ ≠ 0 := (Nat.floor_pos.mpr hXD).ne'
    have h1 : (2 : ℝ) ^ j ≤ X / D := by
      have := Nat.pow_log_le_self 2 hfl
      calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊X / D⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ X / D := Nat.floor_le (by positivity)
    have h2 : X / D < (2 : ℝ) ^ (j + 1) := by
      have h5 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊X / D⌋₊
      have h3 : X / D < (⌊X / D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : (⌊X / D⌋₊ : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at h4
      linarith
    have hjJ : j < J := by
      have h6 : ⌊X / D⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (div_le_self (by linarith) hD1)
      exact Nat.lt_succ_of_le (Nat.log_mono_right h6)
    have hY1 : D ≤ Yj j := by
      simp only [Yj]
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hD0] at h1
      linarith
    have hY2 : Yj j < 2 * D := by
      simp only [Yj]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hD0, pow_succ] at h2
      linarith
    obtain ⟨q, hq, z, hz, he⟩ := hA H E hE (Yj j) hY1 hY2
    exact ⟨q, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjJ, hq⟩, z, hz, he⟩
  obtain ⟨-, hcount⟩ := field_pool_count hQf hdeg hU
  have hQ : (Q.ncard : ℝ) ≤ ∑ j ∈ Finset.range J, max C 0 * (Yj j) ^ a := by
    have h := (Finset.range J).set_ncard_biUnion_le (fun j ↦ indexed n c C₀ (Yj j))
    calc (Q.ncard : ℝ) ≤ ∑ j ∈ Finset.range J, ((indexed n c C₀ (Yj j)).ncard : ℝ) := by
          exact_mod_cast h
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦
          (hB (Yj j) (hYj1 j (Finset.mem_range.mp hj))).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hgeo : ∑ j ∈ Finset.range J, max C 0 * (Yj j) ^ a ≤ 2 * max C 0 * X ^ a := by
    have hterm : ∀ j, (Yj j) ^ a ≤ X ^ a * (1 / 2) ^ j := by
      intro j
      simp only [Yj]
      rw [Real.div_rpow (by linarith) (by positivity), div_le_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ a := by
        calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((2 : ℝ) ^ j) ^ a :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ha1
      have h3 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have h4 : (1 : ℝ) ≤ (1 / 2) ^ j * ((2 : ℝ) ^ j) ^ a := by
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
        linarith
      have h5 : 0 ≤ X ^ a := Real.rpow_nonneg (by linarith) a
      nlinarith
    calc ∑ j ∈ Finset.range J, max C 0 * (Yj j) ^ a
        ≤ ∑ j ∈ Finset.range J, max C 0 * (X ^ a * (1 / 2) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (le_max_right _ _)
      _ = max C 0 * X ^ a * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ max C 0 * X ^ a * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le J)
            (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) a))
      _ = 2 * max C 0 * X ^ a := by ring
  calc (({E ∈ remainderFields n H | (|NumberField.discr E.val| : ℝ) ≤ X}).ncard : ℝ)
      ≤ (Q.ncard : ℝ) * n := by exact_mod_cast hcount
    _ ≤ (2 * max C 0 * X ^ a) * n :=
        mul_le_mul_of_nonneg_right (hQ.trans hgeo) (Nat.cast_nonneg _)
    _ = 2 * n * max C 0 * X ^ a := by ring

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
