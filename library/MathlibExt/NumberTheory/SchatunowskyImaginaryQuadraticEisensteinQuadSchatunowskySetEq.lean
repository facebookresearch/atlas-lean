/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound

/-!
# The first three Schatunowsky sets of the Eisenstein integers

This module proves `MetaMathlibExt.eisenstein_quadSchatunowskySet_eq`.
-/

open NumberField

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- A concrete model of the ring of integers of a field of discriminant `-3`: a root `ζ` of
`X ^ 2 + X + 1` such that `1, ζ` is an integral basis, together with the norm formula. -/
private structure EisModel (K : Type*) [Field K] [NumberField K] where
  ζ : 𝓞 K
  hζ : ζ ^ 2 + ζ + 1 = 0
  span : ∀ x : 𝓞 K, ∃ a b : ℤ, x = a + b * ζ
  ind : ∀ a b : ℤ, (a : 𝓞 K) + b * ζ = 0 → a = 0 ∧ b = 0
  norm : ∀ a b : ℤ,
    (Ideal.absNorm (Ideal.span {(a : 𝓞 K) + b * ζ}) : ℤ) = a ^ 2 - a * b + b ^ 2

private theorem nrComplexPlaces_odd {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -3) : Odd (InfinitePlace.nrComplexPlaces K) := by
  have hsign := sign_discr K
  rw [hK] at hsign
  rcases Nat.even_or_odd (InfinitePlace.nrComplexPlaces K) with h | h
  · rw [h.neg_one_pow] at hsign
    exact absurd hsign (by decide)
  · exact h

private theorem finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -3) : Module.finrank ℚ K = 2 := by
  have hodd := nrComplexPlaces_odd hK
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h1 : 1 < Module.finrank ℚ K := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hge := abs_discr_ge h1
  rw [hK] at hge
  by_contra hne
  have h3 : 3 ≤ Module.finrank ℚ K := by omega
  have hpi := Real.pi_gt_three
  have hb : (1 : ℝ) ≤ 3 * Real.pi / 4 := by linarith
  have hmono : (3 * Real.pi / 4) ^ 3 ≤ (3 * Real.pi / 4) ^ Module.finrank ℚ K :=
    pow_le_pow_right₀ hb h3
  have hcube : (9 / 4 : ℝ) ^ 3 ≤ (3 * Real.pi / 4) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  norm_num at hge
  linarith

private theorem isPID_of_discr {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -3) : IsPrincipalIdealRing (𝓞 K) := by
  have h2 := finrank_eq_two hK
  have hodd := nrComplexPlaces_odd hK
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [hK, h2, hc]
  have hpi := Real.pi_gt_three
  norm_num [Nat.factorial]
  nlinarith

/-- Coordinates in a two-element basis `1, w`. -/
private theorem basis_pair_repr {K : Type*} [Field K] [NumberField K] (w : 𝓞 K)
    (hli : LinearIndependent ℤ ![(1 : 𝓞 K), w])
    (hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), w])) (p q : ℤ) (i : Fin 2) :
    (Module.Basis.mk hli hsp).repr ((p : 𝓞 K) + q * w) i = ![p, q] i := by
  have h : ((p : 𝓞 K) + q * w) = (Module.Basis.mk hli hsp).equivFun.symm ![p, q] := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp [Module.Basis.mk_apply, zsmul_eq_mul]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

private theorem pair_li {K : Type*} [Field K] [NumberField K] (w : 𝓞 K)
    (hind : ∀ p q : ℤ, (p : 𝓞 K) + q * w = 0 → p = 0 ∧ q = 0) :
    LinearIndependent ℤ ![(1 : 𝓞 K), w] := by
  rw [LinearIndependent.pair_iff]
  intro p q h
  exact hind p q (by simpa [zsmul_eq_mul] using h)

private theorem pair_sp {K : Type*} [Field K] [NumberField K] (w : 𝓞 K)
    (hspan : ∀ x : 𝓞 K, ∃ p q : ℤ, x = p + q * w) :
    ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), w]) := by
  intro x _
  obtain ⟨p, q, rfl⟩ := hspan x
  have h0 : (1 : 𝓞 K) ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), w]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : w ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), w]) :=
    Submodule.subset_span ⟨1, rfl⟩
  have := Submodule.add_mem _ (Submodule.smul_mem _ p h0) (Submodule.smul_mem _ q h1)
  simpa [zsmul_eq_mul] using this

/-- An integral basis of the form `1, c`. -/
private theorem exists_basis_one {K : Type*} [Field K] [NumberField K]
    (h2 : Module.finrank ℤ (𝓞 K) = 2) :
    ∃ c : 𝓞 K, (∀ x : 𝓞 K, ∃ p q : ℤ, x = p + q * c) ∧
      (∀ p q : ℤ, (p : 𝓞 K) + q * c = 0 → p = 0 ∧ q = 0) := by
  classical
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.finBasisOfFinrankEq ℤ (𝓞 K) h2
  have hdec : ∀ x : 𝓞 K, x = (b.repr x 0 : 𝓞 K) * b 0 + (b.repr x 1 : 𝓞 K) * b 1 := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    simp [Fin.sum_univ_two, zsmul_eq_mul]
  have hli : ∀ p q : ℤ, (p : 𝓞 K) * b 0 + (q : 𝓞 K) * b 1 = 0 → p = 0 ∧ q = 0 := by
    intro p q h
    have := Fintype.linearIndependent_iff.mp b.linearIndependent ![p, q]
      (by simpa [Fin.sum_univ_two, zsmul_eq_mul] using h)
    exact ⟨this 0, this 1⟩
  set u := b.repr 1 0 with hu
  set v := b.repr 1 1 with hv
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * b 0 + (v : 𝓞 K) * b 1 := hdec 1
  have hcop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨u', hu'⟩ := Int.gcd_dvd_left u v
    obtain ⟨v', hv'⟩ := Int.gcd_dvd_right u v
    have hunit : IsUnit (((Int.gcd u v : ℤ)) : 𝓞 K) := by
      refine IsUnit.of_mul_eq_one ((u' : 𝓞 K) * b 0 + (v' : 𝓞 K) * b 1) ?_
      calc (((Int.gcd u v : ℤ)) : 𝓞 K) * ((u' : 𝓞 K) * b 0 + (v' : 𝓞 K) * b 1)
          = ((Int.gcd u v * u' : ℤ) : 𝓞 K) * b 0 + ((Int.gcd u v * v' : ℤ) : 𝓞 K) * b 1 := by
            push_cast; ring
        _ = 1 := by rw [← hu', ← hv', h1]
    have hn := hunit.map (Algebra.norm ℤ)
    rw [← eq_intCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, h2, Int.isUnit_iff] at hn
    have hd0 : (0 : ℤ) ≤ (Int.gcd u v : ℤ) := by positivity
    have : ((Int.gcd u v : ℕ) : ℤ) = 1 := by
      rcases hn with hn | hn <;> nlinarith
    exact_mod_cast this
  obtain ⟨r, s, hrs⟩ := hcop
  have hrs' : (r : 𝓞 K) * u + (s : 𝓞 K) * v = 1 := by exact_mod_cast hrs
  refine ⟨-(s : 𝓞 K) * b 0 + (r : 𝓞 K) * b 1, ?_, ?_⟩
  · intro x
    refine ⟨b.repr x 0 * r + b.repr x 1 * s, -(b.repr x 0) * v + b.repr x 1 * u, ?_⟩
    have hx := hdec x
    push_cast
    linear_combination hx - ((b.repr x 0 : 𝓞 K) * r + (b.repr x 1 : 𝓞 K) * s) * h1 -
      ((b.repr x 0 : 𝓞 K) * b 0 + (b.repr x 1 : 𝓞 K) * b 1) * hrs'
  · intro p q h
    have h' : ((p * u - q * s : ℤ) : 𝓞 K) * b 0 + ((p * v + q * r : ℤ) : 𝓞 K) * b 1 = 0 := by
      push_cast
      linear_combination h - (p : 𝓞 K) * h1
    obtain ⟨e1, e2⟩ := hli _ _ h'
    constructor
    · linear_combination r * e1 + s * e2 - p * hrs
    · linear_combination u * e2 - v * e1 - q * hrs

private theorem exists_model {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) :
    Nonempty (EisModel K) := by
  classical
  have h2 : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [RingOfIntegers.rank]
    exact finrank_eq_two hK
  obtain ⟨c, hspanc, hindc⟩ := exists_basis_one h2
  let bc := Module.Basis.mk (pair_li c hindc) (pair_sp c hspanc)
  have hbc0 : bc 0 = 1 := by simp [bc, Module.Basis.mk_apply]
  have hbc1 : bc 1 = c := by simp [bc, Module.Basis.mk_apply]
  set A := bc.repr (c * c) 0 with hA
  set B := bc.repr (c * c) 1 with hB
  have hcc : c * c = (A : 𝓞 K) + (B : 𝓞 K) * c := by
    conv_lhs => rw [← bc.sum_repr (c * c)]
    simp [Fin.sum_univ_two, zsmul_eq_mul, hbc0, hbc1, hA, hB]
  have htr1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    have := Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) 1
    rw [map_one, h2] at this
    simpa using this
  have htrc : Algebra.trace ℤ (𝓞 K) c = B := by
    rw [Algebra.trace_eq_matrix_trace bc, Matrix.trace_fin_two,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hbc0, hbc1,
      mul_one]
    have h0 : bc.repr c 0 = 0 := by
      rw [← hbc1, Module.Basis.repr_self]
      simp
    rw [h0, zero_add]
  have htrint : ∀ z : ℤ, Algebra.trace ℤ (𝓞 K) (z : 𝓞 K) = 2 * z := by
    intro z
    have := Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) z
    rw [h2, algebraMap_int_eq, eq_intCast] at this
    simpa using this
  have htrcc : Algebra.trace ℤ (𝓞 K) (c * c) = 2 * A + B * B := by
    rw [hcc, map_add, htrint, ← zsmul_eq_mul, LinearMap.map_smul_of_tower, htrc]
    simp
  have hd := NumberField.discr_eq_discr K bc
  rw [Module.Basis.coe_mk, hK, Algebra.discr_def, Matrix.det_fin_two] at hd
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul] at hd
  rw [htr1, htrc, htrcc] at hd
  have hAB : 4 * A + B ^ 2 = -3 := by linear_combination hd
  obtain ⟨m, hm⟩ : ∃ m : ℤ, B = 2 * m + 1 := by
    rcases Int.even_or_odd B with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have : (4 : ℤ) ∣ -3 := ⟨A + m ^ 2, by rw [← hAB, hm]; ring⟩
      norm_num at this
    · exact ⟨m, hm⟩
  have hA' : A + m ^ 2 + m + 1 = 0 := by
    rw [hm] at hAB
    linarith
  have hA'' : (A : 𝓞 K) + (m : 𝓞 K) ^ 2 + m + 1 = 0 := by exact_mod_cast hA'
  set ζ := c - ((m + 1 : ℤ) : 𝓞 K) with hζdef
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    rw [hζdef]
    have hBc : (B : 𝓞 K) = 2 * m + 1 := by rw [hm]; push_cast; ring
    rw [hBc] at hcc
    push_cast
    linear_combination hcc + hA''
  have hspan : ∀ x : 𝓞 K, ∃ a b : ℤ, x = a + b * ζ := by
    intro x
    obtain ⟨p, q, rfl⟩ := hspanc x
    refine ⟨p + q * (m + 1), q, ?_⟩
    rw [hζdef]
    push_cast
    ring
  have hind : ∀ a b : ℤ, (a : 𝓞 K) + b * ζ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h' : ((a - b * (m + 1) : ℤ) : 𝓞 K) + (b : 𝓞 K) * c = 0 := by
      rw [hζdef] at h
      push_cast at h ⊢
      linear_combination h
    obtain ⟨e1, e2⟩ := hindc _ _ h'
    refine ⟨?_, e2⟩
    rw [e2] at e1
    linarith
  let bz := Module.Basis.mk (pair_li ζ hind) (pair_sp ζ hspan)
  have hbz0 : bz 0 = 1 := by simp [bz, Module.Basis.mk_apply]
  have hbz1 : bz 1 = ζ := by simp [bz, Module.Basis.mk_apply]
  have hnorm : ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * ζ) = a ^ 2 - a * b + b ^ 2 := by
    intro a b
    rw [Algebra.norm_eq_matrix_det bz, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, hbz0, hbz1, mul_one]
    have hmulζ : ((a : 𝓞 K) + b * ζ) * ζ = ((-b : ℤ) : 𝓞 K) + ((a - b : ℤ) : 𝓞 K) * ζ := by
      push_cast
      linear_combination (b : 𝓞 K) * hζ
    rw [hmulζ]
    simp only [bz, basis_pair_repr]
    simp
    ring
  refine ⟨⟨ζ, hζ, hspan, hind, fun a b => ?_⟩⟩
  rw [Ideal.absNorm_span_singleton, hnorm, Int.natCast_natAbs, abs_of_nonneg]
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-- The norm form `a ^ 2 - a b + b ^ 2` never takes a value `≡ 2 (mod 3)`. -/
private theorem normForm_ne (c d n : ℤ) (hn : n % 3 = 2) : c ^ 2 - c * d + d ^ 2 ≠ n := by
  intro h
  have key : ∀ x y : ZMod 3, x ^ 2 - x * y + y ^ 2 ≠ 2 := by decide
  apply key (c : ZMod 3) (d : ZMod 3)
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  rw [h3, ← ZMod.intCast_mod]
  simp only [Nat.cast_ofNat, hn]
  rfl

private theorem absNorm_span_mul {K : Type*} [Field K] [NumberField K] (x y : 𝓞 K) :
    Ideal.absNorm (Ideal.span {x * y}) =
      Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm (Ideal.span {y}) := by
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul]

private theorem isUnit_of_absNorm_eq_one {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (h : Ideal.absNorm (Ideal.span {x}) = 1) : IsUnit x := by
  rw [Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at h
  exact h

private theorem absNorm_eq_one_of_isUnit {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (h : IsUnit x) : Ideal.absNorm (Ideal.span {x}) = 1 := by
  rw [Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top]
  exact h

private theorem ne_zero_of_absNorm_pos {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (h : 0 < Ideal.absNorm (Ideal.span {x})) : x ≠ 0 := by
  rintro rfl
  simp at h

private theorem absNorm_pos_of_ne_zero {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (h : x ≠ 0) : 0 < Ideal.absNorm (Ideal.span {x}) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact h

private theorem absNorm_eq_of_eq {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    (x : 𝓞 K) (a b : ℤ) (n : ℕ) (hx : x = a + b * E.ζ) (hn : a ^ 2 - a * b + b ^ 2 = n) :
    Ideal.absNorm (Ideal.span {x}) = n := by
  have := E.norm a b
  rw [← hx, hn] at this
  exact_mod_cast this

private theorem prime_of_absNorm_prime {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (h : (Ideal.absNorm (Ideal.span {x})).Prime) : Prime x := by
  have hx0 : x ≠ 0 := ne_zero_of_absNorm_pos h.pos
  exact (Ideal.span_singleton_prime hx0).mp (Ideal.isPrime_of_irreducible_absNorm h)

/-- An element of norm `p ^ 2` with `p ≡ 2 (mod 3)` prime is a prime element. -/
private theorem prime_of_absNorm_sq {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {x : 𝓞 K} {p : ℕ} (hp : p.Prime) (hp3 : (p : ℤ) % 3 = 2)
    (h : Ideal.absNorm (Ideal.span {x}) = p ^ 2) : Prime x := by
  have hp1 : 1 < p := hp.one_lt
  have hirr : Irreducible x := by
    refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [absNorm_eq_one_of_isUnit hu] at h
      nlinarith
    · rw [hab, absNorm_span_mul] at h
      have hdvd : Ideal.absNorm (Ideal.span {a}) ∣ p ^ 2 := ⟨_, h.symm⟩
      obtain ⟨k, hk, hka⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases k
      · left
        exact isUnit_of_absNorm_eq_one (by simpa using hka)
      · exfalso
        obtain ⟨c, d, rfl⟩ := E.span a
        have := E.norm c d
        rw [hka, pow_one] at this
        exact normForm_ne c d p hp3 this.symm
      · right
        rw [hka] at h
        apply isUnit_of_absNorm_eq_one
        have hp2 : 0 < p ^ 2 := by positivity
        nlinarith
  exact hirr.prime

private theorem isCoprime_natCast {K : Type*} [Field K] [NumberField K] (m n : ℕ)
    (h : Nat.Coprime m n) : IsCoprime (m : 𝓞 K) (n : 𝓞 K) := by
  have := (Nat.isCoprime_iff_coprime.mpr h).map (Int.castRingHom (𝓞 K))
  simpa using this

/-- In a prime ideal, a prime element generates the ideal. -/
private theorem eq_span_of_mem {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) {x : 𝓞 K} (hx : Prime x) (h : x ∈ P) : P = Ideal.span {x} := by
  have hxP : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  have hmax : (Ideal.span {x}).IsMaximal :=
    hxP.isMaximal (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hx.ne_zero)
  exact (hmax.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h)).symm

/-- Some rational prime factor of a nonzero natural number in a prime ideal lies in it. -/
private theorem exists_prime_mem {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) : ∀ n : ℕ, (n : 𝓞 K) ∈ P → n ≠ 0 →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : 𝓞 K) ∈ P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hn0
    by_cases h1 : n = 1
    · subst h1
      exact absurd ((Ideal.eq_top_iff_one P).mpr (by simpa using hn)) hP.ne_top
    · have hmin : n.minFac.Prime := Nat.minFac_prime h1
      have hfac : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
      have hcast : (n : 𝓞 K) = (n.minFac : 𝓞 K) * ((n / n.minFac : ℕ) : 𝓞 K) := by
        conv_lhs => rw [hfac]
        push_cast
        ring
      rw [hcast] at hn
      rcases hP.mem_or_mem hn with h | h
      · exact ⟨n.minFac, hmin, Nat.minFac_dvd n, h⟩
      · have hlt : n / n.minFac < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hmin.one_lt
        have hne : n / n.minFac ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hfac
          exact hn0 hfac
        obtain ⟨p, hp, hpd, hpP⟩ := ih _ hlt h hne
        exact ⟨p, hp, hpd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)), hpP⟩

private theorem absNorm_natCast {K : Type*} [Field K] [NumberField K] (E : EisModel K) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 2 :=
  absNorm_eq_of_eq E _ n 0 (n ^ 2) (by simp) (by push_cast; ring)

private theorem absNorm_pi {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {E.ζ - 1}) = 3 :=
  absNorm_eq_of_eq E _ (-1) 1 3 (by push_cast; ring) (by norm_num)

private theorem absNorm_two {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 4 :=
  absNorm_eq_of_eq E _ 2 0 4 (by push_cast; ring) (by norm_num)

private theorem absNorm_rho {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {3 + E.ζ}) = 7 :=
  absNorm_eq_of_eq E _ 3 1 7 (by push_cast; ring) (by norm_num)

private theorem absNorm_rho' {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {2 - E.ζ}) = 7 :=
  absNorm_eq_of_eq E _ 2 (-1) 7 (by push_cast; ring) (by norm_num)

private theorem absNorm_sigma {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {4 + E.ζ}) = 13 :=
  absNorm_eq_of_eq E _ 4 1 13 (by push_cast; ring) (by norm_num)

private theorem absNorm_sigma' {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {3 - E.ζ}) = 13 :=
  absNorm_eq_of_eq E _ 3 (-1) 13 (by push_cast; ring) (by norm_num)

private theorem absNorm_tau {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {5 + 2 * E.ζ}) = 19 :=
  absNorm_eq_of_eq E _ 5 2 19 (by push_cast; ring) (by norm_num)

private theorem absNorm_tau' {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    Ideal.absNorm (Ideal.span {3 - 2 * E.ζ}) = 19 :=
  absNorm_eq_of_eq E _ 3 (-2) 19 (by push_cast; ring) (by norm_num)

private theorem prime_two {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] : Prime (2 : 𝓞 K) :=
  prime_of_absNorm_sq E (p := 2) Nat.prime_two (by norm_num) (by rw [absNorm_two E]; norm_num)

private theorem prime_natCast {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {p : ℕ} (hp : p.Prime) (hp3 : (p : ℤ) % 3 = 2) :
    Prime (p : 𝓞 K) :=
  prime_of_absNorm_sq E hp hp3 (absNorm_natCast E p)

private theorem pi_mul_pi {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (E.ζ - 1) * (E.ζ - 1) = 3 * (-E.ζ) := by
  linear_combination E.hζ

private theorem pi_dvd_three {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (E.ζ - 1) ∣ (3 : 𝓞 K) :=
  ⟨(E.ζ - 1) * (E.ζ + 1), by linear_combination (2 - E.ζ) * E.hζ⟩

private theorem rho_mul {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (3 + E.ζ) * (2 - E.ζ) = 7 := by
  linear_combination -E.hζ

private theorem sigma_mul {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (4 + E.ζ) * (3 - E.ζ) = 13 := by
  linear_combination -E.hζ

private theorem tau_mul {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (5 + 2 * E.ζ) * (3 - 2 * E.ζ) = 19 := by
  linear_combination -4 * E.hζ

private theorem rho_coprime {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    IsCoprime (3 + E.ζ) (2 - E.ζ) :=
  ⟨3 - 2 * (2 - E.ζ), 3, by linear_combination 2 * E.hζ⟩

private theorem sigma_coprime {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    IsCoprime (4 + E.ζ) (3 - E.ζ) :=
  ⟨2 - (3 - E.ζ), 2, by linear_combination E.hζ⟩

private theorem tau_coprime {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    IsCoprime (5 + 2 * E.ζ) (3 - 2 * E.ζ) :=
  ⟨3 * (3 - 2 * E.ζ) - 7, -7, by linear_combination -12 * E.hζ⟩

private theorem zeta_isUnit {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    IsUnit E.ζ :=
  IsUnit.of_mul_eq_one (-E.ζ - 1) (by linear_combination -E.hζ)

/-- The prime ideals of norm at most `19`. -/
private theorem small_prime {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hbot : P ≠ ⊥)
    (hle : Ideal.absNorm P ≤ 19) :
    P = Ideal.span {E.ζ - 1} ∨ P = Ideal.span {2} ∨ P = Ideal.span {3 + E.ζ} ∨
      P = Ideal.span {2 - E.ζ} ∨ P = Ideal.span {4 + E.ζ} ∨ P = Ideal.span {3 - E.ζ} ∨
      P = Ideal.span {5 + 2 * E.ζ} ∨ P = Ideal.span {3 - 2 * E.ζ} := by
  have hn := Ideal.absNorm_mem P
  have hn0 : Ideal.absNorm P ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact hbot
  obtain ⟨p, hp, hpn, hpP⟩ := exists_prime_mem hP _ hn hn0
  have hp19 : p ≤ 19 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans hle
  have hinert : ∀ q : ℕ, q.Prime → (q : ℤ) % 3 = 2 → (q : 𝓞 K) ∈ P → 19 < q ^ 2 → False := by
    intro q hq hq3 hqP hq19
    have := eq_span_of_mem hP (prime_natCast E hq hq3) hqP
    rw [this, absNorm_natCast E] at hle
    omega
  have hsplit : ∀ x y : 𝓞 K, Prime x → Prime y → x * y ∈ P →
      P = Ideal.span {x} ∨ P = Ideal.span {y} := by
    intro x y hx hy hxy
    rcases hP.mem_or_mem hxy with h | h
    · exact Or.inl (eq_span_of_mem hP hx h)
    · exact Or.inr (eq_span_of_mem hP hy h)
  have pr : ∀ x : 𝓞 K, (Ideal.absNorm (Ideal.span {x})).Prime → Prime x :=
    fun x hx => prime_of_absNorm_prime hx
  interval_cases p <;> norm_num at hp
  · exact Or.inr (Or.inl (eq_span_of_mem hP (prime_two E) (by exact_mod_cast hpP)))
  · left
    apply eq_span_of_mem hP (pr _ (by rw [absNorm_pi E]; norm_num))
    have h3 : (E.ζ - 1) * (E.ζ - 1) ∈ P := by
      rw [pi_mul_pi E]
      exact P.mul_mem_right _ (by exact_mod_cast hpP)
    rcases hP.mem_or_mem h3 with h | h <;> exact h
  · exact (hinert 5 (by norm_num) (by norm_num) hpP (by norm_num)).elim
  · have h7 : (3 + E.ζ) * (2 - E.ζ) ∈ P := by
      rw [rho_mul E]
      exact_mod_cast hpP
    rcases hsplit _ _ (pr _ (by rw [absNorm_rho E]; norm_num))
      (pr _ (by rw [absNorm_rho' E]; norm_num)) h7 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact (hinert 11 (by norm_num) (by norm_num) hpP (by norm_num)).elim
  · have h13 : (4 + E.ζ) * (3 - E.ζ) ∈ P := by
      rw [sigma_mul E]
      exact_mod_cast hpP
    rcases hsplit _ _ (pr _ (by rw [absNorm_sigma E]; norm_num))
      (pr _ (by rw [absNorm_sigma' E]; norm_num)) h13 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact (hinert 17 (by norm_num) (by norm_num) hpP (by norm_num)).elim
  · have h19 : (5 + 2 * E.ζ) * (3 - 2 * E.ζ) ∈ P := by
      rw [tau_mul E]
      exact_mod_cast hpP
    rcases hsplit _ _ (pr _ (by rw [absNorm_tau E]; norm_num))
      (pr _ (by rw [absNorm_tau' E]; norm_num)) h19 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Lower bounds for the norm of a prime ideal avoiding `α`, given the small primes dividing
`α`. -/
private theorem norm_ge_of_not_mem {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {α : 𝓞 K} {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hbot : P ≠ ⊥)
    (hαP : α ∉ P) :
    3 ≤ Ideal.absNorm P ∧ ((E.ζ - 1) ∣ α → 4 ≤ Ideal.absNorm P) ∧
      ((E.ζ - 1) ∣ α → 2 ∣ α → 7 ≤ Ideal.absNorm P) ∧
      ((E.ζ - 1) ∣ α → 2 ∣ α → (3 + E.ζ) ∣ α → (2 - E.ζ) ∣ α → 13 ≤ Ideal.absNorm P) ∧
      ((E.ζ - 1) ∣ α → 2 ∣ α → (3 + E.ζ) ∣ α → (2 - E.ζ) ∣ α → (4 + E.ζ) ∣ α →
        (3 - E.ζ) ∣ α → 19 ≤ Ideal.absNorm P) ∧
      ((E.ζ - 1) ∣ α → 2 ∣ α → (3 + E.ζ) ∣ α → (2 - E.ζ) ∣ α → (4 + E.ζ) ∣ α →
        (3 - E.ζ) ∣ α → (5 + 2 * E.ζ) ∣ α → (3 - 2 * E.ζ) ∣ α → 20 ≤ Ideal.absNorm P) := by
  by_cases hle : Ideal.absNorm P ≤ 19
  · rcases small_prime E hP hbot hle with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Ideal.mem_span_singleton] at hαP <;>
      simp only [absNorm_pi E, absNorm_two E, absNorm_rho E, absNorm_rho' E, absNorm_sigma E,
        absNorm_sigma' E, absNorm_tau E, absNorm_tau' E] <;>
      refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first | contradiction | norm_num
  · refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ _ => by omega,
      fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ _ => by omega⟩

/-- **Prime powers outside a Schatunowsky element.** If `α ∈ Q_ℓ` avoids a nonzero prime
ideal `P`, then `N(α) ≤ N(P) ^ (ℓ + 1)`. -/
private theorem norm_le_of_mem {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] {ℓ : ℕ} {α : 𝓞 K} (hα : α ∈ quadSchatunowskySet K ℓ)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hbot : P ≠ ⊥) (hαP : α ∉ P) :
    Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm P ^ (ℓ + 1) := by
  by_contra hn
  push Not at hn
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal P
  have hspan : Ideal.span {π} = P := hπ.symm
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hbot
    rw [← hspan]
    simp
  have hprime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hspan ▸ hP)
  have hnotdvd : ¬ π ∣ α := by
    intro hdvd
    apply hαP
    rw [← hspan]
    exact Ideal.mem_span_singleton.mpr hdvd
  have hcop : IsCoprime α (π ^ (ℓ + 1)) :=
    ((Prime.coprime_iff_not_dvd hprime).mpr hnotdvd).symm.pow_right
  have hβnorm : Ideal.absNorm (Ideal.span {π ^ (ℓ + 1)}) = Ideal.absNorm P ^ (ℓ + 1) := by
    rw [← Ideal.span_singleton_pow, hspan, map_pow]
  have hPge : 2 ≤ Ideal.absNorm P := by
    have hpos : 0 < Ideal.absNorm P := by
      rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
      exact hbot
    have hne1 : Ideal.absNorm P ≠ 1 := by
      intro h1
      exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    omega
  have hβgt : 1 < Ideal.absNorm (Ideal.span {π ^ (ℓ + 1)}) := by
    rw [hβnorm]
    exact one_lt_pow₀ (by omega) (by omega)
  have hΩ : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π ^ (ℓ + 1)})).card
      = ℓ + 1 := by
    have hirr : Irreducible P := (Ideal.prime_of_isPrime hbot hP).irreducible
    rw [← Ideal.span_singleton_pow, hspan, hirr.normalizedFactors_pow, Multiset.card_replicate]
  have hle := hα.2 (π ^ (ℓ + 1)) hβgt (hβnorm ▸ hn) hcop
  omega

/-- **Converse.** If every nonzero prime ideal `P` avoiding `α` has `N(α) ≤ N(P) ^ (ℓ + 1)`,
then `α ∈ Q_ℓ`. -/
private theorem mem_of_norm_le {K : Type*} [Field K] [NumberField K] {ℓ : ℕ} {α : 𝓞 K}
    (h1 : 1 < Ideal.absNorm (Ideal.span {α}))
    (h : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → α ∉ P →
      Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm P ^ (ℓ + 1)) :
    α ∈ quadSchatunowskySet K ℓ := by
  refine ⟨h1, fun β hβ1 hβlt hcop => ?_⟩
  by_contra hcard
  push Not at hcard
  set s := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {β}) with hs
  have hβ0 : Ideal.span {β} ≠ 0 := by
    intro h0
    rw [h0] at hβ1
    simp at hβ1
  have hprod : s.prod = Ideal.span {β} :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hβ0)
  have hnormβ : Ideal.absNorm (Ideal.span {β}) = (s.map Ideal.absNorm).prod := by
    rw [← hprod, map_multiset_prod]
  have hfac : ∀ Q ∈ s, Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm Q ^ (ℓ + 1) := by
    intro Q hQ
    have hQprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ0 : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    have hQdvd : Q ∣ Ideal.span {β} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    have hβQ : β ∈ Q := by
      rw [Ideal.dvd_iff_le] at hQdvd
      exact hQdvd (Ideal.mem_span_singleton_self β)
    have hQP : Q.IsPrime := Ideal.isPrime_of_prime hQprime
    apply h Q hQP hQ0
    intro hαQ
    obtain ⟨u, v, huv⟩ := hcop
    apply hQP.ne_top
    rw [Ideal.eq_top_iff_one, ← huv]
    exact Q.add_mem (Q.mul_mem_left u hαQ) (Q.mul_mem_left v hβQ)
  have hpow : Ideal.absNorm (Ideal.span {α}) ^ Multiset.card s ≤
      Ideal.absNorm (Ideal.span {β}) ^ (ℓ + 1) := by
    rw [hnormβ, ← Multiset.prod_map_pow]
    have := Multiset.pow_card_le_prod (s := s.map fun Q => Ideal.absNorm Q ^ (ℓ + 1))
      (a := Ideal.absNorm (Ideal.span {α})) (by
        intro x hx
        obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
        exact hfac Q hQ)
    simpa using this
  have hmono : Ideal.absNorm (Ideal.span {α}) ^ (ℓ + 1) ≤
      Ideal.absNorm (Ideal.span {α}) ^ Multiset.card s :=
    Nat.pow_le_pow_right (by omega) hcard
  have := (Nat.pow_le_pow_iff_left (by omega)).mp (hmono.trans hpow)
  omega

private theorem primorial_ge_41 (y : ℕ) (hy : 41 ≤ y) : 304250263527210 ≤ primorial y := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}
  have hsub : S ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
  have hval : (∏ p ∈ S, p) = 304250263527210 := by decide
  rw [← hval]
  exact Nat.le_of_dvd (primorial_pos y) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

private theorem primorial_ge_64 (y : ℕ) (hy : 64 ≤ y) : 117288381359406970983270 ≤ primorial y := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23,
    29, 31, 37, 41, 43, 47, 53, 59, 61}
  have hsub : S ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
  have hval : (∏ p ∈ S, p) = 117288381359406970983270 := by decide
  rw [← hval]
  exact Nat.le_of_dvd (primorial_pos y) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

private theorem exp_bound (y : ℝ) (hy : 120 ≤ y) : (y + 1) ^ 8 ≤ Real.exp (y / 3) := by
  have he1 := Real.exp_one_gt_d9
  have he5 : (121 : ℝ) < Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    have : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1.le 5
    nlinarith
  have hlin : y + 1 ≤ Real.exp (y / 24) := by
    have hsplit : Real.exp (y / 24) = Real.exp 5 * Real.exp ((y - 120) / 24) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hadd := Real.add_one_le_exp ((y - 120) / 24)
    have ht : 0 ≤ (y - 120) / 24 := by linarith
    rw [hsplit]
    nlinarith
  have hpow : (y + 1) ^ 8 ≤ Real.exp (y / 24) ^ 8 := pow_le_pow_left₀ (by linarith) hlin 8
  have hexp : Real.exp (y / 24) ^ 8 = Real.exp (y / 3) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

private theorem primorial_gt (y : ℕ) (hy : 41 ≤ y) : (y + 1) ^ 8 < primorial y := by
  rcases lt_or_ge y 64 with h64 | h64
  · have h1 := primorial_ge_41 y hy
    have h2 : (y + 1) ^ 8 ≤ 64 ^ 8 := Nat.pow_le_pow_left (by omega) 8
    omega
  rcases lt_or_ge y 120 with h120 | h120
  · have h1 := primorial_ge_64 y h64
    have h2 : (y + 1) ^ 8 ≤ 120 ^ 8 := Nat.pow_le_pow_left (by omega) 8
    omega
  have hθ := chebyshev_theta_gt_one_third (y : ℝ) (by exact_mod_cast (show 3 ≤ y by omega))
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hθ
  have hpos : (0 : ℝ) < primorial y := by exact_mod_cast primorial_pos y
  have hexp : Real.exp ((y : ℝ) / 3) < primorial y := by
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr hθ
  have hb := exp_bound (y : ℝ) (by exact_mod_cast h120)
  have : ((y + 1 : ℕ) : ℝ) ^ 8 < (primorial y : ℝ) := by push_cast; linarith
  exact_mod_cast this

private theorem mul_dvd_of_coprime_nat {K : Type*} [Field K] [NumberField K] {x α : 𝓞 K}
    {m : ℕ} (n : ℕ) (hxm : x ∣ (m : 𝓞 K)) (hmn : Nat.Coprime m n) (hx : x ∣ α)
    (hn : (n : 𝓞 K) ∣ α) : x * n ∣ α ∧ x * n ∣ ((m * n : ℕ) : 𝓞 K) :=
  ⟨((isCoprime_natCast m n hmn).of_isCoprime_of_dvd_left hxm).mul_dvd hx hn, by
    push_cast
    exact mul_dvd_mul_right hxm _⟩

private theorem natCast_dvd_of_pair {K : Type*} [Field K] [NumberField K] {x y α : 𝓞 K}
    {n : ℕ} (hxy : x * y = (n : 𝓞 K)) (hcop : IsCoprime x y) (hx : x ∣ α) (hy : y ∣ α) :
    (n : 𝓞 K) ∣ α := by
  rw [← hxy]
  exact hcop.mul_dvd hx hy

private theorem absNorm_le_of_dvd {K : Type*} [Field K] [NumberField K] {x α : 𝓞 K}
    (h : x ∣ α) (hα : α ≠ 0) :
    Ideal.absNorm (Ideal.span {x}) ≤ Ideal.absNorm (Ideal.span {α}) :=
  Nat.le_of_dvd (absNorm_pos_of_ne_zero hα)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr h))

/-- Products of the small primes dividing `α` divide `α`. -/
private theorem dvd_chain {K : Type*} [Field K] [NumberField K] (E : EisModel K) {α : 𝓞 K}
    (hπ : (E.ζ - 1) ∣ α) (h2 : (2 : 𝓞 K) ∣ α) :
    (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ α ∧
      ((3 + E.ζ) ∣ α → (2 - E.ζ) ∣ α →
        (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) ∣ α ∧
        ((4 + E.ζ) ∣ α → (3 - E.ζ) ∣ α →
          (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) ∣ α ∧
          ((5 + 2 * E.ζ) ∣ α → (3 - 2 * E.ζ) ∣ α →
            (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) *
              ((19 : ℕ) : 𝓞 K) ∣ α ∧
            (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) *
              ((19 : ℕ) : 𝓞 K) ∣ ((3 * 2 * 7 * 13 * 19 : ℕ) : 𝓞 K)))) := by
  obtain ⟨d2, m2⟩ := mul_dvd_of_coprime_nat (m := 3) 2 (by exact_mod_cast pi_dvd_three E)
    (by norm_num) hπ (by exact_mod_cast h2)
  refine ⟨d2, fun hρ hρ' => ?_⟩
  have h7 : ((7 : ℕ) : 𝓞 K) ∣ α :=
    natCast_dvd_of_pair (by exact_mod_cast rho_mul E) (rho_coprime E) hρ hρ'
  obtain ⟨d7, m7⟩ := mul_dvd_of_coprime_nat 7 m2 (by norm_num) d2 h7
  refine ⟨d7, fun hσ hσ' => ?_⟩
  have h13 : ((13 : ℕ) : 𝓞 K) ∣ α :=
    natCast_dvd_of_pair (by exact_mod_cast sigma_mul E) (sigma_coprime E) hσ hσ'
  obtain ⟨d13, m13⟩ := mul_dvd_of_coprime_nat 13 m7 (by norm_num) d7 h13
  refine ⟨d13, fun hτ hτ' => ?_⟩
  have h19 : ((19 : ℕ) : 𝓞 K) ∣ α :=
    natCast_dvd_of_pair (by exact_mod_cast tau_mul E) (tau_coprime E) hτ hτ'
  exact mul_dvd_of_coprime_nat 19 m13 (by norm_num) d13 h19

/-- **The tail.** No element of `Q_ℓ` with `ℓ ≤ 3` lies in all prime ideals of norm at most
`19`. -/
private theorem tail {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {ℓ : ℕ} (hℓ : ℓ ≤ 3) {α : 𝓞 K}
    (hα : α ∈ quadSchatunowskySet K ℓ)
    (hsmall : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → Ideal.absNorm P ≤ 19 → α ∈ P) :
    False := by
  classical
  set M := Ideal.absNorm (Ideal.span {α}) with hM
  have hM1 : 1 < M := hα.1
  have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
  have hover : ∀ p : ℕ, p.Prime → ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧
      Ideal.absNorm Q ∣ p ^ 2 ∧ p ∣ Ideal.absNorm Q := by
    intro p hp
    have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
      intro h
      have := absNorm_natCast E p
      rw [h, Ideal.absNorm_top] at this
      nlinarith [hp.two_le]
    obtain ⟨Q, hQmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hdvd : Ideal.absNorm Q ∣ p ^ 2 := by
      rw [← absNorm_natCast E p]
      exact Ideal.absNorm_dvd_absNorm_of_le hle
    have hQ1 : Ideal.absNorm Q ≠ 1 := fun h => hQmax.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    obtain ⟨k, -, hkQ⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hQ1 (by simpa using hkQ)
    have hQbot : Q ≠ ⊥ := by
      rintro rfl
      rw [Ideal.absNorm_bot] at hkQ
      exact (pow_pos hp.pos k).ne' hkQ.symm
    exact ⟨Q, hQmax.isPrime, hQbot, hdvd, hkQ ▸ dvd_pow_self p hk0⟩
  have hex : ∃ n : ℕ, ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ α ∉ Q ∧
      Ideal.absNorm Q = n := by
    obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
    obtain ⟨Q, hQ, hQb, -, hpQ⟩ := hover p hp
    refine ⟨_, Q, hQ, hQb, fun hαQ => ?_, rfl⟩
    have h1 : Ideal.absNorm Q ∣ M :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem Q).mpr hαQ)
    have := Nat.le_of_dvd (by omega) (hpQ.trans h1)
    omega
  obtain ⟨Q, hQ, hQb, hαQ, hQn⟩ := Nat.find_spec hex
  set q := Nat.find hex with hq
  have hmin : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → Ideal.absNorm P < q → α ∈ P := by
    intro P hP hPb hPq
    by_contra hαP
    exact Nat.find_min hex hPq ⟨P, hP, hPb, hαP, rfl⟩
  have hq20 : 20 ≤ q := by
    by_contra h
    exact hαQ (hsmall Q hQ hQb (by omega))
  have hMq : M ≤ q ^ 4 := by
    have := norm_le_of_mem hα hQ hQb hαQ
    rw [hQn] at this
    exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hdx : ∀ x : 𝓞 K, Prime x → Ideal.absNorm (Ideal.span {x}) < q → x ∣ α := by
    intro x hx hn
    have hspan : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
    have hb : Ideal.span {x} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact hx.ne_zero
    exact Ideal.mem_span_singleton.mp (hmin _ hspan hb hn)
  have pr : ∀ x : 𝓞 K, (Ideal.absNorm (Ideal.span {x})).Prime → Prime x :=
    fun x hx => prime_of_absNorm_prime hx
  have hπ := hdx _ (pr _ (by rw [absNorm_pi E]; norm_num)) (by rw [absNorm_pi E]; omega)
  have h2 := hdx _ (prime_two E) (by rw [absNorm_two E]; omega)
  have hρ := hdx _ (pr _ (by rw [absNorm_rho E]; norm_num)) (by rw [absNorm_rho E]; omega)
  have hρ' := hdx _ (pr _ (by rw [absNorm_rho' E]; norm_num)) (by rw [absNorm_rho' E]; omega)
  have hσ := hdx _ (pr _ (by rw [absNorm_sigma E]; norm_num)) (by rw [absNorm_sigma E]; omega)
  have hσ' := hdx _ (pr _ (by rw [absNorm_sigma' E]; norm_num))
    (by rw [absNorm_sigma' E]; omega)
  have hτ := hdx _ (pr _ (by rw [absNorm_tau E]; norm_num)) (by rw [absNorm_tau E]; omega)
  have hτ' := hdx _ (pr _ (by rw [absNorm_tau' E]; norm_num)) (by rw [absNorm_tau' E]; omega)
  obtain ⟨-, h3⟩ := dvd_chain E hπ h2
  obtain ⟨-, h4⟩ := h3 hρ hρ'
  obtain ⟨-, h5⟩ := h4 hσ hσ'
  obtain ⟨d19, m19⟩ := h5 hτ hτ'
  have hN19 := absNorm_le_of_dvd d19 hα0
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E] at hN19
  rcases le_or_gt q 25 with hq25 | hq25
  · have : q ^ 4 ≤ 25 ^ 4 := Nat.pow_le_pow_left hq25 4
    omega
  have h5' := hdx _ (prime_natCast E (p := 5) (by norm_num) (by norm_num))
    (by rw [absNorm_natCast E]; omega)
  obtain ⟨d5, m5⟩ := mul_dvd_of_coprime_nat 5 m19 (by norm_num) d19 h5'
  have hN5 := absNorm_le_of_dvd d5 hα0
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E] at hN5
  rcases le_or_gt q 121 with hq121 | hq121
  · have : q ^ 4 ≤ 121 ^ 4 := Nat.pow_le_pow_left hq121 4
    omega
  have h11 := hdx _ (prime_natCast E (p := 11) (by norm_num) (by norm_num))
    (by rw [absNorm_natCast E]; omega)
  obtain ⟨d11, m11⟩ := mul_dvd_of_coprime_nat 11 m5 (by norm_num) d5 h11
  have hN11 := absNorm_le_of_dvd d11 hα0
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E] at hN11
  rcases le_or_gt q 289 with hq289 | hq289
  · have : q ^ 4 ≤ 289 ^ 4 := Nat.pow_le_pow_left hq289 4
    omega
  have h17 := hdx _ (prime_natCast E (p := 17) (by norm_num) (by norm_num))
    (by rw [absNorm_natCast E]; omega)
  obtain ⟨d17, -⟩ := mul_dvd_of_coprime_nat 17 m11 (by norm_num) d11 h17
  have hN17 := absNorm_le_of_dvd d17 hα0
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E] at hN17
  rcases le_or_gt q 1681 with hq1681 | hq1681
  · have : q ^ 4 ≤ 1681 ^ 4 := Nat.pow_le_pow_left hq1681 4
    omega
  -- the generic range
  set y := Nat.sqrt (q - 1) with hy
  have hy41 : 41 ≤ y := Nat.le_sqrt.mpr (by omega)
  have hyq : y * y ≤ q - 1 := Nat.sqrt_le (q - 1)
  have hqy : q - 1 < (y + 1) * (y + 1) := Nat.lt_succ_sqrt (q - 1)
  have hprim : primorial y ∣ M := by
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hpr, hp⟩ := Finset.mem_filter.mp hp
      have hpy : p ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)
      obtain ⟨Q', hQ', hQ'b, hdvd, hpQ'⟩ := hover p hp
      have hle : Ideal.absNorm Q' < q := by
        have h1 := Nat.le_of_dvd (pow_pos hp.pos 2) hdvd
        have h2 : p ^ 2 ≤ y * y := by nlinarith
        omega
      have hαQ' := hmin Q' hQ' hQ'b hle
      exact hpQ'.trans (Ideal.absNorm_dvd_absNorm_of_le
        ((Ideal.span_singleton_le_iff_mem Q').mpr hαQ'))
  have h1 := Nat.le_of_dvd (by omega) hprim
  have h2 : q ≤ (y + 1) * (y + 1) := by omega
  have h3 : q ^ 4 ≤ (y + 1) ^ 8 := by
    calc q ^ 4 ≤ ((y + 1) * (y + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
      _ = (y + 1) ^ 8 := by ring
  have := primorial_gt y hy41
  omega

private theorem le_of_not_dvd {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] {ℓ : ℕ} {α x : 𝓞 K} (hα : α ∈ quadSchatunowskySet K ℓ)
    (hx : Prime x) (hndvd : ¬ x ∣ α) :
    Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {x}) ^ (ℓ + 1) :=
  norm_le_of_mem hα ((Ideal.span_singleton_prime hx.ne_zero).mpr hx)
    (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hx.ne_zero)
    (by rwa [Ideal.mem_span_singleton])

/-- **Necessary conditions for membership in `Q_ℓ`, `ℓ ≤ 3`.** -/
private theorem master_fwd {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {ℓ : ℕ} (hℓ : ℓ ≤ 3) {α : 𝓞 K}
    (hα : α ∈ quadSchatunowskySet K ℓ) :
    Ideal.absNorm (Ideal.span {α}) ≤ 3 ^ (ℓ + 1) ∨
      ((E.ζ - 1) ∣ α ∧ Ideal.absNorm (Ideal.span {α}) ≤ 4 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ α ∧ Ideal.absNorm (Ideal.span {α}) ≤ 7 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) ∣ α ∧
        Ideal.absNorm (Ideal.span {α}) ≤ 13 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) ∣ α ∧
        Ideal.absNorm (Ideal.span {α}) ≤ 19 ^ (ℓ + 1)) := by
  have pr : ∀ x : 𝓞 K, (Ideal.absNorm (Ideal.span {x})).Prime → Prime x :=
    fun x hx => prime_of_absNorm_prime hx
  have ppi := pr _ (by rw [absNorm_pi E]; norm_num)
  have prho := pr _ (by rw [absNorm_rho E]; norm_num)
  have prho' := pr _ (by rw [absNorm_rho' E]; norm_num)
  have psig := pr _ (by rw [absNorm_sigma E]; norm_num)
  have psig' := pr _ (by rw [absNorm_sigma' E]; norm_num)
  have ptau := pr _ (by rw [absNorm_tau E]; norm_num)
  have ptau' := pr _ (by rw [absNorm_tau' E]; norm_num)
  by_cases hπ : (E.ζ - 1) ∣ α
  swap
  · left
    simpa [absNorm_pi E] using le_of_not_dvd hα ppi hπ
  by_cases h2 : (2 : 𝓞 K) ∣ α
  swap
  · right; left
    exact ⟨hπ, by simpa [absNorm_two E] using le_of_not_dvd hα (prime_two E) h2⟩
  obtain ⟨d2, h3⟩ := dvd_chain E hπ h2
  by_cases hρ : (3 + E.ζ) ∣ α ∧ (2 - E.ζ) ∣ α
  swap
  · right; right; left
    refine ⟨d2, ?_⟩
    rcases not_and_or.mp hρ with h | h
    · simpa [absNorm_rho E] using le_of_not_dvd hα prho h
    · simpa [absNorm_rho' E] using le_of_not_dvd hα prho' h
  obtain ⟨d7, h4⟩ := h3 hρ.1 hρ.2
  by_cases hσ : (4 + E.ζ) ∣ α ∧ (3 - E.ζ) ∣ α
  swap
  · right; right; right; left
    refine ⟨d7, ?_⟩
    rcases not_and_or.mp hσ with h | h
    · simpa [absNorm_sigma E] using le_of_not_dvd hα psig h
    · simpa [absNorm_sigma' E] using le_of_not_dvd hα psig' h
  obtain ⟨d13, -⟩ := h4 hσ.1 hσ.2
  by_cases hτ : (5 + 2 * E.ζ) ∣ α ∧ (3 - 2 * E.ζ) ∣ α
  swap
  · right; right; right; right
    refine ⟨d13, ?_⟩
    rcases not_and_or.mp hτ with h | h
    · simpa [absNorm_tau E] using le_of_not_dvd hα ptau h
    · simpa [absNorm_tau' E] using le_of_not_dvd hα ptau' h
  exfalso
  refine tail E hℓ hα fun P hP hb hle => ?_
  rcases small_prime E hP hb hle with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [Ideal.mem_span_singleton]
  exacts [hπ, h2, hρ.1, hρ.2, hσ.1, hσ.2, hτ.1, hτ.2]

private theorem rho_dvd_seven {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (3 + E.ζ) ∣ ((7 : ℕ) : 𝓞 K) :=
  ⟨2 - E.ζ, by rw [rho_mul E]; norm_num⟩

private theorem rho'_dvd_seven {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (2 - E.ζ) ∣ ((7 : ℕ) : 𝓞 K) :=
  ⟨3 + E.ζ, by rw [mul_comm, rho_mul E]; norm_num⟩

private theorem sigma_dvd {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (4 + E.ζ) ∣ ((13 : ℕ) : 𝓞 K) :=
  ⟨3 - E.ζ, by rw [sigma_mul E]; norm_num⟩

private theorem sigma'_dvd {K : Type*} [Field K] [NumberField K] (E : EisModel K) :
    (3 - E.ζ) ∣ ((13 : ℕ) : 𝓞 K) :=
  ⟨4 + E.ζ, by rw [mul_comm, sigma_mul E]; norm_num⟩

/-- **Sufficient conditions for membership in `Q_ℓ`.** -/
private theorem master_bwd {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] {ℓ : ℕ} {α : 𝓞 K} (h1 : 1 < Ideal.absNorm (Ideal.span {α}))
    (h : Ideal.absNorm (Ideal.span {α}) ≤ 3 ^ (ℓ + 1) ∨
      ((E.ζ - 1) ∣ α ∧ Ideal.absNorm (Ideal.span {α}) ≤ 4 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ α ∧ Ideal.absNorm (Ideal.span {α}) ≤ 7 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) ∣ α ∧
        Ideal.absNorm (Ideal.span {α}) ≤ 13 ^ (ℓ + 1)) ∨
      ((E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) ∣ α ∧
        Ideal.absNorm (Ideal.span {α}) ≤ 19 ^ (ℓ + 1))) :
    α ∈ quadSchatunowskySet K ℓ := by
  refine mem_of_norm_le h1 fun P hP hb hαP => ?_
  obtain ⟨b3, b4, b7, b13, b19, -⟩ := norm_ge_of_not_mem E hP hb hαP
  have two : ((2 : ℕ) : 𝓞 K) = 2 := by norm_num
  rcases h with h | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
  · exact h.trans (Nat.pow_le_pow_left b3 _)
  · exact h.trans (Nat.pow_le_pow_left (b4 hd) _)
  · have hπ : (E.ζ - 1) ∣ α := (dvd_mul_right _ _).trans hd
    have h2 : (2 : 𝓞 K) ∣ α := two ▸ (dvd_mul_left _ _).trans hd
    exact h.trans (Nat.pow_le_pow_left (b7 hπ h2) _)
  · have hπ : (E.ζ - 1) ∣ α := ((dvd_mul_right _ _).mul_right _).trans hd
    have h2 : (2 : 𝓞 K) ∣ α := two ▸ ((dvd_mul_left _ _).mul_right _).trans hd
    have h7 : ((7 : ℕ) : 𝓞 K) ∣ α := (dvd_mul_left _ _).trans hd
    exact h.trans (Nat.pow_le_pow_left
      (b13 hπ h2 ((rho_dvd_seven E).trans h7) ((rho'_dvd_seven E).trans h7)) _)
  · have hπ : (E.ζ - 1) ∣ α := (((dvd_mul_right _ _).mul_right _).mul_right _).trans hd
    have h2 : (2 : 𝓞 K) ∣ α := two ▸ (((dvd_mul_left _ _).mul_right _).mul_right _).trans hd
    have h7 : ((7 : ℕ) : 𝓞 K) ∣ α := ((dvd_mul_left _ _).mul_right _).trans hd
    have h13 : ((13 : ℕ) : 𝓞 K) ∣ α := (dvd_mul_left _ _).trans hd
    exact h.trans (Nat.pow_le_pow_left
      (b19 hπ h2 ((rho_dvd_seven E).trans h7) ((rho'_dvd_seven E).trans h7)
        ((sigma_dvd E).trans h13) ((sigma'_dvd E).trans h13)) _)

/-- An element of norm `3` is divisible by `ζ - 1`. -/
private theorem pi_dvd_of_norm_three {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    {x : 𝓞 K} (h : Ideal.absNorm (Ideal.span {x}) = 3) : (E.ζ - 1) ∣ x := by
  obtain ⟨a, b, rfl⟩ := E.span x
  have hn := E.norm a b
  rw [h] at hn
  have key : ∀ u v : ZMod 3, u ^ 2 - u * v + v ^ 2 = 0 → u + v = 0 := by decide
  have h3 : ((a + b : ℤ) : ZMod 3) = 0 := by
    push_cast
    apply key
    have := congrArg (Int.cast : ℤ → ZMod 3) hn
    push_cast at this
    rw [← this]
    rfl
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3
  obtain ⟨w, hw⟩ := pi_dvd_three E
  refine ⟨w * k + b, ?_⟩
  have hk' : (a : 𝓞 K) + b = 3 * k := by exact_mod_cast hk
  linear_combination hk' + (k : 𝓞 K) * hw

/-- An element of norm `4` is divisible by `2`. -/
private theorem two_dvd_of_norm_four {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    {x : 𝓞 K} (h : Ideal.absNorm (Ideal.span {x}) = 4) : (2 : 𝓞 K) ∣ x := by
  obtain ⟨a, b, rfl⟩ := E.span x
  have hn := E.norm a b
  rw [h] at hn
  have key : ∀ u v : ZMod 2, u ^ 2 - u * v + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) hn
  push_cast at h2
  obtain ⟨ha, hb⟩ := key _ _ (by rw [← h2]; rfl)
  obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ha
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb
  refine ⟨a' + b' * E.ζ, ?_⟩
  rw [ha', hb']
  push_cast
  ring

private theorem assoc_of_dvd_of_norm_eq {K : Type*} [Field K] [NumberField K] {x γ : 𝓞 K}
    (h : x ∣ γ) (hn : Ideal.absNorm (Ideal.span {x}) = Ideal.absNorm (Ideal.span {γ}))
    (hγ : γ ≠ 0) : Associated x γ := by
  obtain ⟨δ, rfl⟩ := h
  have hpos := absNorm_pos_of_ne_zero hγ
  rw [absNorm_span_mul] at hn hpos
  have hx : 0 < Ideal.absNorm (Ideal.span {x}) := Nat.pos_of_mul_pos_right hpos
  have hδ : Ideal.absNorm (Ideal.span {δ}) = 1 := by
    have : Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm (Ideal.span {δ}) =
        Ideal.absNorm (Ideal.span {x}) * 1 := by rw [mul_one]; exact hn.symm
    exact Nat.eq_of_mul_eq_mul_left hx this
  exact associated_mul_unit_right x δ (isUnit_of_absNorm_eq_one hδ)

private theorem assoc_pi_of_norm_three {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    {x : 𝓞 K} (h : Ideal.absNorm (Ideal.span {x}) = 3) : Associated (E.ζ - 1) x :=
  assoc_of_dvd_of_norm_eq (pi_dvd_of_norm_three E h) (by rw [absNorm_pi E, h])
    (ne_zero_of_absNorm_pos (by omega))

private theorem norm_X1 {K : Type*} [Field K] [NumberField K] (E : EisModel K) (γ : 𝓞 K) :
    Ideal.absNorm (Ideal.span {(E.ζ - 1) * γ}) = 3 * Ideal.absNorm (Ideal.span {γ}) := by
  rw [absNorm_span_mul, absNorm_pi E]

private theorem norm_X2 {K : Type*} [Field K] [NumberField K] (E : EisModel K) (γ : 𝓞 K) :
    Ideal.absNorm (Ideal.span {(E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * γ}) =
      12 * Ideal.absNorm (Ideal.span {γ}) := by
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E]
  ring

private theorem norm_X3 {K : Type*} [Field K] [NumberField K] (E : EisModel K) (γ : 𝓞 K) :
    Ideal.absNorm (Ideal.span {(E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * γ}) =
      588 * Ideal.absNorm (Ideal.span {γ}) := by
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E]
  ring

private theorem norm_X4 {K : Type*} [Field K] [NumberField K] (E : EisModel K) (γ : 𝓞 K) :
    Ideal.absNorm (Ideal.span
      {(E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) * γ}) =
      99372 * Ideal.absNorm (Ideal.span {γ}) := by
  simp only [absNorm_span_mul, absNorm_pi E, absNorm_natCast E]
  ring

/-- The top layer of `Q_3`: elements divisible by `182 (ζ - 1)` of norm at most `19 ^ 4`. -/
private theorem top_layer {K : Type*} [Field K] [NumberField K] (E : EisModel K) {α : 𝓞 K}
    (hd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) ∣ α)
    (h : Ideal.absNorm (Ideal.span {α}) ≤ 19 ^ (3 + 1)) (hα0 : α ≠ 0) :
    Ideal.absNorm (Ideal.span {α}) = 99372 ∧ Associated α (182 * (E.ζ - 1)) := by
  obtain ⟨γ, rfl⟩ := hd
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul hα0
  have hγ1 := absNorm_pos_of_ne_zero hγ0
  rw [norm_X4 E] at h ⊢
  have hg : Ideal.absNorm (Ideal.span {γ}) = 1 := by
    norm_num only at h
    omega
  refine ⟨by rw [hg], ?_⟩
  have hu := isUnit_of_absNorm_eq_one hg
  have : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) * γ =
      182 * (E.ζ - 1) * γ := by
    push_cast
    ring
  rw [this]
  exact (associated_mul_unit_right _ γ hu).symm

private theorem Q1_eq {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    quadSchatunowskySet K 1 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 9) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 4 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 5 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 2 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 4 ∧ α = γ * (2 * π))} := by
  ext α
  constructor
  · intro hα
    change _ ∨ _ ∨ _
    have h1 := hα.1
    have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
    rcases master_fwd E (by norm_num) hα with h | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
    · exact Or.inl ⟨h1, by simpa using h⟩
    · obtain ⟨γ, rfl⟩ := hd
      rw [norm_X1 E] at h h1 ⊢
      norm_num only at h
      by_cases h9 : 3 * Ideal.absNorm (Ideal.span {γ}) ≤ 9
      · exact Or.inl ⟨h1, h9⟩
      · exact Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega, by ring⟩)
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X2 E] at h
      norm_num only at h
      by_cases hg1 : Ideal.absNorm (Ideal.span {γ}) = 1
      · have h2γ : Ideal.absNorm (Ideal.span {2 * γ}) = 4 := by
          rw [absNorm_span_mul, absNorm_two E, hg1]
        exact Or.inr (Or.inl ⟨2 * γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩)
      · exact Or.inr (Or.inr ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩)
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X3 E] at h
      norm_num only at h
      omega
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X4 E] at h
      norm_num only at h
      omega
  · intro hmem
    change _ ∨ _ ∨ _ at hmem
    rcases hmem with (⟨h1, h⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩)
    · exact master_bwd E h1 (Or.inl (h.trans (by norm_num)))
    · have hdvd : (E.ζ - 1) ∣ γ * π₀ := (assoc_pi_of_norm_three E hπ₀).dvd.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * π₀}) = Ideal.absNorm (Ideal.span {γ}) * 3 := by
        rw [absNorm_span_mul, hπ₀]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ γ * (2 * π₀) := by
        have h' := mul_dvd_mul_left (2 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) = 2 * (E.ζ - 1) := by push_cast; ring
        rw [e]
        exact h'.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * (2 * π₀)}) =
          Ideal.absNorm (Ideal.span {γ}) * (4 * 3) := by
        rw [absNorm_span_mul, absNorm_span_mul, hπ₀, absNorm_two E]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩)))

private theorem absNorm_lit {K : Type*} [Field K] [NumberField K] (E : EisModel K) (n : ℕ) :
    Ideal.absNorm (Ideal.span {((n : ℕ) : 𝓞 K)}) = n ^ 2 := absNorm_natCast E n

private theorem Q2_eq {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    quadSchatunowskySet K 2 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 27) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 10 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 21 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 6 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 28 ∧ α = γ * (2 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 1 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 3 ∧ α = γ * (14 * π))} := by
  ext α
  constructor
  · intro hα
    change _ ∨ _ ∨ _ ∨ _
    have h1 := hα.1
    have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
    rcases master_fwd E (by norm_num) hα with h | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
    · exact Or.inl ⟨h1, h.trans (by norm_num)⟩
    · obtain ⟨γ, rfl⟩ := hd
      rw [norm_X1 E] at h h1 ⊢
      norm_num only at h
      by_cases h27 : 3 * Ideal.absNorm (Ideal.span {γ}) ≤ 27
      · exact Or.inl ⟨h1, h27⟩
      · exact Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega, by ring⟩)
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X2 E] at h
      norm_num only at h
      by_cases hg2 : Ideal.absNorm (Ideal.span {γ}) ≤ 2
      · exact Or.inl ⟨h1, by rw [norm_X2 E]; omega⟩
      by_cases hg5 : Ideal.absNorm (Ideal.span {γ}) ≤ 5
      · have h2γ : Ideal.absNorm (Ideal.span {2 * γ}) = 4 * Ideal.absNorm (Ideal.span {γ}) := by
          rw [absNorm_span_mul, absNorm_two E]
        exact Or.inr (Or.inl ⟨2 * γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩))
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X3 E] at h
      norm_num only at h
      exact Or.inr (Or.inr (Or.inr ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
        by push_cast; ring⟩))
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X4 E] at h
      norm_num only at h
      omega
  · intro hmem
    change _ ∨ _ ∨ _ ∨ _ at hmem
    rcases hmem with ⟨h1, h⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ |
      ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩
    · exact master_bwd E h1 (Or.inl (h.trans (by norm_num)))
    · have hdvd : (E.ζ - 1) ∣ γ * π₀ :=
        (assoc_pi_of_norm_three E hπ₀).dvd.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * π₀}) = Ideal.absNorm (Ideal.span {γ}) * 3 := by
        rw [absNorm_span_mul, hπ₀]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ γ * (2 * π₀) := by
        have h' := mul_dvd_mul_left (2 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) = 2 * (E.ζ - 1) := by push_cast; ring
        rw [e]
        exact h'.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * (2 * π₀)}) =
          Ideal.absNorm (Ideal.span {γ}) * (4 * 3) := by
        rw [absNorm_span_mul, absNorm_span_mul, hπ₀, absNorm_two E]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩)))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) ∣ γ * (14 * π₀) := by
        have h' := mul_dvd_mul_left (14 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) = 14 * (E.ζ - 1) := by
          push_cast; ring
        rw [e]
        exact h'.trans (dvd_mul_left _ _)
      have h14 : Ideal.absNorm (Ideal.span {(14 : 𝓞 K)}) = 196 := by
        have := absNorm_lit E 14
        simp only [Nat.cast_ofNat] at this
        rw [this]
        norm_num
      have hN : Ideal.absNorm (Ideal.span {γ * (14 * π₀)}) =
          Ideal.absNorm (Ideal.span {γ}) * (196 * 3) := by
        rw [absNorm_span_mul, absNorm_span_mul, hπ₀, h14]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩))))

private theorem Q3_eq {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    quadSchatunowskySet K 3 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 81) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 28 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 85 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 22 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 200 ∧ α = γ * (2 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 5 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 48 ∧ α = γ * (14 * π)) ∨
          (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ Associated α (182 * π))} := by
  ext α
  constructor
  · intro hα
    change _ ∨ _ ∨ _ ∨ _ ∨ _
    have h1 := hα.1
    have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
    rcases master_fwd E (by norm_num) hα with h | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
    · exact Or.inl ⟨h1, h.trans (by norm_num)⟩
    · obtain ⟨γ, rfl⟩ := hd
      rw [norm_X1 E] at h h1 ⊢
      norm_num only at h
      by_cases h81 : 3 * Ideal.absNorm (Ideal.span {γ}) ≤ 81
      · exact Or.inl ⟨h1, h81⟩
      · exact Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega, by ring⟩)
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X2 E] at h
      norm_num only at h
      by_cases hg6 : Ideal.absNorm (Ideal.span {γ}) ≤ 6
      · exact Or.inl ⟨h1, by rw [norm_X2 E]; omega⟩
      by_cases hg21 : Ideal.absNorm (Ideal.span {γ}) ≤ 21
      · have h2γ : Ideal.absNorm (Ideal.span {2 * γ}) = 4 * Ideal.absNorm (Ideal.span {γ}) := by
          rw [absNorm_span_mul, absNorm_two E]
        exact Or.inr (Or.inl ⟨2 * γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩))
    · obtain ⟨γ, rfl⟩ := hd
      have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
      rw [norm_X3 E] at h
      norm_num only at h
      by_cases hg4 : Ideal.absNorm (Ideal.span {γ}) ≤ 4
      · have h7γ : Ideal.absNorm (Ideal.span {((7 : ℕ) : 𝓞 K) * γ}) =
            49 * Ideal.absNorm (Ideal.span {γ}) := by
          rw [absNorm_span_mul, absNorm_lit E]
          ring
        exact Or.inr (Or.inr (Or.inl ⟨((7 : ℕ) : 𝓞 K) * γ, E.ζ - 1, absNorm_pi E, by omega,
          by omega, by push_cast; ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, E.ζ - 1, absNorm_pi E, by omega, by omega,
          by push_cast; ring⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨E.ζ - 1, absNorm_pi E,
        (top_layer E hd h hα0).2⟩)))
  · intro hmem
    change _ ∨ _ ∨ _ ∨ _ ∨ _ at hmem
    rcases hmem with ⟨h1, h⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ | ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ |
      ⟨γ, π₀, hπ₀, hg1, hg2, rfl⟩ | ⟨π₀, hπ₀, hassoc⟩
    · exact master_bwd E h1 (Or.inl (h.trans (by norm_num)))
    · have hdvd : (E.ζ - 1) ∣ γ * π₀ :=
        (assoc_pi_of_norm_three E hπ₀).dvd.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * π₀}) = Ideal.absNorm (Ideal.span {γ}) * 3 := by
        rw [absNorm_span_mul, hπ₀]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) ∣ γ * (2 * π₀) := by
        have h' := mul_dvd_mul_left (2 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) = 2 * (E.ζ - 1) := by push_cast; ring
        rw [e]
        exact h'.trans (dvd_mul_left _ _)
      have hN : Ideal.absNorm (Ideal.span {γ * (2 * π₀)}) =
          Ideal.absNorm (Ideal.span {γ}) * (4 * 3) := by
        rw [absNorm_span_mul, absNorm_span_mul, hπ₀, absNorm_two E]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩)))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) ∣ γ * (14 * π₀) := by
        have h' := mul_dvd_mul_left (14 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) = 14 * (E.ζ - 1) := by
          push_cast; ring
        rw [e]
        exact h'.trans (dvd_mul_left _ _)
      have h14 : Ideal.absNorm (Ideal.span {(14 : 𝓞 K)}) = 196 := by
        have := absNorm_lit E 14
        simp only [Nat.cast_ofNat] at this
        rw [this]
        norm_num
      have hN : Ideal.absNorm (Ideal.span {γ * (14 * π₀)}) =
          Ideal.absNorm (Ideal.span {γ}) * (196 * 3) := by
        rw [absNorm_span_mul, absNorm_span_mul, hπ₀, h14]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdvd, by rw [hN]; norm_num only; omega⟩))))
    · have hdvd : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) ∣ α := by
        have h' := mul_dvd_mul_left (182 : 𝓞 K) (assoc_pi_of_norm_three E hπ₀).dvd
        have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((13 : ℕ) : 𝓞 K) =
            182 * (E.ζ - 1) := by
          push_cast; ring
        rw [e]
        exact h'.trans hassoc.symm.dvd
      have h182 : Ideal.absNorm (Ideal.span {(182 : 𝓞 K)}) = 33124 := by
        have := absNorm_lit E 182
        simp only [Nat.cast_ofNat] at this
        rw [this]
        norm_num
      have hN : Ideal.absNorm (Ideal.span {α}) = 33124 * 3 := by
        rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc, absNorm_span_mul, h182, hπ₀]
      exact master_bwd E (by rw [hN]; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdvd, by rw [hN]; norm_num only⟩))))

private theorem Q1_max {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ (4 * π) ∈ quadSchatunowskySet K 1 ∧
      ∀ α ∈ quadSchatunowskySet K 1,
        Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(4 * π)}) ∧
          (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(4 * π)}) →
            Associated α (4 * π)) := by
  have h4 : Ideal.absNorm (Ideal.span {(4 : 𝓞 K)}) = 16 := by
    have := absNorm_lit E 4
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num
  have hN : Ideal.absNorm (Ideal.span {4 * (E.ζ - 1)}) = 48 := by
    rw [absNorm_span_mul, h4, absNorm_pi E]
  refine ⟨E.ζ - 1, absNorm_pi E, ?_, fun α hα => ?_⟩
  · exact master_bwd E (by rw [hN]; norm_num)
      (Or.inr (Or.inr (Or.inl ⟨⟨2, by push_cast; ring⟩, by rw [hN]; norm_num⟩)))
  rw [hN]
  have h1 := hα.1
  have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
  rcases master_fwd E (by norm_num) hα with h | ⟨-, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨γ, rfl⟩ := hd
    rw [norm_X2 E] at h ⊢
    norm_num only at h
    refine ⟨by omega, fun heq => ?_⟩
    have hg4 : Ideal.absNorm (Ideal.span {γ}) = 4 := by omega
    obtain ⟨δ, rfl⟩ := two_dvd_of_norm_four E hg4
    have hδ : Ideal.absNorm (Ideal.span {δ}) = 1 := by
      rw [absNorm_span_mul, absNorm_two E] at hg4
      omega
    have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * (2 * δ) = 4 * (E.ζ - 1) * δ := by
      push_cast
      ring
    rw [e]
    exact (associated_mul_unit_right _ δ (isUnit_of_absNorm_eq_one hδ)).symm
  · obtain ⟨γ, rfl⟩ := hd
    have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
    rw [norm_X3 E] at h
    norm_num only at h
    omega
  · obtain ⟨γ, rfl⟩ := hd
    have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
    rw [norm_X4 E] at h
    norm_num only at h
    omega

private theorem Q2_max {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    (42 : 𝓞 K) ∈ quadSchatunowskySet K 2 ∧ ∀ α ∈ quadSchatunowskySet K 2,
      Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(42 : 𝓞 K)}) ∧
        (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(42 : 𝓞 K)}) →
          Associated α 42) := by
  have h42 : Ideal.absNorm (Ideal.span {(42 : 𝓞 K)}) = 1764 := by
    have := absNorm_lit E 42
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num
  refine ⟨?_, fun α hα => ?_⟩
  · obtain ⟨w, hw⟩ := pi_dvd_three E
    exact master_bwd E (by rw [h42]; norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨w, by push_cast; linear_combination 14 * hw⟩,
        by rw [h42]; norm_num⟩))))
  rw [h42]
  have h1 := hα.1
  have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
  rcases master_fwd E (by norm_num) hα with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hd, h⟩ | ⟨hd, h⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨γ, rfl⟩ := hd
    rw [norm_X3 E] at h ⊢
    norm_num only at h
    refine ⟨by omega, fun heq => ?_⟩
    have hg3 : Ideal.absNorm (Ideal.span {γ}) = 3 := by omega
    obtain ⟨u, hu⟩ := assoc_pi_of_norm_three E hg3
    rw [← hu]
    have e : (E.ζ - 1) * ((2 : ℕ) : 𝓞 K) * ((7 : ℕ) : 𝓞 K) * ((E.ζ - 1) * (u : 𝓞 K)) =
        42 * (-E.ζ * (u : 𝓞 K)) := by
      push_cast
      linear_combination 14 * (u : 𝓞 K) * pi_mul_pi E
    rw [e]
    exact (associated_mul_unit_right _ _ ((zeta_isUnit E).neg.mul u.isUnit)).symm
  · obtain ⟨γ, rfl⟩ := hd
    have hγ1 := absNorm_pos_of_ne_zero (right_ne_zero_of_mul hα0)
    rw [norm_X4 E] at h
    norm_num only at h
    omega

private theorem Q3_max {K : Type*} [Field K] [NumberField K] (E : EisModel K)
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ (182 * π) ∈ quadSchatunowskySet K 3 ∧
      ∀ α ∈ quadSchatunowskySet K 3,
        Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(182 * π)}) ∧
          (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(182 * π)}) →
            Associated α (182 * π)) := by
  have h182 : Ideal.absNorm (Ideal.span {(182 : 𝓞 K)}) = 33124 := by
    have := absNorm_lit E 182
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num
  have hN : Ideal.absNorm (Ideal.span {182 * (E.ζ - 1)}) = 99372 := by
    rw [absNorm_span_mul, h182, absNorm_pi E]
  refine ⟨E.ζ - 1, absNorm_pi E, ?_, fun α hα => ?_⟩
  · exact master_bwd E (by rw [hN]; norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨1, by push_cast; ring⟩, by rw [hN]; norm_num⟩))))
  rw [hN]
  have h1 := hα.1
  have hα0 : α ≠ 0 := ne_zero_of_absNorm_pos (by omega)
  rcases master_fwd E (by norm_num) hα with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hd, h⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · norm_num only at h
    exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨hn, has⟩ := top_layer E hd h hα0
    exact ⟨hn.le, fun _ => has⟩

end Helpers

/-- **The first three Schatunowsky sets of the Eisenstein integers.** Let $K$ be a number
field of discriminant $-3$ (so $K \cong \mathbb{Q}(\sqrt{-3})$). For $\alpha \in \mathcal{O}_K$ let
$N(\alpha)$ be the absolute norm of the ideal $(\alpha)$, and let $Q_\ell$ be the set of
$\alpha \in \mathcal{O}_K$ with $N(\alpha) > 1$ such that every $\beta \in \mathcal{O}_K$ coprime
to $\alpha$ with $1 < N(\beta) < N(\alpha)$ has at most $\ell$ prime ideal factors, counted with
multiplicity. Below, $\gamma$ ranges over $\mathcal{O}_K$ and $\pi$ over the elements of norm $3$.
Then $Q_1$ consists of the $\alpha$ with $1 < N(\alpha) \le 9$, the products $\gamma\pi$ with
$4 \le N(\gamma) \le 5$, and the products $2\gamma\pi$ with $2 \le N(\gamma) \le 4$. The set
$Q_2$ consists of the $\alpha$ with $1 < N(\alpha) \le 27$, the $\gamma\pi$ with
$10 \le N(\gamma) \le 21$, the $2\gamma\pi$ with $6 \le N(\gamma) \le 28$, and the $14\gamma\pi$
with $1 \le N(\gamma) \le 3$. The set $Q_3$ consists of the $\alpha$ with
$1 < N(\alpha) \le 81$, the $\gamma\pi$ with $28 \le N(\gamma) \le 85$, the $2\gamma\pi$ with
$22 \le N(\gamma) \le 200$, the $14\gamma\pi$ with $5 \le N(\gamma) \le 48$, and the associates
of $182\pi$. Moreover, the elements of largest norm are unique up to units: there is a $\pi$ of
norm $3$ with $4\pi \in Q_1$ such that every $\alpha \in Q_1$ has $N(\alpha) \le N(4\pi)$, with
$\alpha$ an associate of $4\pi$ in case of equality; $42 \in Q_2$, and every $\alpha \in Q_2$ has
$N(\alpha) \le N(42)$, with $\alpha$ an associate of $42$ in case of equality; and there is a
$\pi$ of norm $3$ with $182\pi \in Q_3$ such that every $\alpha \in Q_3$ has
$N(\alpha) \le N(182\pi)$, with $\alpha$ an associate of $182\pi$ in case of equality.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Corollary 2
(`integers-2026-A110-cor-2`). -/
public theorem eisenstein_quadSchatunowskySet_eq {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -3) :
    quadSchatunowskySet K 1 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 9) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 4 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 5 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 2 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 4 ∧ α = γ * (2 * π))} ∧
      quadSchatunowskySet K 2 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 27) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 10 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 21 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 6 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 28 ∧ α = γ * (2 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 1 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 3 ∧ α = γ * (14 * π))} ∧
      quadSchatunowskySet K 3 =
        {α | (1 < Ideal.absNorm (Ideal.span {α}) ∧ Ideal.absNorm (Ideal.span {α}) ≤ 81) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 28 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 85 ∧ α = γ * π) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 22 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 200 ∧ α = γ * (2 * π)) ∨
          (∃ γ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ 5 ≤ Ideal.absNorm (Ideal.span {γ}) ∧
              Ideal.absNorm (Ideal.span {γ}) ≤ 48 ∧ α = γ * (14 * π)) ∨
          (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ Associated α (182 * π))} ∧
      (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ (4 * π) ∈ quadSchatunowskySet K 1 ∧
          ∀ α ∈ quadSchatunowskySet K 1,
              Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(4 * π)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(4 * π)}) →
                Associated α (4 * π))) ∧
      ((42 : 𝓞 K) ∈ quadSchatunowskySet K 2 ∧ ∀ α ∈ quadSchatunowskySet K 2,
          Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(42 : 𝓞 K)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(42 : 𝓞 K)}) →
                Associated α 42)) ∧
      (∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 3 ∧ (182 * π) ∈ quadSchatunowskySet K 3 ∧
          ∀ α ∈ quadSchatunowskySet K 3,
              Ideal.absNorm (Ideal.span {α}) ≤ Ideal.absNorm (Ideal.span {(182 * π)}) ∧
            (Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(182 * π)}) →
                Associated α (182 * π)))
    := by
  obtain ⟨E⟩ := exists_model hK
  have := isPID_of_discr hK
  exact ⟨Q1_eq E, Q2_eq E, Q3_eq E, Q1_max E, Q2_max E, Q3_max E⟩

end

end MetaMathlibExt
