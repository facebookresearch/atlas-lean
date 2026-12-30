/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Logic.Diophantine

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Additive polynomials form a Diophantine set in `𝔽_p[X]`

For each prime `p`, `additivePolynomialsDiophantine_holds` gives polynomial equations whose
projection consists of the polynomials supported on powers of `p`. Norm-one equations supply
monomials for shifting the exponents, and Artin–Schreier equations compare the shifted supports.

Dataset attribution: `ulamai/UnsolvedMath` v1.8.0,
record `UM-20002342` (`AIM-LOGIC-0118`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118Wanted

open Polynomial MetaMathlibExt

/-- The additive polynomials of `𝔽_p[Z]`: `α₀Z + α₁Z^p + ⋯ + αₙZ^{pⁿ}` with `αᵢ ∈ 𝔽_p`, i.e. the
polynomials whose monomials all have exponents that are powers of `p` (the zero polynomial
included). -/
def additivePolynomials (p : ℕ) : Set (ZMod p)[X] :=
  {F | ∀ k ∈ F.support, ∃ i : ℕ, k = p ^ i}

/-- AIM Extensions of Hilbert's tenth problem, Question 5 (Pheidas), positive answer: for every
prime `p` the additive polynomials are Diophantine over `𝔽_p[Z]` (existentially definable by
polynomial equations with coefficients in `𝔽_p[Z]`, so with the constant `Z`). -/
def additivePolynomialsDiophantine : Prop :=
  ∀ p : ℕ, p.Prime → IsDiophantineSet (RingHom.id (ZMod p)[X]) (additivePolynomials p)

private abbrev P (p : ℕ) := (ZMod p)[X]

-- Reindexing adds the coefficients of terms that acquire the same exponent.
private noncomputable def reindex {p : ℕ} (f : ℕ → ℕ) : P p →+ (ℕ →₀ ZMod p) where
  toFun F := (AddMonoidAlgebra.coeff F).mapDomain f
  map_zero' := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero]
  map_add' _ _ := by rw [AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add]

private theorem reindex_monomial {p : ℕ} (f : ℕ → ℕ) (k : ℕ) (c : ZMod p) :
    reindex f (monomial k c) = Finsupp.single (f k) c := by
  change (AddMonoidAlgebra.coeff (monomial k c)).mapDomain f = _
  rw [← single_eq_monomial, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single]

private noncomputable abbrev reduceExponents (p : ℕ) : P p →+ (ℕ →₀ ZMod p) :=
  reindex (fun k => ordCompl[p] k)

section
variable {p : ℕ} [Fact p.Prime]

private theorem monomial_frobenius (k : ℕ) (c : ZMod p) :
    (monomial k c : P p) ^ p = monomial (p * k) c := by
  rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul, mul_comm k,
    C_mul_X_pow_eq_monomial]

private theorem reindex_shift_pow (f : ℕ → ℕ) (a n : ℕ) (F : P p) :
    reindex f (X ^ a * F ^ p ^ n) =
      reindex (fun k => f (a + p ^ n * k)) F := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    rw [← iterateFrobenius_def, map_add, iterateFrobenius_def, iterateFrobenius_def, mul_add,
      map_add, map_add, hF, hG]
  | monomial k c =>
    have h : ∀ j : ℕ, (monomial k c : P p) ^ p ^ j = monomial (p ^ j * k) c := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ p, pow_mul, ih, monomial_frobenius, mul_comm (p ^ j) p,
          Nat.mul_assoc]
    rw [h, X_pow_eq_monomial, monomial_mul_monomial, one_mul, reindex_monomial,
      reindex_monomial]

private theorem reduce_pow (F : P p) : reduceExponents p (F ^ p) = reduceExponents p F := by
  have h := reindex_shift_pow (p := p) (fun k => ordCompl[p] k) 0 1 F
  simp only [pow_one, pow_zero, one_mul, zero_add] at h
  rw [h]
  congr 1
  apply congrArg reindex
  funext k
  simpa only [pow_one] using Nat.ordCompl_self_pow_mul k 1 (Fact.out : p.Prime)

private noncomputable def artinSchreier : P p →+ P p :=
  (frobenius (P p) p).toAddMonoidHom - AddMonoidHom.id _

private theorem artinSchreier_apply (F : P p) : artinSchreier F = F ^ p - F := rfl

private theorem pow_iter_sub (R : Type*) [CommRing R] [CharP R p] (x : R) (n : ℕ) :
    ∃ y : R, x ^ p ^ n - x = y ^ p - y := by
  induction n with
  | zero => exact ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨x ^ p ^ n + y, ?_⟩
    rw [add_pow_char, pow_succ p, pow_mul]
    linear_combination hy

private theorem sub_mem_artinSchreier (F G : P p) :
    (∃ H, F - G = H ^ p - H) ↔ reduceExponents p F = reduceExponents p G := by
  constructor
  · rintro ⟨H, hH⟩
    have h := congrArg (reduceExponents p) hH
    simpa only [map_sub, reduce_pow, sub_self, sub_eq_zero] using h
  · intro hFG
    let lift : (ℕ →₀ ZMod p) →+ P p :=
      Finsupp.liftAddHom (fun k => (monomial k : ZMod p →ₗ[ZMod p] P p).toAddMonoidHom)
    have h (A : P p) : A - lift (reduceExponents p A) ∈ (artinSchreier (p := p)).range := by
      induction A using Polynomial.induction_on' with
      | add A B hA hB =>
        rw [map_add, map_add, add_sub_add_comm]
        exact AddSubmonoid.add_mem _ hA hB
      | monomial k c =>
        rw [reindex_monomial, Finsupp.liftAddHom_apply_single]
        by_cases hk : k = 0
        · subst k
          simp
        · let r := ordCompl[p] k
          let i := k.factorization p
          have hk' : p ^ i * r = k := Nat.ordProj_mul_ordCompl_eq_self k p
          obtain ⟨y, hy⟩ := pow_iter_sub (p := p) (P p) (X ^ r) i
          refine ⟨C c * y, ?_⟩
          rw [artinSchreier_apply, mul_pow, ← C_pow, ZMod.pow_card, ← mul_sub, ← hy,
            ← pow_mul, mul_comm r, hk', mul_sub, C_mul_X_pow_eq_monomial,
            C_mul_X_pow_eq_monomial]
          rfl
    have hmem := AddSubgroup.sub_mem (artinSchreier (p := p)).range (h F) (h G)
    rw [hFG, sub_sub_sub_cancel_right] at hmem
    obtain ⟨H, hH⟩ := hmem
    exact ⟨H, hH.symm⟩

-- Substituting T + T⁻¹ turns the quadratic norm equation into a product of conjugates.
open LaurentPolynomial in
private noncomputable def laurentEval : P p →ₐ[ZMod p] (ZMod p)[T;T⁻¹] :=
  Polynomial.aeval (T 1 + T (-1))

open LaurentPolynomial in
private theorem laurentEval_X : laurentEval (X : P p) = T 1 + T (-1) :=
  Polynomial.aeval_X _

open LaurentPolynomial in
private theorem coeff_laurent_term_mul (c : ZMod p) (n k : ℤ) (F : (ZMod p)[T;T⁻¹]) :
    ((LaurentPolynomial.C c * T n) * F).coeff k = c * F.coeff (k - n) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - n)]
  intro a _
  omega

open LaurentPolynomial in
private theorem coeff_laurent_pow (n : ℕ) (k : ℤ) (hk : (n : ℤ) ≤ k) :
    ((T 1 + T (-1) : (ZMod p)[T;T⁻¹]) ^ n).coeff k = if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, ← T_zero]
    simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Nat.cast_zero]
    by_cases hz : k = 0 <;> simp [hz, Ne.symm]
  | succ n ih =>
    have ht (j : ℤ) (F : (ZMod p)[T;T⁻¹]) : (T j * F).coeff k = F.coeff (k - j) := by
      simpa only [map_one, one_mul] using coeff_laurent_term_mul 1 j k F
    rw [pow_succ', add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ht, ht,
      ih _ (by omega), ih _ (by omega)]
    have hneg : k - (-1) ≠ (n : ℤ) := by omega
    simp only [hneg, ite_false, add_zero]
    have he : k - 1 = (n : ℤ) ↔ k = (n + 1 : ℕ) := by omega
    simp only [he]

open LaurentPolynomial in
private theorem laurentEval_injective : Function.Injective (laurentEval (p := p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F hF
  by_contra hne
  have h := congrArg (fun L : (ZMod p)[T;T⁻¹] => L.coeff (F.natDegree : ℤ)) hF
  have hsum : laurentEval F =
      ∑ k ∈ F.support, laurentEval (monomial k (F.coeff k)) := by
    conv_lhs => rw [← F.sum_monomial_eq]
    rw [Polynomial.sum, map_sum]
  have hterm (k : ℕ) (hk : k ≤ F.natDegree) :
      (laurentEval (monomial k (F.coeff k))).coeff (F.natDegree : ℤ) =
        F.coeff k * (if (F.natDegree : ℤ) = k then 1 else 0) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, laurentEval_X]
    have hC : laurentEval (Polynomial.C (F.coeff k)) = LaurentPolynomial.C (F.coeff k) := by
      rw [laurentEval, Polynomial.aeval_C]
      rfl
    rw [hC]
    rw [← mul_one (LaurentPolynomial.C (F.coeff k)), ← T_zero,
      coeff_laurent_term_mul, sub_zero, coeff_laurent_pow _ _ (by exact_mod_cast hk)]
  change (laurentEval F).coeff (F.natDegree : ℤ) = (0 : (ZMod p)[T;T⁻¹]).coeff _ at h
  rw [hsum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single F.natDegree] at h
  · rw [hterm _ le_rfl] at h
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ↓reduceIte, mul_one] at h
    exact (leadingCoeff_ne_zero.mpr hne) h
  · intro k hk hkn
    rw [hterm k (le_natDegree_of_mem_supp k hk)]
    have hne' : (F.natDegree : ℤ) ≠ (k : ℤ) := by exact_mod_cast hkn.symm
    simp only [hne', ite_false, mul_zero]
  · exact fun hk => False.elim (hk (natDegree_mem_support_of_ne_zero hne))

open LaurentPolynomial in
private theorem invert_laurentEval (F : P p) :
    invert (laurentEval F) = laurentEval F := by
  change (invert.toAlgHom.comp laurentEval) F = laurentEval F
  congr 1
  apply Polynomial.algHom_ext
  simp [laurentEval_X, add_comm]

open LaurentPolynomial in
private theorem laurent_unit_monomial {u v : (ZMod p)[T;T⁻¹]} (h : u * v = 1) :
    ∃ (n : ℤ) (c : ZMod p), u = LaurentPolynomial.C c * T n := by
  obtain ⟨i, F, hF⟩ := exists_T_pow u
  obtain ⟨j, G, hG⟩ := exists_T_pow v
  have hFG : F * G = X ^ (i + j) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hF, hG, mul_mul_mul_comm, h, one_mul, ← T_add, map_pow, toLaurent_X, T_pow]
    simp
  obtain ⟨k, -, w, hw⟩ :=
    (dvd_prime_pow (prime_X (R := ZMod p)) (i + j)).mp ⟨G, hFG.symm⟩
  have he : F = Polynomial.C ((↑w⁻¹ : P p).coeff 0) * X ^ k := by
    let c' := (↑w⁻¹ : P p).coeff 0
    have hw' : Polynomial.C c' = (↑w⁻¹ : P p) := by
      obtain ⟨d, -, hd⟩ := Polynomial.isUnit_iff.mp w⁻¹.isUnit
      simp [c', ← hd]
    rw [hw', ← hw, mul_comm (↑w⁻¹ : P p), mul_assoc, Units.mul_inv, mul_one]
  refine ⟨(k : ℤ) - i, (↑w⁻¹ : P p).coeff 0, ?_⟩
  have h' := congrArg (fun L : (ZMod p)[T;T⁻¹] => L * T (-(i : ℤ))) hF
  rw [he, map_mul, map_pow, toLaurent_C, toLaurent_X, T_pow, mul_assoc, ← T_add,
    mul_assoc, ← T_add] at h'
  simpa [sub_eq_add_neg] using h'.symm

open LaurentPolynomial in
private noncomputable def reduceLaurent (p : ℕ) : (ZMod p)[T;T⁻¹] →+ (ℕ →₀ ZMod p) :=
  (reduceExponents p).comp trunc

open LaurentPolynomial in
private theorem reduceLaurent_term (n : ℤ) (c : ZMod p) :
    reduceLaurent p (LaurentPolynomial.C c * T n) =
      if 0 ≤ n then Finsupp.single (ordCompl[p] n.toNat) c else 0 := by
  by_cases hn : 0 ≤ n <;> simp [reduceLaurent, hn, reindex_monomial]

open LaurentPolynomial in
private instance instCharP : CharP (ZMod p)[T;T⁻¹] p :=
  (Algebra.charP_iff (ZMod p) (ZMod p)[T;T⁻¹] p).mp inferInstance

open LaurentPolynomial in
private theorem reduceLaurent_pow (F : (ZMod p)[T;T⁻¹]) :
    reduceLaurent p (F ^ p) = reduceLaurent p F := by
  induction F using LaurentPolynomial.induction_on' with
  | add F G hF hG => simp only [add_pow_char, map_add, hF, hG]
  | C_mul_T n c =>
    rw [mul_pow, ← map_pow, ZMod.pow_card, T_pow, reduceLaurent_term, reduceLaurent_term]
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      simp only [← Int.natCast_mul, Int.toNat_natCast, Int.natCast_nonneg, ite_true]
      simpa only [pow_one] using congrArg (fun k => Finsupp.single k c)
        (Nat.ordCompl_self_pow_mul n 1 (Fact.out : p.Prime))
    · simp only [mul_nonneg_iff_of_pos_left hp, hn, ite_false]

open LaurentPolynomial in
private theorem reduceLaurent_trace (n : ℤ) (c : ZMod p) :
    (reduceLaurent p (LaurentPolynomial.C c * T n + LaurentPolynomial.C c * T (-n))) 1 =
      if ordCompl[p] n.natAbs = 1 then c else 0 := by
  have hpos (m : ℕ) (hm : m ≠ 0) :
      (reduceLaurent p
        (LaurentPolynomial.C c * T (m : ℤ) + LaurentPolynomial.C c * T (-(m : ℤ)))) 1 =
        if ordCompl[p] m = 1 then c else 0 := by
    have hm' : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
    simp [reduceLaurent_term, hm, Finsupp.single_apply]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [map_add, Int.natCast_zero, neg_zero, reduceLaurent_term, le_refl, ite_true,
        Int.toNat_zero, Int.natAbs_zero, Nat.zero_div, Finsupp.add_apply, Finsupp.single_apply,
        Nat.zero_ne_one, ite_false, add_zero]
    · simpa only [Int.natAbs_natCast] using hpos m hm
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [map_add, Int.natCast_zero, neg_zero, reduceLaurent_term, le_refl, ite_true,
        Int.toNat_zero, Int.natAbs_zero, Nat.zero_div, Finsupp.add_apply, Finsupp.single_apply,
        Nat.zero_ne_one, ite_false, add_zero]
    · simpa only [neg_neg, Int.natAbs_neg, Int.natAbs_natCast, add_comm] using hpos m hm

private def PowerWitness {p : ℕ} (A : P p) : Prop :=
  ∃ a b h : P p, a ^ 2 + X * a * b + b ^ 2 = 1 ∧
    A = 2 * a + X * b ∧ A - X = h ^ p - h

open LaurentPolynomial in
private theorem norm_image (a b : P p) :
    laurentEval (a ^ 2 + X * a * b + b ^ 2) =
      (laurentEval a + laurentEval b * T 1) * (laurentEval a + laurentEval b * T (-1)) := by
  have ht : (T 1 : (ZMod p)[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  simp only [map_add, map_pow, map_mul, laurentEval_X]
  linear_combination (- (laurentEval b) ^ 2) * ht

open LaurentPolynomial in
private theorem trace_image (a b : P p) :
    laurentEval (2 * a + X * b) =
      (laurentEval a + laurentEval b * T 1) + (laurentEval a + laurentEval b * T (-1)) := by
  simp only [map_add, map_mul, map_ofNat, laurentEval_X]
  ring

open LaurentPolynomial in
private theorem powerWitness_iff (A : P p) :
    PowerWitness A ↔ ∃ i : ℕ, A = X ^ p ^ i := by
  have hp := (Fact.out : p.Prime)
  have hT (i : ℕ) :
      laurentEval (X ^ p ^ i : P p) = T (↑(p ^ i) : ℤ) + T (-(↑(p ^ i) : ℤ)) := by
    rw [map_pow, laurentEval_X, add_pow_char_pow, T_pow, T_pow]
    simp
  have hbase : (reduceLaurent p (laurentEval X)) 1 = 1 := by
    rw [laurentEval_X]
    simpa [hp.not_dvd_one] using reduceLaurent_trace (p := p) 1 1
  constructor
  · rintro ⟨a, b, h, hnorm, htrace, hAS⟩
    have hnorm' := congrArg (laurentEval (p := p)) hnorm
    rw [norm_image, map_one] at hnorm'
    obtain ⟨n, c, hn⟩ := laurent_unit_monomial hnorm'
    have hn' : laurentEval a + laurentEval b * T (-1) = LaurentPolynomial.C c * T (-n) := by
      simpa [invert_laurentEval] using congrArg (invert (R := ZMod p)) hn
    have hred := congrArg (fun F : P p => (reduceLaurent p (laurentEval F)) 1) hAS
    simp only [map_sub, map_pow, reduceLaurent_pow, sub_self, Finsupp.zero_apply, Finsupp.sub_apply,
      hbase, sub_eq_zero, htrace, trace_image, hn, hn', reduceLaurent_trace] at hred
    split_ifs at hred with hc
    · subst c
      refine ⟨n.natAbs.factorization p, laurentEval_injective ?_⟩
      have he : p ^ n.natAbs.factorization p = n.natAbs := by
        simpa only [hc, mul_one] using Nat.ordProj_mul_ordCompl_eq_self n.natAbs p
      rw [hT, he, htrace, trace_image, hn, hn', map_one, one_mul, one_mul]
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩ <;> simp [add_comm]
    · exact (zero_ne_one hred).elim
  · rintro ⟨i, rfl⟩
    have hpair (m : ℕ) : ∃ a b : P p, laurentEval a + laurentEval b * T 1 = T (m : ℤ) := by
      induction m with
      | zero => exact ⟨1, 0, by simp⟩
      | succ m ih =>
        obtain ⟨a, b, hab⟩ := ih
        have ht : (T 1 : (ZMod p)[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
        refine ⟨-b, a + X * b, ?_⟩
        rw [Int.natCast_succ, T_add, ← hab]
        simp only [map_neg, map_add, map_mul, laurentEval_X]
        linear_combination (laurentEval b) * ht
    obtain ⟨a, b, hab⟩ := hpair (p ^ i)
    have hab' : laurentEval a + laurentEval b * T (-1) = T (-(↑(p ^ i) : ℤ)) := by
      simpa [invert_laurentEval] using congrArg (invert (R := ZMod p)) hab
    obtain ⟨h, hh⟩ := pow_iter_sub (p := p) (P p) X i
    refine ⟨a, b, h, laurentEval_injective ?_, laurentEval_injective ?_, hh⟩
    · rw [norm_image, hab, hab', ← T_add, add_neg_cancel, T_zero, map_one]
    · rw [hT, trace_image, hab, hab']

private theorem reduced_shift (m : ℕ) (F : P p) :
    reduceExponents p (X ^ m * F) = reindex (fun k => ordCompl[p] (m + k)) F := by
  simpa only [pow_zero, pow_one, one_mul] using
    reindex_shift_pow (fun k => ordCompl[p] k) m 0 F

private theorem reindex_X_pow (f : ℕ → ℕ) (j : ℕ) (G : P p) :
    reindex f (X * G ^ p ^ j) = reindex (fun k => f (1 + p ^ j * k)) G := by
  simpa only [pow_one (X : P p)] using reindex_shift_pow f 1 j G

private theorem reduced_X_pow (j : ℕ) (hj : 0 < j) (G : P p) :
    reduceExponents p (X * G ^ p ^ j) = reindex (fun k => 1 + p ^ j * k) G := by
  rw [reindex_X_pow]
  congr 1
  apply congrArg reindex
  funext k
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ (Fact.out : p.Prime)).2
  right
  intro h
  have hm : p ∣ p ^ j * k := dvd_mul_of_dvd_left (dvd_pow_self p hj.ne') _
  exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_iff_left hm).mpr h)

private theorem strip_shift {i r j : ℕ} (hij : i < j) (hr : ¬ p ∣ r) :
    ordCompl[p] (p ^ j + p ^ i * r) = p ^ (j - i) + r := by
  have hdiv : p ∣ p ^ (j - i) := dvd_pow_self p (by omega)
  have hnd : ¬ p ∣ p ^ (j - i) + r := fun h => hr ((Nat.dvd_add_iff_right hdiv).mpr h)
  have hpow : p ^ i * p ^ (j - i) = p ^ j := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [← hpow, ← mul_add]
  exact Nat.ordCompl_pow_mul_of_not_dvd _ Fact.out hnd

private theorem exponent_band {p a r : ℕ} (hp : 1 < p) (hr : r ≤ p ^ (a + 1)) :
    p ^ (a + 3) + r < p ^ (a + 4) := by
  have hlt : p ^ (a + 1) < p ^ (a + 3) :=
    (Nat.pow_lt_pow_right hp) (by omega)
  have hmul : 2 * p ^ (a + 3) ≤ p * p ^ (a + 3) :=
    Nat.mul_le_mul_right _ hp
  rw [show a + 4 = a + 3 + 1 by omega, pow_succ' p (a + 3)]
  omega

private theorem same_exponent_band {a b r s : ℕ}
    (hr : r ≤ p ^ (a + 1)) (hs : s ≤ p ^ (b + 1))
    (he : p ^ (a + 3) + r = p ^ (b + 3) + s) : a = b := by
  have hp := (Fact.out : p.Prime).one_lt
  rcases lt_trichotomy a b with h | h | h
  · have hle : p ^ (a + 4) ≤ p ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have := (exponent_band hp hr).trans_le hle
    omega
  · exact h
  · have hle : p ^ (b + 4) ≤ p ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have := (exponent_band hp hs).trans_le hle
    omega

private theorem factor_exponent {n k : ℕ} (hk : 0 < k) (hd : k ≤ p ^ n) :
    ∃ i r : ℕ, i ≤ n ∧ 0 < r ∧ r ≤ p ^ (n - i) ∧ ¬ p ∣ r ∧ k = p ^ i * r := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨i, r, hnd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hpos : 0 < r := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
  have hi : i ≤ n := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).1
    calc
      p ^ i ≤ p ^ i * r := Nat.le_mul_of_pos_right _ hpos
      _ = k := he.symm
      _ ≤ p ^ n := hd
  refine ⟨i, r, hi, hpos, ?_, hnd, he⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos i)
  rw [← he, ← pow_add, Nat.add_sub_of_le hi]
  exact hd

private theorem shifted_comparison {F : P p} {n : ℕ} (hD : F.natDegree ≤ p ^ n)
    (hzero : ∀ k ∈ F.support, 0 < k) :
    F ∈ additivePolynomials p ↔
      ∃ G H J : P p,
        X ^ (p ^ (n + 2)) * F - X * G ^ p = H ^ p - H ∧
        X ^ (p ^ (n + 3)) * F - X * G ^ (p ^ 2) = J ^ p - J := by
  have hp := (Fact.out : p.Prime)
  -- An exponent p^i * r shifts into a range determined by i, with r as the offset.
  let s (j k : ℕ) := ordCompl[p] (p ^ (n + j) + k)
  have h2 (i r : ℕ) (hi : i ≤ n) (hr : ¬ p ∣ r) :
      s 2 (p ^ i * r) = p ^ (n - i + 2) + r := by
    simpa [s, show n + 2 - i = n - i + 2 by omega] using
      (strip_shift (p := p) (j := n + 2) (i := i) (by omega) hr)
  have h3 (i r : ℕ) (hi : i ≤ n) (hr : ¬ p ∣ r) :
      s 3 (p ^ i * r) = p ^ (n - i + 3) + r := by
    simpa [s, show n + 3 - i = n - i + 3 by omega] using
      (strip_shift (p := p) (j := n + 3) (i := i) (by omega) hr)
  have hfac (k : ℕ) (hk : k ∈ F.support) :=
    factor_exponent (p := p) (hzero k hk) ((le_natDegree_of_mem_supp k hk).trans hD)
  have hsize {a r : ℕ} (hr : r ≤ p ^ a) : r ≤ p ^ (a + 1) :=
    hr.trans (Nat.pow_le_pow_right hp.pos (by omega))
  let L (k : ℕ) := 1 + p * (k - 1)
  have hL (i r : ℕ) (hi : i ≤ n) (hr : 0 < r) (hnd : ¬ p ∣ r) :
      L (s 2 (p ^ i * r)) = p ^ (n - i + 3) + (1 + p * (r - 1)) := by
    dsimp only [L]
    rw [h2 i r hi hnd, show p ^ (n - i + 2) + r - 1 =
      p ^ (n - i + 2) + (r - 1) by omega, mul_add, ← pow_succ']
    change 1 + (p ^ (n - i + 3) + p * (r - 1)) = _
    ac_rfl
  constructor
  · intro hF
    let g (k : ℕ) := p ^ (n - k.factorization p + 1)
    let G : P p := AddMonoidAlgebra.coeffAddEquiv.symm (reindex g F)
    have hG : (AddMonoidAlgebra.coeff G) = reindex g F :=
      AddMonoidAlgebra.coeffAddEquiv.apply_symm_apply _
    have hs (j : ℕ) (hj : j = 1 ∨ j = 2) :
        reindex (s (j + 1)) F = reindex (fun k => 1 + p ^ j * k) G := by
      change ((AddMonoidAlgebra.coeff F).mapDomain (s (j + 1))) =
        (AddMonoidAlgebra.coeff G).mapDomain (fun k => 1 + p ^ j * k)
      rw [hG]
      change _ = Finsupp.mapDomain _ (Finsupp.mapDomain g (AddMonoidAlgebra.coeff F))
      rw [← Finsupp.mapDomain_comp]
      apply Finsupp.mapDomain_congr
      intro k hk
      obtain ⟨i, rfl⟩ := hF k hk
      have hi : i ≤ n := by
        apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
        exact (le_natDegree_of_mem_supp _ hk).trans hD
      simp only [Function.comp_apply, g, hp.factorization_pow, Finsupp.single_eq_same, ← pow_add]
      rw [← mul_one (p ^ i)] at ⊢
      rcases hj with rfl | rfl
      · rw [h2 _ _ hi hp.not_dvd_one]
        rw [Nat.add_comm _ 1, show 1 + (n - i + 1) = n - i + 2 by omega]
      · rw [h3 _ _ hi hp.not_dvd_one]
        rw [Nat.add_comm _ 1, show 2 + (n - i + 1) = n - i + 3 by omega]
    have he₁ : reduceExponents p (X ^ (p ^ (n + 2)) * F) =
        reduceExponents p (X * G ^ p) := by
      have h := reduced_X_pow (p := p) 1 (by decide) G
      simp only [pow_one] at h
      rw [reduced_shift, h]
      simpa only [pow_one] using hs 1 (Or.inl rfl)
    have he₂ : reduceExponents p (X ^ (p ^ (n + 3)) * F) =
        reduceExponents p (X * G ^ (p ^ 2)) := by
      rw [reduced_shift, reduced_X_pow 2 (by decide)]
      exact hs 2 (Or.inr rfl)
    obtain ⟨H, hH⟩ := (sub_mem_artinSchreier ..).2 he₁
    obtain ⟨J, hJ⟩ := (sub_mem_artinSchreier ..).2 he₂
    exact ⟨G, H, J, hH, hJ⟩
  · rintro ⟨G, H, J, hH, hJ⟩
    have e1 := (sub_mem_artinSchreier ..).1 ⟨H, hH⟩
    have e2 := (sub_mem_artinSchreier ..).1 ⟨J, hJ⟩
    have hG1 := reduced_X_pow (p := p) 1 (by decide) G
    simp only [pow_one] at hG1
    rw [reduced_shift, hG1] at e1
    rw [reduced_shift, reduced_X_pow 2 (by decide)] at e2
    have he : (AddMonoidAlgebra.coeff F).mapDomain (s 3) =
        (AddMonoidAlgebra.coeff F).mapDomain (L ∘ s 2) := by
      change reindex (s 3) F = _
      rw [Finsupp.mapDomain_comp]
      change _ = Finsupp.mapDomain L (reindex (s 2) F)
      rw [e1, e2]
      change (AddMonoidAlgebra.coeff G).mapDomain _ =
        ((AddMonoidAlgebra.coeff G).mapDomain _).mapDomain L
      rw [← Finsupp.mapDomain_comp]
      congr 1
      funext k
      simp [L, pow_two, Nat.mul_assoc]
    have hinj : Set.InjOn (s 3) (AddMonoidAlgebra.coeff F).support := by
      intro k hk l hl hkl
      obtain ⟨i, r, hi, -, hr, hpr, rfl⟩ := hfac k hk
      obtain ⟨j, t, hj, -, ht, hpt, rfl⟩ := hfac l hl
      rw [h3 i r hi hpr, h3 j t hj hpt] at hkl
      have h := same_exponent_band (hsize hr) (hsize ht) hkl
      have hij : i = j := by omega
      subst j
      have hrt : r = t := by omega
      rw [hrt]
    -- Matching the two shifts replaces an offset r > 1 by a smaller offset t in the support.
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hk' : s 3 k ∈ ((AddMonoidAlgebra.coeff F).mapDomain (s 3)).support := by
        rw [Finsupp.mapDomain_support_of_injOn _ hinj]
        exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
      rw [he] at hk'
      obtain ⟨l, hl, hkl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk')
      obtain ⟨i, r, hi, hr0, hr, hpr, hkr⟩ := hfac k hk
      obtain ⟨j, t, hj, ht0, ht, hpt, hlt⟩ := hfac l hl
      have ht' : 1 + p * (t - 1) ≤ p ^ (n - j + 1) := by
        rw [pow_succ']
        have hn := Nat.mul_le_mul_left p (show t - 1 + 1 ≤ p ^ (n - j) by omega)
        rw [mul_add, mul_one] at hn
        exact (Nat.add_le_add_right hp.pos _).trans (by rwa [Nat.add_comm p])
      have hmatch : p ^ (n - i + 3) + r =
          p ^ (n - j + 3) + (1 + p * (t - 1)) := by
        rw [← h3 i r hi hpr, ← hL j t hj ht0 hpt]
        simpa only [Function.comp_apply, hkr, hlt] using hkl.symm
      have hij : i = j := by
        have := same_exponent_band (hsize hr) ht' hmatch
        omega
      subst j
      have hrt : r = 1 + p * (t - 1) := by omega
      by_cases h : t = 1
      · exact ⟨i, by simp [hkr, hrt, h]⟩
      have hdiff : t < r := by
        have ht2 := Nat.mul_le_mul_right (t - 1) hp.two_le
        omega
      have hlk : l < k := by
        rw [hlt, hkr]
        exact Nat.mul_lt_mul_of_pos_left hdiff (pow_pos hp.pos _)
      obtain ⟨a, ha⟩ := ih l hlk hl
      have ht1 : t = 1 := by
        rw [hlt] at ha
        calc
          t = ordCompl[p] (p ^ i * t) := (Nat.ordCompl_pow_mul_of_not_dvd i hp hpt).symm
          _ = ordCompl[p] (p ^ a) := by rw [ha]
          _ = 1 := Nat.ordCompl_self_pow hp
      exact (h ht1).elim

private theorem exists_divisor_of_power_difference (D : P p) (hD : D ≠ 0) :
    ∃ m n : ℕ, m < n ∧ D ∣ (X ^ p ^ n - X ^ p ^ m : P p) := by
  have instModuleFinite : Module.Finite (ZMod p) (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
  have instFinite : Finite (AdjoinRoot D) := Module.finite_of_finite (ZMod p)
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => AdjoinRoot.mk D (X ^ p ^ i))
  have aux {m n : ℕ} (he : AdjoinRoot.mk D (X ^ p ^ n) = AdjoinRoot.mk D (X ^ p ^ m)) :
      D ∣ (X ^ p ^ n - X ^ p ^ m : P p) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, he, sub_self]
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, aux he.symm⟩
  · exact ⟨j, i, h, aux he⟩

private def Certificate (F : P p) : Prop :=
  ∃ U V : P p, PowerWitness U ∧ PowerWitness V ∧
    X * V ∣ U ∧ (X * F + 1) ∣ (U - V) ∧ X ∣ F ∧
    ∃ G H J : P p,
      U ^ (p ^ 2) * F - X * G ^ p = H ^ p - H ∧
      U ^ (p ^ 3) * F - X * G ^ (p ^ 2) = J ^ p - J

private theorem certificate_iff (F : P p) : F ∈ additivePolynomials p ↔ Certificate F := by
  have hp := (Fact.out : p.Prime)
  have hD : X * F + 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun G : P p => G.coeff 0) h
    simp [mul_coeff_zero] at h0
  have hdeg : F.natDegree ≤ (X * F + 1).natDegree := by
    by_cases hF : F = 0
    · simp [hF]
    · have hX : (X * F).natDegree = F.natDegree + 1 := by
        rw [natDegree_mul X_ne_zero hF, natDegree_X, add_comm]
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hX]), hX]
      omega
  have hbound {m n : ℕ} (hmn : p ^ m < p ^ n)
      (hd : X * F + 1 ∣ X ^ p ^ n - X ^ p ^ m) : F.natDegree ≤ p ^ n := by
    have hdeg' : (X ^ p ^ n - X ^ p ^ m : P p).natDegree = p ^ n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa), natDegree_X_pow]
    have hn : (X ^ p ^ n - X ^ p ^ m : P p) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdeg'
      exact (pow_ne_zero n hp.ne_zero) hdeg'.symm
    exact hdeg.trans ((natDegree_le_of_dvd hd hn).trans_eq hdeg')
  have hpos (hx : X ∣ F) (k : ℕ) (hk : k ∈ F.support) : 0 < k := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact (mem_support_iff.mp hk) (X_dvd_iff.mp hx)
  have hpow (n j : ℕ) : ((X : P p) ^ p ^ n) ^ p ^ j = X ^ p ^ (n + j) := by
    rw [← pow_mul, pow_add]
  constructor
  · intro hF
    have hx : X ∣ F := by
      apply X_dvd_iff.mpr
      by_contra h
      obtain ⟨i, hi⟩ := hF 0 (mem_support_iff.mpr h)
      exact (pow_ne_zero i hp.ne_zero) hi.symm
    obtain ⟨m, n, hmn, hdvd⟩ := exists_divisor_of_power_difference _ hD
    have hlt := Nat.pow_lt_pow_right hp.one_lt hmn
    have huv : (X : P p) * X ^ p ^ m ∣ X ^ p ^ n := by
      rw [mul_comm X, ← pow_succ]
      exact pow_dvd_pow X hlt
    obtain ⟨G, H, J, hH, hJ⟩ :=
      (shifted_comparison (hbound hlt hdvd) (hpos hx)).mp hF
    exact ⟨_, _, (powerWitness_iff _).mpr ⟨n, rfl⟩, (powerWitness_iff _).mpr ⟨m, rfl⟩,
      huv, hdvd, hx, G, H, J, by rwa [hpow], by rwa [hpow]⟩
  · rintro ⟨U, V, hU, hV, huv, hdvd, hx, G, H, J, hH, hJ⟩
    obtain ⟨n, rfl⟩ := (powerWitness_iff _).mp hU
    obtain ⟨m, rfl⟩ := (powerWitness_iff _).mp hV
    have hlt : p ^ m < p ^ n := by
      have h := natDegree_le_of_dvd huv (pow_ne_zero _ X_ne_zero)
      rw [natDegree_mul X_ne_zero (pow_ne_zero _ X_ne_zero),
        natDegree_X, natDegree_X_pow, natDegree_X_pow] at h
      omega
    exact (shifted_comparison (hbound hlt hdvd) (hpos hx)).mpr
      ⟨G, H, J, by simpa only [hpow] using hH, by simpa only [hpow] using hJ⟩

private theorem certificate_diophantine :
    IsDiophantineSet (RingHom.id (P p)) { F | Certificate F } := by
  classical
  let f : MvPolynomial (Fin 1 ⊕ Fin 14) (P p) := MvPolynomial.X (Sum.inl 0)
  let v (i : Fin 14) : MvPolynomial (Fin 1 ⊕ Fin 14) (P p) := MvPolynomial.X (Sum.inr i)
  let Z : MvPolynomial (Fin 1 ⊕ Fin 14) (P p) := MvPolynomial.C X
  refine ⟨14, {
    v 2 ^ 2 + Z * v 2 * v 3 + v 3 ^ 2 - 1,
    v 0 - (MvPolynomial.C 2 * v 2 + Z * v 3),
    v 0 - Z - (v 4 ^ p - v 4),
    v 5 ^ 2 + Z * v 5 * v 6 + v 6 ^ 2 - 1,
    v 1 - (MvPolynomial.C 2 * v 5 + Z * v 6),
    v 1 - Z - (v 7 ^ p - v 7),
    v 0 - Z * v 1 * v 8,
    v 0 - v 1 - (Z * f + 1) * v 9,
    f - Z * v 10,
    v 0 ^ (p ^ 2) * f - Z * v 11 ^ p - (v 12 ^ p - v 12),
    v 0 ^ (p ^ 3) * f - Z * v 11 ^ (p ^ 2) - (v 13 ^ p - v 13)
    }, ?_⟩
  intro x
  simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    f, v, Z, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_one, Sum.elim_inl, Sum.elim_inr, RingHom.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨u, w, ⟨a, b, c, ha, hb, hc⟩, ⟨d, e, g, hd, he, hg⟩,
      ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩, l, m, n, hl, hm⟩
    exact ⟨![u, w, a, b, c, d, e, g, q, r, s, l, m, n],
      ha, hb, hc, hd, he, hg, hq, hr, hs, hl, hm⟩
  · rintro ⟨y, ha, hb, hc, hd, he, hg, hq, hr, hs, hl, hm⟩
    exact ⟨y 0, y 1, ⟨y 2, y 3, y 4, ha, hb, hc⟩, ⟨y 5, y 6, y 7, hd, he, hg⟩,
      ⟨y 8, hq⟩, ⟨y 9, hr⟩, ⟨y 10, hs⟩, y 11, y 12, y 13, hl, hm⟩

end

/--
Resolved true: Demeyer proves that every recursively enumerable subset of `𝔽_q[Z]^k` is Diophantine
over `𝔽_q[Z]`. The instance `q = p`, `k = 1` applies to the additive polynomials because they form a
decidable, hence recursively enumerable, subset of `𝔽_p[Z]`: a polynomial is additive exactly when
every exponent of a monomial with nonzero coefficient is a power of `p`, a finite check on its
coefficient list. Source: AIM workshop Extensions of Hilbert's tenth problem, problem list moderated
by B. Poonen and T. Scanlon, notes by J. Demeyer, Question 5 (T. Pheidas),
https://aimath.org/WWN/hilberts10th/hilberts10th.pdf; resolution: J. Demeyer, Recursively enumerable
sets of polynomials over a finite field are Diophantine, Invent. Math. 170 (2007), 655-670, abstract
and Section 5: every recursively enumerable subset of F_q[Z]^k (any prime power q, any k ≥ 1) is
Diophantine over F_q[Z]; §1: the Diophantine interpretation of F_q[W, Z] over F_q[Z] uses the
language {+, ·, 0, 1, Z}, https://doi.org/10.1007/s00222-007-0078-6.
-/
public theorem additivePolynomialsDiophantine_holds : additivePolynomialsDiophantine := by
  intro p hp
  let instFactPrime : Fact p.Prime := ⟨hp⟩
  have h : additivePolynomials p = { F | Certificate F } :=
    Set.ext certificate_iff
  rw [h]
  exact certificate_diophantine

end MathlibExt.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118Wanted
