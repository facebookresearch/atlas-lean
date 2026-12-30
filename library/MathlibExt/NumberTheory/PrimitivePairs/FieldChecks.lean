/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.Residue
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.CoeffList

/-!
# Primitive pairs from polynomial certificates

For `p > 0` and `q = p ^ h.length < 2 ^ 26`, `extensionTest` checks `X ^ q = X` modulo
`X ^ h.length - value X h` with coefficients modulo `p`. It requires the reduced product to
have at most `h.length` coefficients, including one coprime to `p`.
The obstruction test uses the full relation `X ^ q = X`.
-/

namespace MetaMathlibExt.PrimitivePairs

open Polynomial Residue

variable {F : Type*} [Field F] {q p : ℕ} {ps : List ℕ}

private lemma product_ne (x : F) (q : ℕ) (ps : List ℕ) :
    product x q ps ≠ 0 ↔ (x ≠ 0 ∧ x ^ 2 + 1 ≠ 0) ∧
      ∀ l ∈ ps, x ^ ((q - 1) / l) ≠ 1 ∧ (x ^ 2 + 1) ^ ((q - 1) / l) ≠ x ^ ((q - 1) / l) := by
  induction ps with
  | nil => simp [product]
  | cons l ls ih =>
    simp only [product, mul_ne_zero_iff, ih, sub_ne_zero, List.forall_mem_cons]
    tauto

private lemma quad_eq {x : F} (hx : x ≠ 0) : x ^ 2 + 1 = (x + x⁻¹) * x := by
  rw [add_mul, inv_mul_cancel₀ hx, sq]

private lemma map_product {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (x : R)
    (q : ℕ) (ps : List ℕ) : f (product x q ps) = product (f x) q ps := by
  induction ps <;> simp_all [product]

private lemma map_value {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (x : R)
    (a : List ℕ) : f (value x a) = value (f x) a := by
  induction a <;> simp_all [value]

/-- Specialize `Polynomial.coeff_ofCoeffList` to the natural coefficients of the
Horner expression at `X` over a field, including indices beyond the list. -/
private lemma coeff_value (a : List ℕ) (i : ℕ) :
    (value (X : F[X]) a).coeff i = (a[i]?.getD 0 : ℕ) := by
  have he : value (X : F[X]) a = ofCoeffList (a.map (Nat.cast : ℕ → F)) := by
    induction a with
    | nil => simp [value]
    | cons c a ih => simp [value, ih, ofCoeffList_cons]
  rw [he, coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[i]? <;> simp

private lemma degree_value (a : List ℕ) :
    (value (X : F[X]) a).degree < a.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_value, List.getElem?_eq_none hi]
  simp

variable [Fintype F]

private lemma pair_of_nonzero (hq : Fintype.card F = q) (hs : ps.toFinset = (q - 1).primeFactors)
    {x : F} (h : product x q ps ≠ 0) :
    IsPrimitiveRoot x (q - 1) ∧ IsPrimitiveRoot (x + x⁻¹) (q - 1) := by
  obtain ⟨⟨hx, hy⟩, ht⟩ := (product_ne _ _ _).mp h
  have hq' : 1 < q := hq ▸ Fintype.one_lt_card (α := F)
  have hu : x + x⁻¹ ≠ 0 := left_ne_zero_of_mul ((quad_eq hx) ▸ hy : (x + x⁻¹) * x ≠ 0)
  have hp (z : F) (hz : z ≠ 0) (hd : ∀ l ∈ ps, z ^ ((q - 1) / l) ≠ 1) :
      IsPrimitiveRoot z (q - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_of_pow_and_pow_div_prime
      (by rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one z hz)
    intro l hl hl'
    apply hd l
    rw [← List.mem_toFinset, hs]
    exact Nat.mem_primeFactors.mpr ⟨hl, hl', by omega⟩
  refine ⟨hp x hx fun l hl => (ht l hl).1, hp _ hu ?_⟩
  intro l hl he
  apply (ht l hl).2
  rw [quad_eq hx, mul_pow, he, one_mul]

private lemma vanishes_dvd (g : F[X]) (hg : ∀ z : F, g.eval z = 0) :
    X ^ Fintype.card F - X ∣ g := by
  let A : F[X] := X ^ Fintype.card F - X
  have hq := Fintype.one_lt_card (α := F)
  have hd : A.natDegree = Fintype.card F := natDegree_X_pow_sub_X hq
  have hm : A.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have ha : A ≠ 1 := fun h => by rw [h, natDegree_one] at hd; omega
  have he (z : F) : (g %ₘ A).eval z = 0 := by
    have hh := congrArg (eval z) (modByMonic_add_div g A)
    rw [eval_add, eval_mul, hg] at hh
    have hx : A.eval z = 0 := by simp [A, FiniteField.pow_card]
    simpa [hx] using hh
  exact (modByMonic_eq_zero_iff_dvd hm).mp
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id he
      ((natDegree_modByMonic_lt g hm ha).trans_le hd.le))

/-- For positive `p` and `q = p ^ h.length < 2 ^ 26`, test the relation `X ^ q = X`
modulo `X ^ h.length - value X h` with coefficients modulo `p`. Require the product for
the given list to reduce to at most `h.length` coefficients with one coprime to `p`. -/
@[expose] public def extensionTest (q : ℕ) (ps : List ℕ) (p : ℕ) (h : List ℕ) : Bool :=
  let r := test p h q ps
  0 < p && q < 2 ^ 26 && q == p ^ h.length &&
    zero p (lin p (p - 1) [0, 1] (power p h [0, 1] q 26)) &&
    r.length ≤ h.length && r.any fun c => c.gcd p == 1

/-- If `extensionTest` succeeds for `p,h` and the entries of `ps` form exactly the set
of prime divisors of `q - 1`, then any field of size `q` contains a primitive pair. -/
public theorem pair_of_extension (hq : Fintype.card F = q)
    (hs : ps.toFinset = (q - 1).primeFactors) {h : List ℕ} (hc : extensionTest q ps p h = true) :
    ∃ x : F, IsPrimitiveRoot x (q - 1) ∧ IsPrimitiveRoot (x + x⁻¹) (q - 1) := by
  simp only [extensionTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hpos, hl⟩, he⟩, hz⟩, hlen⟩, c, hc, hcop⟩ := hc
  obtain ⟨_, hprime, _⟩ := FiniteField.card F (ringChar F)
  have hp : (p : F) = 0 := by
    rw [ringChar.spec]
    apply hprime.dvd_of_dvd_pow (n := h.length)
    rw [← he, ← hq, ← ringChar.spec, FiniteField.cast_card_eq_zero]
  let H : F[X] := X ^ h.length - value X h
  let x := AdjoinRoot.root H
  have hx : x ^ h.length = value x h := by
    have h0 := AdjoinRoot.mk_self (f := H)
    change AdjoinRoot.mk H (X ^ h.length - value X h) = 0 at h0
    rw [map_sub, map_pow, map_value, AdjoinRoot.mk_X, sub_eq_zero] at h0
    exact h0
  have hp' : (p : AdjoinRoot H) = 0 := by
    simpa using congrArg (AdjoinRoot.of H) hp
  have hf : H ∣ X ^ q - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    have hh := value_zero hp' x hz
    rw [value_sub hp' hpos, value_power hp' hx _ _ _ hl, show value x [0, 1] = x by
      simp [value]] at hh
    exact hh
  have hn : value (X : F[X]) (test p h q ps) ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have hh := coeff_value (F := F) (test p h q ps) i
    rw [h0, coeff_zero, hi] at hh
    have hd := (ringChar.spec F c).mp hh.symm
    exact hprime.not_dvd_one (hcop ▸ Nat.dvd_gcd hd ((ringChar.spec F p).mp hp))
  have hm : H.Monic := monic_X_pow_sub (degree_value h)
  have hd : H.natDegree = h.length := by
    apply natDegree_eq_of_degree_eq_some
    unfold H
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_value _
  have hne := AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hn
    (by rw [hd]; exact ((natDegree_lt_iff_degree_lt hn).mpr (degree_value _)).trans_le hlen)
  rw [map_value, AdjoinRoot.mk_X, value_test hp' hpos hx hl] at hne
  by_contra! hbad
  have hdvd : H ∣ product X q ps := by
    apply hf.trans
    rw [← hq]
    apply vanishes_dvd
    intro z
    change evalRingHom z _ = _
    rw [map_product, coe_evalRingHom, eval_X, hq]
    by_contra hn'
    exact hbad z (pair_of_nonzero hq hs hn').1 (pair_of_nonzero hq hs hn').2
  have := AdjoinRoot.mk_eq_zero.mpr hdvd
  rw [map_product, AdjoinRoot.mk_X] at this
  exact hne this

/-- For `2 ≤ q` and positive `p`, check `q < 2^26`, that each listed index lies between
2 and `q - 1` inclusive, and that the product reduces to zero modulo `X ^ q - X`
with coefficients modulo `p`. -/
@[expose] public def obstruction (p q : ℕ) (ps : List ℕ) : Bool :=
  q < 2 ^ 26 && (ps.all fun l => 1 < l && l ≤ q - 1) &&
    zero p (test p (0 :: 1 :: List.replicate (q - 2) 0) q ps)

/-- In a finite field of characteristic `p` and size `q`, a successful obstruction
check for any list rules out primitive pairs. -/
public theorem no_pair_of_obstruction [CharP F p] (hq : Fintype.card F = q)
    (hc : obstruction p q ps = true) :
    ¬ ∃ x : F, IsPrimitiveRoot x (q - 1) ∧ IsPrimitiveRoot (x + x⁻¹) (q - 1) := by
  rintro ⟨x, hx, hy⟩
  simp only [obstruction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hl, hs⟩, hz⟩ := hc
  have hp := CharP.cast_eq_zero F p
  have hpos : 0 < p := (FiniteField.card F p).choose_spec.1.pos
  have hn : 1 < q := hq ▸ Fintype.one_lt_card (α := F)
  let h := 0 :: 1 :: List.replicate (q - 2) 0
  have he : x ^ h.length = value x h := by
    have hv : value x (List.replicate (q - 2) 0) = 0 :=
      value_zero hp _ (by simp [zero])
    rw [show h.length = q by simp [h]; omega, ← hq, FiniteField.pow_card]
    simp [h, value, hv]
  have heq := value_zero hp x hz
  rw [value_test hp hpos he hl] at heq
  apply (product_ne x q ps).mpr _ heq
  have hx0 := hx.ne_zero (by omega)
  rw [quad_eq hx0]
  refine ⟨⟨hx0, mul_ne_zero (hy.ne_zero (by omega)) hx0⟩, ?_⟩
  intro l hmem
  obtain ⟨h1, h2⟩ := hs l hmem
  have hd := Nat.not_dvd_of_pos_of_lt (Nat.div_pos h2 (by omega)) (Nat.div_lt_self
    (by omega : 0 < q - 1) h1)
  refine ⟨fun e => hd (hx.dvd_of_pow_eq_one _ e), fun e => hd (hy.dvd_of_pow_eq_one _ ?_)⟩
  rw [mul_pow] at e
  exact mul_right_cancel₀ (pow_ne_zero _ hx0) (e.trans (one_mul _).symm)

end MetaMathlibExt.PrimitivePairs
