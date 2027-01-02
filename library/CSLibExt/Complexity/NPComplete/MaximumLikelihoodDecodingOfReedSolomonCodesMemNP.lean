/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP

An instance specifies a binary defining polynomial `f` of degree `m = |f| - 1 ≥ 1` with leading
bit `1`, `n` distinct `m`-bit evaluation points `D`, a degree bound `k`, `n` target `m`-bit
vectors `y`, and a distance bound `w`. Elements of `AdjoinRoot f = (ZMod 2)[X] / (f)` are
represented uniquely by `m`-bit vectors of coefficients in the power basis `1, α, …, α^{m-1}`.

A certificate is a pair `(us, cs)` of lists of `m`-bit vectors:

* `us` has length `m - 1` and certifies `Irreducible f`: for each `d` with `1 ≤ d < m`, the
  `(d - 1)`-th entry `u_d` satisfies `u_d · (X^{2^d} + X) ≡ 1 (mod f)`.
* `cs` has length `k` and lists the coefficients of a message polynomial `p` of degree less than `k`
  in Horner order (highest degree first).

Both checks use one multiplication routine `polyMulMod` in `(ZMod 2)[X] / (f)`, built from
shift-and-XOR reduction (`mulXMod`). `Accepts` is the check on a decoded instance and a decoded
certificate; `sound` and `complete` show that some certificate passes it exactly when the instance
is well formed and feasible. For such an instance, `complete` builds an accepted certificate whose
encoding has length at most `18 N ^ 2 + 3 N + 1`, where `N` is the length of the canonical encoding
of the instance. The loops of the check are left folds whose accumulators stay polynomially long, so
the check is raw polynomial-time, and `mem_NP_of_polyRaw` gives membership in NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

open Polynomial
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool
private abbrev Rows := List Bits
private abbrev Certificate := Rows × Rows

/-! ### Bit-vector representation of `(ZMod 2)[X] / (f)` -/

private noncomputable def polyOfBits (v : Bits) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range v.length, monomial j (bit (v.getD j false))

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem bit_decide_ne_zero : ∀ c : ZMod 2, bit (decide (c ≠ 0)) = c
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem coeff_polyOfBits (v : Bits) (j : ℕ) :
    (polyOfBits v).coeff j = if j < v.length then bit (v.getD j false) else 0 := by
  rw [polyOfBits, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial]
  by_cases hj : j < v.length
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkj : k ≠ j := by
      rw [Finset.mem_range] at hk
      omega
    simp [hkj]

private theorem polyOfBits_injective {u v : Bits} (hlen : u.length = v.length)
    (h : polyOfBits u = polyOfBits v) : u = v := by
  refine List.ext_getElem hlen fun j hj₁ hj₂ => ?_
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff j) h
  simp only [coeff_polyOfBits, hj₁, hj₂, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.getD_some] at hc
  exact bit_injective hc

private theorem degree_polyOfBits_lt {v : Bits} {m : ℕ} (hv : v.length ≤ m) :
    (polyOfBits v).degree < m := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  simp [coeff_polyOfBits, show ¬ j < v.length by omega]

private theorem exists_polyOfBits_eq {p : (ZMod 2)[X]} {m : ℕ} (hp : p.degree < m) :
    ∃ v : Bits, v.length = m ∧ polyOfBits v = p := by
  refine ⟨List.ofFn fun j : Fin m => decide (p.coeff j ≠ 0), by simp, ?_⟩
  ext j
  rw [coeff_polyOfBits, List.length_ofFn]
  by_cases hj : j < m
  · simp only [hj, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    exact bit_decide_ne_zero _
  · simp only [hj, ↓reduceIte]
    exact ((Polynomial.degree_lt_iff_coeff_zero p m).mp hp j (by omega)).symm

private theorem polyOfBits_nil : polyOfBits [] = 0 := by
  simp [polyOfBits]

private theorem polyOfBits_cons (b : Bool) (v : Bits) :
    polyOfBits (b :: v) = C (bit b) + X * polyOfBits v := by
  ext j
  cases j with
  | zero =>
    simp [coeff_polyOfBits]
  | succ j =>
    simp only [coeff_polyOfBits, List.length_cons, Nat.succ_lt_succ_iff, coeff_add, coeff_C_succ,
      zero_add, coeff_X_mul]
    split <;> simp

private theorem polyOfBits_append_singleton (v : Bits) (b : Bool) :
    polyOfBits (v ++ [b]) = polyOfBits v + monomial v.length (bit b) := by
  ext j
  simp only [coeff_polyOfBits, List.length_append, List.length_singleton, coeff_add, coeff_monomial]
  by_cases hlt : j < v.length
  · have hlt' : j < v.length + 1 := by omega
    have hne : v.length ≠ j := by omega
    simp [hlt, hlt', hne, List.getD_eq_getElem?_getD]
  · by_cases heq : j = v.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · have hge : ¬ j < v.length + 1 := by omega
      have hne : v.length ≠ j := by omega
      simp [hlt, hge, hne]

private theorem monic_polyOfBits_append_true (fTail : Bits) :
    (polyOfBits (fTail ++ [true])).Monic := by
  rw [polyOfBits_append_singleton]
  have h1 : monomial fTail.length (bit true) = (X : (ZMod 2)[X]) ^ fTail.length := by
    simp [bit, monomial_one_right_eq_X_pow]
  rw [h1, add_comm]
  refine (monic_X_pow fTail.length).add_of_left ?_
  calc (polyOfBits fTail).degree < fTail.length := degree_polyOfBits_lt le_rfl
    _ = ((X : (ZMod 2)[X]) ^ fTail.length).degree := (degree_X_pow fTail.length).symm

private theorem natDegree_polyOfBits_append_true (fTail : Bits) :
    (polyOfBits (fTail ++ [true])).natDegree = fTail.length := by
  rw [polyOfBits_append_singleton]
  have h1 : monomial fTail.length (bit true) = (X : (ZMod 2)[X]) ^ fTail.length := by
    simp [bit, monomial_one_right_eq_X_pow]
  rw [h1, add_comm]
  have hd : (polyOfBits fTail).degree < ((X : (ZMod 2)[X]) ^ fTail.length).degree := by
    rw [degree_X_pow]
    exact degree_polyOfBits_lt le_rfl
  rw [natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

private theorem degree_polyOfBits_append_true (fTail : Bits) :
    (polyOfBits (fTail ++ [true])).degree = fTail.length := by
  rw [Polynomial.degree_eq_natDegree (monic_polyOfBits_append_true fTail).ne_zero,
    natDegree_polyOfBits_append_true]

private theorem toField_eq_mk (i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance)
    (v : Bits) : toField i v = AdjoinRoot.mk (modulus i) (polyOfBits v) := by
  simp only [toField, polyOfBits, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private theorem mk_polyOfBits_injective {fTail u v : Bits} (hu : u.length = fTail.length)
    (hv : v.length = fTail.length)
    (h : AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits u) =
      AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits v)) : u = v := by
  rw [AdjoinRoot.mk_eq_mk] at h
  have hdeg : (polyOfBits u - polyOfBits v).degree < (polyOfBits (fTail ++ [true])).degree := by
    rw [degree_polyOfBits_append_true]
    exact (degree_sub_le _ _).trans_lt
      (max_lt (degree_polyOfBits_lt hu.le) (degree_polyOfBits_lt hv.le))
  have hzero : polyOfBits u - polyOfBits v = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  exact polyOfBits_injective (hu.trans hv.symm) (sub_eq_zero.mp hzero)

private theorem exists_mk_polyOfBits_eq (fTail : Bits)
    (z : AdjoinRoot (polyOfBits (fTail ++ [true]))) :
    ∃ v : Bits, v.length = fTail.length ∧
      AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits v) = z := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  let f := polyOfBits (fTail ++ [true])
  have hmon : f.Monic := monic_polyOfBits_append_true fTail
  have hdeg : (q %ₘ f).degree < fTail.length := by
    rw [← degree_polyOfBits_append_true fTail]
    exact Polynomial.degree_modByMonic_lt q hmon
  obtain ⟨v, hv, hp⟩ := exists_polyOfBits_eq hdeg
  refine ⟨v, hv, ?_⟩
  rw [hp, AdjoinRoot.mk_eq_mk]
  exact Polynomial.dvd_modByMonic_sub q f

private theorem toField_injective {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hlast : i.1.getLast? = some true) {u v : Bits}
    (hu : u.length = i.1.length - 1) (hv : v.length = i.1.length - 1)
    (h : toField i u = toField i v) : u = v := by
  have hf : i.1.dropLast ++ [true] = i.1 := List.dropLast_append_getLast? true hlast
  have hlen : i.1.dropLast.length = i.1.length - 1 := List.length_dropLast
  rw [toField_eq_mk, toField_eq_mk] at h
  have hm : modulus i = polyOfBits (i.1.dropLast ++ [true]) := by
    change polyOfBits i.1 = _
    rw [hf]
  rw [hm] at h
  exact mk_polyOfBits_injective (hu.trans hlen.symm) (hv.trans hlen.symm) h

private theorem exists_toField_eq {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hlast : i.1.getLast? = some true) (z : AdjoinRoot (modulus i)) :
    ∃ v : Bits, v.length = i.1.length - 1 ∧ toField i v = z := by
  rcases i with ⟨fBits, D, k, Y, bound⟩
  have hf : fBits.dropLast ++ [true] = fBits := List.dropLast_append_getLast? true hlast
  generalize fBits.dropLast = fTail at hf
  subst hf
  obtain ⟨v, hv, hmk⟩ := exists_mk_polyOfBits_eq fTail z
  exact ⟨v, by simpa using hv, by rw [toField_eq_mk]; exact hmk⟩

/-! ### Bit-vector arithmetic modulo `f` -/

private def zeroOf (v : Bits) : Bits :=
  List.replicate v.length false

private def oneOf : Bits → Bits
  | [] => []
  | _ :: rest => true :: List.replicate rest.length false

private theorem length_oneOf (v : Bits) : (oneOf v).length = v.length := by
  cases v <;> simp [oneOf]

private theorem polyOfBits_zeroOf (v : Bits) : polyOfBits (zeroOf v) = 0 := by
  ext j
  rw [coeff_polyOfBits, coeff_zero]
  split
  · simp [zeroOf, List.getD_eq_getElem?_getD, bit]
  · rfl

private theorem polyOfBits_oneOf {v : Bits} (hv : 0 < v.length) : polyOfBits (oneOf v) = 1 := by
  cases v with
  | nil => simp at hv
  | cons b rest =>
    rw [oneOf, polyOfBits_cons]
    have hz : polyOfBits (List.replicate rest.length false) = 0 := polyOfBits_zeroOf rest
    rw [hz, mul_zero, add_zero]
    simp [bit]

private theorem polyOfBits_zipWith_xor {u v : Bits} (h : u.length = v.length) :
    polyOfBits (List.zipWith xor u v) = polyOfBits u + polyOfBits v := by
  ext j
  simp only [coeff_polyOfBits, List.length_zipWith, h, min_self, coeff_add]
  by_cases hj : j < v.length
  · have hju : j < u.length := h ▸ hj
    simp only [hj, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem hju, List.getElem?_eq_getElem hj, Option.getD_some, bit_xor]
  · simp [hj]

private def mulXMod (fTail a : Bits) : Bits :=
  if a.isEmpty then []
  else
    let shift := false :: a.dropLast
    if a.getLastD false then List.zipWith xor shift fTail else shift

private theorem length_mulXMod_le (fTail a : Bits) : (mulXMod fTail a).length ≤ a.length := by
  unfold mulXMod
  cases a with
  | nil => simp
  | cons b a =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [List.length_zipWith, List.length_cons, List.length_dropLast]
      omega
    · simp only [List.length_cons, List.length_dropLast]
      omega

private theorem length_mulXMod {fTail a : Bits} (ha : a.length = fTail.length) :
    (mulXMod fTail a).length = fTail.length := by
  unfold mulXMod
  cases a with
  | nil =>
    simp only [List.length_nil] at ha
    simp [ha]
  | cons b a =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [List.length_zipWith, List.length_cons, List.length_dropLast] at ha ⊢
      omega
    · simp only [List.length_cons, List.length_dropLast] at ha ⊢
      omega

private theorem mk_polyOfBits_mulXMod {fTail a : Bits} (hm : 0 < fTail.length)
    (ha : a.length = fTail.length) :
    AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits (mulXMod fTail a)) =
      AdjoinRoot.root (polyOfBits (fTail ++ [true])) *
        AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits a) := by
  have hne : a ≠ [] := by
    intro h; subst h; simp at ha; omega
  have hsplit : a.dropLast ++ [a.getLast hne] = a := List.dropLast_append_getLast hne
  have hgl : a.getLastD false = a.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  have hdlen : a.dropLast.length = fTail.length - 1 := by simp [ha]
  have hshiftlen : (false :: a.dropLast).length = fTail.length := by simp [hdlen]; omega
  have ha_poly : polyOfBits a = polyOfBits a.dropLast +
      monomial (fTail.length - 1) (bit (a.getLast hne)) := by
    conv_lhs => rw [← hsplit]
    rw [polyOfBits_append_singleton, hdlen]
  have hx_mul : X * polyOfBits a = polyOfBits (false :: a.dropLast) +
      monomial fTail.length (bit (a.getLast hne)) := by
    rw [ha_poly, mul_add, polyOfBits_cons]
    have hbf : bit false = 0 := rfl
    rw [hbf, map_zero, zero_add]
    congr 1
    rw [X_mul_monomial, show fTail.length - 1 + 1 = fTail.length by omega]
  have hne_empty : a.isEmpty = false := by cases a <;> simp_all
  simp only [mulXMod, hne_empty, Bool.false_eq_true, ↓reduceIte, hgl]
  rw [← AdjoinRoot.mk_X, ← map_mul, hx_mul]
  cases hb : a.getLast hne with
  | false =>
    simp [bit]
  | true =>
    simp only [↓reduceIte]
    rw [polyOfBits_zipWith_xor hshiftlen, map_add, map_add]
    congr 1
    have hchar : ∀ z : AdjoinRoot (polyOfBits (fTail ++ [true])), z + z = 0 := by
      intro z
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc z + z = (AdjoinRoot.of _ (2 : ZMod 2)) * z := by
            rw [map_ofNat, two_mul]
        _ = 0 := by rw [h2, map_zero, zero_mul]
    have hadd : AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits fTail) +
        AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (monomial fTail.length (bit true)) = 0 := by
      rw [← map_add, ← polyOfBits_append_singleton, AdjoinRoot.mk_self]
    calc AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits fTail)
        = AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits fTail) + 0 := (add_zero _).symm
      _ = AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits fTail) +
            (AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits fTail) +
              AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (monomial fTail.length (bit true))) := by
            rw [hadd]
      _ = AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (monomial fTail.length (bit true)) := by
            rw [← add_assoc, hchar, zero_add]

private def mulStep (fTail : Bits) (s : Bits × Bits) (b : Bool) : Bits × Bits :=
  (mulXMod fTail s.1, if b then List.zipWith xor s.2 s.1 else s.2)

private def mulLoop (fTail b cur acc : Bits) : Bits :=
  (b.foldl (mulStep fTail) (cur, acc)).2

private def polyMulMod (fTail a b : Bits) : Bits :=
  mulLoop fTail b a (zeroOf a)

private theorem length_mulStep_foldl_le (fTail b : Bits) {n : ℕ} {s : Bits × Bits}
    (hs : s.1.length ≤ n ∧ s.2.length ≤ n) :
    (b.foldl (mulStep fTail) s).1.length ≤ n ∧ (b.foldl (mulStep fTail) s).2.length ≤ n := by
  refine List.foldlRecOn b _ (motive := fun s : Bits × Bits => s.1.length ≤ n ∧ s.2.length ≤ n)
    hs fun t ht b _ => ⟨(length_mulXMod_le _ _).trans ht.1, ?_⟩
  cases b
  · exact ht.2
  · exact (List.length_zipWith.trans_le (min_le_left _ _)).trans ht.2

private theorem length_polyMulMod_le (fTail a b : Bits) :
    (polyMulMod fTail a b).length ≤ a.length :=
  (length_mulStep_foldl_le fTail b ⟨le_rfl, by simp [zeroOf]⟩).2

private theorem length_mulLoop {fTail : Bits} :
    ∀ (b cur acc : Bits), cur.length = fTail.length → acc.length = fTail.length →
      (mulLoop fTail b cur acc).length = fTail.length
  | [], _, acc, _, hacc => hacc
  | b :: bs, cur, acc, hcur, hacc => by
    refine length_mulLoop bs (mulXMod fTail cur)
      (if b then List.zipWith xor acc cur else acc) (length_mulXMod hcur) ?_
    cases b <;> simp [hcur, hacc]

private theorem length_polyMulMod {fTail a : Bits} (b : Bits) (ha : a.length = fTail.length) :
    (polyMulMod fTail a b).length = fTail.length :=
  length_mulLoop b a (zeroOf a) ha (by simp [zeroOf, ha])

private theorem mk_polyOfBits_mulLoop {fTail : Bits} (hm : 0 < fTail.length) :
    ∀ (b cur acc : Bits), cur.length = fTail.length → acc.length = fTail.length →
      AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits (mulLoop fTail b cur acc)) =
        AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits acc) +
          AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits cur) *
            AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits b)
  | [], cur, acc, _, _ => by simp [mulLoop, polyOfBits_nil]
  | b :: bs, cur, acc, hcur, hacc => by
    have hacc' : (if b then List.zipWith xor acc cur else acc).length = fTail.length := by
      cases b <;> simp [hcur, hacc]
    refine (mk_polyOfBits_mulLoop hm bs _ _ (length_mulXMod hcur) hacc').trans ?_
    rw [mk_polyOfBits_mulXMod hm hcur, polyOfBits_cons, map_add, map_mul, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bit, map_zero, zero_add]
      ring
    | true =>
      simp only [↓reduceIte, polyOfBits_zipWith_xor (hacc.trans hcur.symm), map_add, bit, map_one]
      ring

private theorem mk_polyOfBits_polyMulMod {fTail a : Bits} (b : Bits) (hm : 0 < fTail.length)
    (ha : a.length = fTail.length) :
    AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits (polyMulMod fTail a b)) =
      AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits a) *
        AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits b) := by
  rw [polyMulMod, mk_polyOfBits_mulLoop hm b a (zeroOf a) ha (by simp [zeroOf, ha]),
    polyOfBits_zeroOf, map_zero, zero_add]

/-! ### Finite-field irreducibility characterization over `ZMod 2` -/

private theorem dvd_X_pow_two_pow_add_X_of_irreducible {g : (ZMod 2)[X]} (hg : Irreducible g) :
    g ∣ (X : (ZMod 2)[X]) ^ (2 ^ g.natDegree) + X := by
  have h := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  rwa [Nat.card_zmod, CharTwo.sub_eq_add] at h

private theorem not_dvd_X_pow_two_pow_add_X_of_irreducible {f : (ZMod 2)[X]} (hf : Irreducible f)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : d < f.natDegree) :
    ¬ f ∣ (X : (ZMod 2)[X]) ^ (2 ^ d) + X := by
  intro h
  have h' : f ∣ (X : (ZMod 2)[X]) ^ (Nat.card (ZMod 2) ^ d) - X := by
    rwa [Nat.card_zmod, CharTwo.sub_eq_add]
  have hdvd := hf.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X h'
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

-- Over `ZMod 2`, every irreducible polynomial of degree `d` divides `X^(2^d) + X`, so coprimality
-- for all `1 ≤ d < deg f` rules out proper factors; conversely, an irreducible `f` of degree `m`
-- cannot divide `X^(2^d) + X` for `1 ≤ d < m` since `m` does not divide `d`.
private theorem irreducible_iff_forall_inv_frobenius {f : (ZMod 2)[X]} (hmon : f.Monic)
    (hm : 1 ≤ f.natDegree) :
    Irreducible f ↔ ∀ d, 1 ≤ d → d < f.natDegree →
      ∃ u : (ZMod 2)[X],
        AdjoinRoot.mk f u * ((AdjoinRoot.root f) ^ (2 ^ d) + AdjoinRoot.root f) = 1 := by
  constructor
  · intro hirr d hd1 hd
    have hndvd := not_dvd_X_pow_two_pow_add_X_of_irreducible hirr hd1 hd
    obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr hndvd
    refine ⟨b, ?_⟩
    have hmk := congrArg (AdjoinRoot.mk f) hab
    simp only [map_add, map_mul, map_pow, map_one, AdjoinRoot.mk_self, AdjoinRoot.mk_X,
      mul_zero, zero_add] at hmk
    exact hmk
  · intro hinv
    have hf0 : f ≠ 0 := hmon.ne_zero
    have hfnu : ¬ IsUnit f := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf0]
      intro hdeg
      have : f.natDegree = 0 := by exact_mod_cast hdeg
      omega
    rw [irreducible_iff]
    refine ⟨hfnu, ?_⟩
    by_contra hred
    push Not at hred
    obtain ⟨a, b, hab, hanu, hbnu⟩ := hred
    have ha0 : a ≠ 0 := fun h => hf0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hf0 (by simp [hab, h])
    have hpos : ∀ {q : (ZMod 2)[X]}, q ≠ 0 → ¬ IsUnit q → 1 ≤ q.natDegree := by
      intro q hq0 hqnu
      by_contra hlt
      have hqdeg : q.natDegree = 0 := by omega
      apply hqnu
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hqdeg]
      rfl
    have hadeg : 1 ≤ a.natDegree := hpos ha0 hanu
    have hbdeg : 1 ≤ b.natDegree := hpos hb0 hbnu
    have hsum : f.natDegree = a.natDegree + b.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    obtain ⟨g, hgirr, hga⟩ := WfDvdMonoid.exists_irreducible_factor hanu ha0
    have hgf : g ∣ f := dvd_trans hga ⟨b, hab⟩
    have hg0 : g ≠ 0 := hgirr.ne_zero
    have hgpos : 1 ≤ g.natDegree := hpos hg0 hgirr.not_isUnit
    have hgle : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hga ha0
    have hglt : g.natDegree < f.natDegree := by omega
    obtain ⟨u, hu⟩ := hinv g.natDegree hgpos hglt
    have hmk : AdjoinRoot.mk f (u * ((X : (ZMod 2)[X]) ^ (2 ^ g.natDegree) + X)) =
        AdjoinRoot.mk f 1 := by
      simpa [map_mul, map_add, map_pow, AdjoinRoot.mk_X] using hu
    have hfdvd : f ∣ u * ((X : (ZMod 2)[X]) ^ (2 ^ g.natDegree) + X) - 1 :=
      AdjoinRoot.mk_eq_mk.mp hmk
    have hgdvd1 : g ∣ u * ((X : (ZMod 2)[X]) ^ (2 ^ g.natDegree) + X) - 1 :=
      dvd_trans hgf hfdvd
    have hgdvd2 : g ∣ u * ((X : (ZMod 2)[X]) ^ (2 ^ g.natDegree) + X) :=
      dvd_mul_of_dvd_right (dvd_X_pow_two_pow_add_X_of_irreducible hgirr) u
    have hg1 : g ∣ 1 := by
      have hsub := dvd_sub hgdvd2 hgdvd1
      simpa using hsub
    exact hgirr.not_isUnit (isUnit_of_dvd_one hg1)

/-! ### Irreducibility checker on bit-vector certificates -/

private def irredLoop (fTail r0 : Bits) : Bits → Rows → Bool
  | _, [] => true
  | curR, u :: us =>
    let nextR := polyMulMod fTail curR curR
    let g := List.zipWith xor nextR r0
    let prod := polyMulMod fTail u g
    decide (prod = oneOf fTail) && irredLoop fTail r0 nextR us

private def irredCheck (fTail : Bits) (us : Rows) : Bool :=
  let r0 := mulXMod fTail (oneOf fTail)
  irredLoop fTail r0 r0 us

private def rPow (fTail : Bits) : ℕ → Bits
  | 0 => mulXMod fTail (oneOf fTail)
  | d + 1 => polyMulMod fTail (rPow fTail d) (rPow fTail d)

private theorem length_rPow (fTail : Bits) : ∀ d : ℕ, (rPow fTail d).length = fTail.length
  | 0 => length_mulXMod (length_oneOf fTail)
  | d + 1 => length_polyMulMod (rPow fTail d) (length_rPow fTail d)

private theorem mk_polyOfBits_rPow {fTail : Bits} (hm : 0 < fTail.length) :
    ∀ d : ℕ, AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits (rPow fTail d)) =
      (AdjoinRoot.root (polyOfBits (fTail ++ [true]))) ^ (2 ^ d)
  | 0 => by
    rw [rPow, mk_polyOfBits_mulXMod hm (length_oneOf fTail), polyOfBits_oneOf hm, map_one,
      mul_one, pow_zero, pow_one]
  | d + 1 => by
    rw [rPow, mk_polyOfBits_polyMulMod _ hm (length_rPow fTail d), mk_polyOfBits_rPow hm d,
      pow_succ, pow_mul, sq]

private theorem irredLoop_iff {fTail : Bits} (hm : 0 < fTail.length) :
    ∀ (d : ℕ) (us : Rows), (∀ u ∈ us, u.length = fTail.length) →
      (irredLoop fTail (rPow fTail 0) (rPow fTail d) us = true ↔
        ∀ j (hj : j < us.length),
          AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits us[j]) *
            ((AdjoinRoot.root (polyOfBits (fTail ++ [true]))) ^ (2 ^ (d + j + 1)) +
              AdjoinRoot.root (polyOfBits (fTail ++ [true]))) = 1)
  | _, [], _ => by simp [irredLoop]
  | d, u :: us, hlen => by
    have hu : u.length = fTail.length := hlen u (by simp)
    have hus : ∀ v ∈ us, v.length = fTail.length := fun v hv => hlen v (by simp [hv])
    have ih := irredLoop_iff hm (d + 1) us hus
    simp only [irredLoop, Bool.and_eq_true, decide_eq_true_eq]
    have hprod_len :
        (polyMulMod fTail u (List.zipWith xor (rPow fTail (d + 1)) (rPow fTail 0))).length =
          fTail.length := length_polyMulMod _ hu
    have hmk_eq :
        polyMulMod fTail u (List.zipWith xor (rPow fTail (d + 1)) (rPow fTail 0)) = oneOf fTail ↔
          AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits u) *
            ((AdjoinRoot.root (polyOfBits (fTail ++ [true]))) ^ (2 ^ (d + 1)) +
              AdjoinRoot.root (polyOfBits (fTail ++ [true]))) = 1 := by
      constructor
      · intro heq
        have hmk := congrArg (fun v => AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits v))
          heq
        rw [mk_polyOfBits_polyMulMod _ hm hu,
          polyOfBits_zipWith_xor ((length_rPow fTail (d + 1)).trans (length_rPow fTail 0).symm),
          map_add, mk_polyOfBits_rPow hm (d + 1), mk_polyOfBits_rPow hm 0, pow_zero, pow_one,
          polyOfBits_oneOf hm, map_one] at hmk
        exact hmk
      · intro hmk
        apply mk_polyOfBits_injective hprod_len (length_oneOf fTail)
        rw [mk_polyOfBits_polyMulMod _ hm hu,
          polyOfBits_zipWith_xor ((length_rPow fTail (d + 1)).trans (length_rPow fTail 0).symm),
          map_add, mk_polyOfBits_rPow hm (d + 1), mk_polyOfBits_rPow hm 0, pow_zero, pow_one,
          polyOfBits_oneOf hm, map_one]
        exact hmk
    change (polyMulMod fTail u (List.zipWith xor (rPow fTail (d + 1)) (rPow fTail 0)) =
        oneOf fTail ∧ irredLoop fTail (rPow fTail 0) (rPow fTail (d + 1)) us = true) ↔ _
    rw [hmk_eq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have hr := hrest j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
    · intro hall
      have h0 := hall 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      refine ⟨h0, fun j hj => ?_⟩
      have hr := hall (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem irreducible_of_irredCheck {fTail : Bits} {us : Rows} (hm : 0 < fTail.length)
    (hlen : us.length = fTail.length - 1) (hrows : ∀ u ∈ us, u.length = fTail.length)
    (hok : irredCheck fTail us = true) :
    Irreducible (polyOfBits (fTail ++ [true])) := by
  have hmon := monic_polyOfBits_append_true fTail
  have hdeg := natDegree_polyOfBits_append_true fTail
  rw [irreducible_iff_forall_inv_frobenius hmon (by omega)]
  intro d hd1 hd
  have hall := (irredLoop_iff hm 0 us hrows).mp hok
  have hj : d - 1 < us.length := by omega
  refine ⟨polyOfBits us[d - 1], ?_⟩
  have hval := hall (d - 1) hj
  have hdeq : 0 + (d - 1) + 1 = d := by omega
  rwa [hdeq] at hval

private theorem exists_irredCheck_of_irreducible {fTail : Bits} (hm : 0 < fTail.length)
    (hirr : Irreducible (polyOfBits (fTail ++ [true]))) :
    ∃ us : Rows, us.length = fTail.length - 1 ∧ (∀ u ∈ us, u.length = fTail.length) ∧
      irredCheck fTail us = true := by
  have hmon := monic_polyOfBits_append_true fTail
  have hdeg := natDegree_polyOfBits_append_true fTail
  have hall := (irreducible_iff_forall_inv_frobenius hmon (by omega)).mp hirr
  have hchoice : ∀ j : Fin (fTail.length - 1), ∃ u : Bits, u.length = fTail.length ∧
      AdjoinRoot.mk (polyOfBits (fTail ++ [true])) (polyOfBits u) *
        ((AdjoinRoot.root (polyOfBits (fTail ++ [true]))) ^ (2 ^ (j.val + 1)) +
          AdjoinRoot.root (polyOfBits (fTail ++ [true]))) = 1 := by
    intro j
    obtain ⟨u, hu⟩ := hall (j.val + 1) (by omega) (by omega)
    obtain ⟨v, hv, hmk⟩ := exists_mk_polyOfBits_eq fTail (AdjoinRoot.mk _ u)
    exact ⟨v, hv, by rw [hmk]; exact hu⟩
  choose uOf huLen huEq using hchoice
  refine ⟨List.ofFn uOf, by simp, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact huLen j
  · refine (irredLoop_iff hm 0 (List.ofFn uOf) ?_).mpr ?_
    · intro u hu
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      exact huLen j
    · intro j hj
      simp only [List.length_ofFn] at hj
      simpa [List.getElem_ofFn] using huEq ⟨j, hj⟩

/-! ### Reed-Solomon polynomial evaluation and Hamming distance -/

private def evalLoop (fTail x acc : Bits) (cs : Rows) : Bits :=
  cs.foldl (fun acc c => List.zipWith xor (polyMulMod fTail acc x) c) acc

private def evalPoly (fTail x : Bits) (cs : Rows) : Bits :=
  evalLoop fTail x (zeroOf fTail) cs

private theorem length_evalLoop {fTail x : Bits} :
    ∀ (acc : Bits) (cs : Rows), acc.length = fTail.length → (∀ c ∈ cs, c.length = fTail.length) →
      (evalLoop fTail x acc cs).length = fTail.length
  | acc, [], hacc, _ => hacc
  | acc, c :: cs, hacc, hcs => by
    have hmul : (polyMulMod fTail acc x).length = fTail.length := length_polyMulMod x hacc
    have hc : c.length = fTail.length := hcs c (by simp)
    refine length_evalLoop _ cs (by simp [hmul, hc]) (fun d hd => hcs d (by simp [hd]))

private theorem length_evalPoly {fTail x : Bits} {cs : Rows}
    (hcs : ∀ c ∈ cs, c.length = fTail.length) :
    (evalPoly fTail x cs).length = fTail.length :=
  length_evalLoop (zeroOf fTail) cs (by simp [zeroOf]) hcs

private noncomputable def polyOfCoeffs
    (i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance) (cs : Rows) :
    (AdjoinRoot (modulus i))[X] :=
  cs.foldl (fun q c => q * X + C (toField i c)) 0

private theorem degree_foldl_lt {R : Type*} [CommRing R] [Nontrivial R]
    (toR : Bits → R) :
    ∀ (cs : Rows) (q : R[X]) (d : ℕ), q.degree < d →
      (cs.foldl (fun acc c => acc * X + C (toR c)) q).degree < ((d + cs.length : ℕ) : WithBot ℕ)
  | [], q, d, hq => by simpa using hq
  | c :: cs, q, d, hq => by
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (q * X + C (toR c)).degree < ((d + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · calc (q * X).degree ≤ q.degree + X.degree := degree_mul_le _ _
          _ = q.degree + 1 := by rw [degree_X]
          _ < (d : WithBot ℕ) + 1 := WithBot.add_lt_add_right (by simp) hq
          _ = ((d + 1 : ℕ) : WithBot ℕ) := by norm_cast
      · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos d)
    have ih := degree_foldl_lt toR cs (q * X + C (toR c)) (d + 1) hstep
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem degree_polyOfCoeffs_lt
    {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hf : Irreducible (modulus i)) (cs : Rows) :
    (polyOfCoeffs i cs).degree < cs.length := by
  have : Fact (Irreducible (modulus i)) := ⟨hf⟩
  have h := degree_foldl_lt (toField i) cs 0 0 (by simp)
  simpa [polyOfCoeffs] using h

private theorem toField_polyMulMod {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hm : 2 ≤ i.1.length) (hlast : i.1.getLast? = some true) {a : Bits} (b : Bits)
    (ha : a.length = i.1.dropLast.length) :
    toField i (polyMulMod i.1.dropLast a b) = toField i a * toField i b := by
  rcases i with ⟨fBits, D, k, Y, bound⟩
  have hf : fBits.dropLast ++ [true] = fBits := List.dropLast_append_getLast? true hlast
  have hm' : 0 < fBits.dropLast.length := by simp at hm ⊢; omega
  generalize fBits.dropLast = fTail at hf hm' ha ⊢
  subst hf
  rw [toField_eq_mk, toField_eq_mk, toField_eq_mk]
  exact mk_polyOfBits_polyMulMod b hm' ha

private theorem eval_foldl_eq {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hm : 2 ≤ i.1.length) (hlast : i.1.getLast? = some true) {x : Bits} :
    ∀ (cs : Rows) (q : (AdjoinRoot (modulus i))[X]) (acc : Bits),
      acc.length = i.1.dropLast.length →
      (∀ c ∈ cs, c.length = i.1.dropLast.length) →
      q.eval (toField i x) = toField i acc →
      (cs.foldl (fun p c => p * X + C (toField i c)) q).eval (toField i x) =
        toField i (evalLoop i.1.dropLast x acc cs)
  | [], q, acc, _, _, hev => hev
  | c :: cs, q, acc, hacc, hcs, hev => by
    have hmul_len : (polyMulMod i.1.dropLast acc x).length = i.1.dropLast.length :=
      length_polyMulMod x hacc
    have hc : c.length = i.1.dropLast.length := hcs c (by simp)
    have hnext_len : (List.zipWith xor (polyMulMod i.1.dropLast acc x) c).length =
        i.1.dropLast.length := by simp [hmul_len, hc]
    have hstep : (q * X + C (toField i c)).eval (toField i x) =
        toField i (List.zipWith xor (polyMulMod i.1.dropLast acc x) c) := by
      rw [eval_add, eval_mul, eval_X, eval_C, hev, ← toField_polyMulMod hm hlast x hacc,
        toField_eq_mk, toField_eq_mk, toField_eq_mk,
        polyOfBits_zipWith_xor (hmul_len.trans hc.symm), map_add]
    simpa [List.foldl_cons, evalLoop] using
      eval_foldl_eq hm hlast cs (q * X + C (toField i c))
        (List.zipWith xor (polyMulMod i.1.dropLast acc x) c)
        hnext_len (fun d hd => hcs d (by simp [hd])) hstep

private theorem eval_polyOfCoeffs {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hm : 2 ≤ i.1.length) (hlast : i.1.getLast? = some true) {x : Bits} {cs : Rows}
    (hcs : ∀ c ∈ cs, c.length = i.1.dropLast.length) :
    (polyOfCoeffs i cs).eval (toField i x) = toField i (evalPoly i.1.dropLast x cs) := by
  refine eval_foldl_eq hm hlast cs 0 (zeroOf i.1.dropLast) (by simp [zeroOf]) hcs ?_
  rw [eval_zero, toField_eq_mk, polyOfBits_zeroOf, map_zero]

private theorem exists_polyOfCoeffs_eq {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (hlast : i.1.getLast? = some true) :
    ∀ (k : ℕ) (p : (AdjoinRoot (modulus i))[X]), p.degree < k →
      ∃ cs : Rows, cs.length = k ∧ (∀ c ∈ cs, c.length = i.1.length - 1) ∧
        polyOfCoeffs i cs = p
  | 0, p, hp => by
    have hp0 : p = 0 := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hp
      ext j
      exact hp j (Nat.zero_le j)
    exact ⟨[], rfl, by simp, by simp [polyOfCoeffs, hp0]⟩
  | k + 1, p, hp => by
    have hdiv_deg : p.divX.degree < k := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
      intro j hj
      rw [Polynomial.coeff_divX]
      exact hp (j + 1) (by omega)
    obtain ⟨cs₁, hlen₁, hrows₁, hpoly₁⟩ := exists_polyOfCoeffs_eq hlast k p.divX hdiv_deg
    obtain ⟨c₀, hc₀_len, hc₀_eq⟩ := exists_toField_eq hlast (p.coeff 0)
    refine ⟨cs₁ ++ [c₀], by simp [hlen₁], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hrows₁ c hc
      · exact hc₀_len
    · unfold polyOfCoeffs at hpoly₁ ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpoly₁, hc₀_eq]
      exact Polynomial.divX_mul_X_add p

private def hammingCount (fTail : Bits) (cs D Y : Rows) : ℕ :=
  ((D.zip Y).filter fun p => !decide (evalPoly fTail p.1 cs = p.2)).length

private theorem hammingCount_eq_card (fTail : Bits) (cs : Rows) :
    ∀ (D Y : Rows), Y.length = D.length →
      hammingCount fTail cs D Y =
        (Finset.univ.filter fun j : Fin D.length => evalPoly fTail D[j] cs ≠ Y.getD j []).card
  | [], [], _ => by simp [hammingCount]
  | x :: xs, y :: ys, hlen => by
    have hlen' : ys.length = xs.length := by simpa using hlen
    have ih := hammingCount_eq_card fTail cs xs ys hlen'
    rw [hammingCount] at ih ⊢
    rw [List.zip_cons_cons, List.filter_cons, Finset.card_filter]
    change _ = ∑ j : Fin (xs.length + 1),
        if evalPoly fTail (x :: xs)[j.val] cs ≠ (y :: ys).getD j.val [] then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, List.getD_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.getD_cons_succ]
    rw [Finset.card_filter] at ih
    refine Eq.trans ?_ (congrArg ((if evalPoly fTail x cs ≠ y then 1 else 0) + ·) ih)
    by_cases hxy : evalPoly fTail x cs = y <;> simp [hxy, Nat.add_comm]

private theorem hammingCount_eq_hammingDist
    {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    [Fact (Irreducible (modulus i))]
    (hm : 2 ≤ i.1.length) (hlast : i.1.getLast? = some true)
    (hylen : i.2.2.2.1.length = i.2.1.length)
    (hyrows : ∀ v ∈ i.2.2.2.1, v.length = i.1.length - 1)
    {cs : Rows} (hcs : ∀ c ∈ cs, c.length = i.1.length - 1) :
    hammingCount i.1.dropLast cs i.2.1 i.2.2.2.1 =
      hammingDist (Cslib.CodingTheory.ReedSolomon.encode (points i) (polyOfCoeffs i cs))
        (target i) := by
  have hcs' : ∀ c ∈ cs, c.length = i.1.dropLast.length := by
    simpa [List.length_dropLast] using hcs
  rw [hammingCount_eq_card _ _ _ _ hylen]
  unfold hammingDist
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cslib.CodingTheory.ReedSolomon.encode,
    points, target, eval_polyOfCoeffs hm hlast hcs']
  have hjy : j.val < i.2.2.2.1.length := hylen.symm ▸ j.isLt
  have hyj : (i.2.2.2.1.getD j.val []).length = i.1.length - 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some]
    exact hyrows _ (List.getElem_mem hjy)
  have hev : (evalPoly i.1.dropLast i.2.1[j] cs).length = i.1.length - 1 := by
    rw [length_evalPoly hcs', List.length_dropLast]
  exact ⟨fun hne heq => hne (toField_injective hlast hev hyj heq),
    fun hne heq => hne (congrArg (toField i) heq)⟩

/-! ### The check on decoded instances and certificates -/

private def Accepts (i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance)
    (cert : Certificate) : Prop :=
  2 ≤ i.1.length ∧ i.1.getLast? = some true ∧
    (∀ v ∈ i.2.1, v.length = i.1.length - 1) ∧ i.2.1.Nodup ∧
    i.2.2.2.1.length = i.2.1.length ∧ (∀ v ∈ i.2.2.2.1, v.length = i.1.length - 1) ∧
    0 < i.2.2.1 ∧ i.2.2.1 ≤ i.2.1.length ∧ 0 < i.2.2.2.2 ∧
    cert.1.length = i.1.length - 2 ∧ (∀ u ∈ cert.1, u.length = i.1.length - 1) ∧
    cert.2.length = i.2.2.1 ∧ (∀ c ∈ cert.2, c.length = i.1.length - 1) ∧
    irredCheck i.1.dropLast cert.1 = true ∧
    hammingCount i.1.dropLast cert.2 i.2.1 i.2.2.2.1 ≤ i.2.2.2.2

private instance (i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance) (cert : Certificate) :
    Decidable (Accepts i cert) := by
  unfold Accepts
  infer_instance

private theorem sound {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    {cert : Certificate} (h : Accepts i cert) :
    WellFormed i ∧ MaximumLikelihoodDecodingOfReedSolomonCodesFeasible i := by
  obtain ⟨h2, hlast, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos, huslen, husrows, hcslen,
    hcsrows, hirred, hham⟩ := h
  have hf_eq : i.1.dropLast ++ [true] = i.1 := List.dropLast_append_getLast? true hlast
  have hm_pos : 0 < i.1.dropLast.length := by simp; omega
  have hirr_drop : Irreducible (polyOfBits (i.1.dropLast ++ [true])) :=
    irreducible_of_irredCheck hm_pos (by simp [huslen]; omega)
      (by simpa [List.length_dropLast] using husrows) hirred
  have hirr : Irreducible (modulus i) := by
    change Irreducible (polyOfBits i.1)
    rwa [← hf_eq]
  refine ⟨⟨h2, hlast, hirr, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos⟩, hirr, ?_⟩
  have : Fact (Irreducible (modulus i)) := ⟨hirr⟩
  refine ⟨Cslib.CodingTheory.ReedSolomon.encode (points i) (polyOfCoeffs i cert.2),
    Cslib.CodingTheory.ReedSolomon.encode_mem_code (points i) ?_, ?_⟩
  · rw [← hcslen]
    exact degree_polyOfCoeffs_lt hirr cert.2
  · rw [← hammingCount_eq_hammingDist h2 hlast hylen hyrows hcsrows]
    exact hham

private theorem length_encode_rows_le {rs : Rows} {m n : ℕ} (hn : rs.length ≤ n) (hm : m ≤ n)
    (h : ∀ v ∈ rs, v.length = m) : (bitEncode rs).length ≤ n * (6 * n + 1) :=
  (PolyRaw.length_encode_list_le rs (3 * n) fun v hv => by
    rw [length_bitEncode_bits, h v hv]; omega).trans (Nat.mul_le_mul hn (by omega))

private theorem complete {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance}
    (h : WellFormed i ∧ MaximumLikelihoodDecodingOfReedSolomonCodesFeasible i) :
    ∃ cert : Certificate, Accepts i cert ∧ (bitEncode cert).length ≤
      (Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
        Polynomial.C 1).eval (bitEncode i).length := by
  obtain ⟨⟨h2, hlast, hirr, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos⟩,
    ⟨hf, c, hc, hdist⟩⟩ := h
  have : Fact (Irreducible (modulus i)) := ⟨hf⟩
  obtain ⟨p, hpdeg, rfl⟩ := Cslib.CodingTheory.ReedSolomon.mem_code.mp hc
  have hf_eq : i.1.dropLast ++ [true] = i.1 := List.dropLast_append_getLast? true hlast
  have hm_pos : 0 < i.1.dropLast.length := by simp; omega
  have hirr_drop : Irreducible (polyOfBits (i.1.dropLast ++ [true])) := by
    rw [hf_eq]
    exact hirr
  obtain ⟨us, huslen, husrows, hirred⟩ := exists_irredCheck_of_irreducible hm_pos hirr_drop
  obtain ⟨cs, hcslen, hcsrows, hpoly⟩ := exists_polyOfCoeffs_eq hlast i.2.2.1 p hpdeg
  have huslen' : us.length = i.1.length - 2 := by simp [huslen]; omega
  have husrows' : ∀ u ∈ us, u.length = i.1.length - 1 := by
    simpa [List.length_dropLast] using husrows
  have hham : hammingCount i.1.dropLast cs i.2.1 i.2.2.2.1 ≤ i.2.2.2.2 := by
    rw [hammingCount_eq_hammingDist h2 hlast hylen hyrows hcsrows, hpoly]
    exact hdist
  refine ⟨(us, cs), ⟨h2, hlast, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos,
    huslen', husrows', hcslen, hcsrows, hirred, hham⟩, ?_⟩
  have hf_len := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hD_len := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have h₁ := length_encode_rows_le (rs := us) (n := (bitEncode i).length) (by omega) (by omega)
    husrows'
  have h₂ := length_encode_rows_le (rs := cs) (n := (bitEncode i).length) (by omega) (by omega)
    hcsrows
  rw [PolyRaw.length_encode_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith

/-! ### Polynomial running time -/

section PolyRaw

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

attribute [local fun_prop] PolyRaw.le

@[local fun_prop]
private theorem polyRaw_forall_mem {l : α → List δ} {p : α → δ → Prop} [∀ a, DecidablePred (p a)]
    (hl : PolyRaw l) (hp : PolyRaw fun q : α × δ => decide (p q.1 q.2)) :
    PolyRaw fun a => decide (∀ d ∈ l a, p a d) :=
  (PolyRaw.all_comp (p := fun a d => decide (p a d)) hl hp).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp

@[local fun_prop]
private theorem polyRaw_nodup [DecidableEq δ] {l : α → List δ} (hl : PolyRaw l) :
    PolyRaw fun a => decide (l a).Nodup :=
  (PolyRaw.decide_eq (PolyRaw.dedup_comp hl) hl).congr fun a => by simp [List.dedup_eq_self]

@[local fun_prop]
private theorem polyRaw_zipWith_xor {a b : α → Bits} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun s => List.zipWith xor (a s) (b s) :=
  .comp (.pair ha hb) (.of_bitsPair ZipXor.isPolyTime_zipWith_xor)

@[local fun_prop]
private theorem polyRaw_zeroOf {a : α → Bits} (ha : PolyRaw a) : PolyRaw fun s => zeroOf (a s) :=
  (PolyRaw.listMap (f := fun _ _ => false) ha (.const _)).congr fun _ => List.map_const' ..

@[local fun_prop]
private theorem polyRaw_oneOf {a : α → Bits} (ha : PolyRaw a) : PolyRaw fun s => oneOf (a s) :=
  (show PolyRaw fun s => if (a s).isEmpty then [] else true :: zeroOf ((a s).drop 1) by
    fun_prop).congr fun s => by cases a s <;> rfl

@[local fun_prop]
private theorem polyRaw_getLast? {a : α → Bits} (ha : PolyRaw a) :
    PolyRaw fun s => decide ((a s).getLast? = some true) :=
  (show PolyRaw fun s => (a s).getD ((a s).length - 1) false by fun_prop).congr fun s => by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    rcases (a s)[(a s).length - 1]? with _ | _ | _ <;> rfl

@[local fun_prop]
private theorem polyRaw_mulXMod {f a : α → Bits} (hf : PolyRaw f) (ha : PolyRaw a) :
    PolyRaw fun s => mulXMod (f s) (a s) := by
  have h (l : Bits) : (l.getLastD false = true) = (l.getLast? = some true) := by
    rw [List.getLastD_eq_getLast?]
    rcases l.getLast? with _ | _ | _ <;> simp
  simp only [mulXMod, h, List.dropLast_eq_take]
  fun_prop

@[local fun_prop]
private theorem polyRaw_polyMulMod {f a b : α → Bits} (hf : PolyRaw f) (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw fun s => polyMulMod (f s) (a s) (b s) := by
  have h := PolyRaw.foldl_ctx (c := fun p : Bits × Bits × Bits => (p.2.1, zeroOf p.2.1))
    (l := fun p => p.2.2) (f := fun x => mulStep x.1.1 x.2.1 x.2.2) (by fun_prop) (by fun_prop)
    (by simp only [mulStep]; fun_prop) (.C 9 * .X + 1) fun p j => by
      have := length_mulStep_foldl_le p.1 (p.2.2.take j) (n := p.2.1.length)
        (s := (p.2.1, zeroOf p.2.1)) ⟨le_rfl, by simp [zeroOf]⟩
      change (bitEncode (List.foldl (mulStep p.1) _ _)).length ≤ _
      simp only [PolyRaw.length_encode_prod, length_bitEncode_bits, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact .comp (f := fun s => (f s, a s, b s)) (by fun_prop) h.snd_comp

private def irredStep (fTail r0 : Bits) (s : Bool × Bits) (u : Bits) : Bool × Bits :=
  (s.1 && decide (polyMulMod fTail u (List.zipWith xor (polyMulMod fTail s.2 s.2) r0) =
    oneOf fTail), polyMulMod fTail s.2 s.2)

private theorem irredStep_foldl (fTail r0 : Bits) : ∀ (us : Rows) (ok : Bool) (r : Bits),
    (us.foldl (irredStep fTail r0) (ok, r)).1 = (ok && irredLoop fTail r0 r us)
  | [], ok, _ => (Bool.and_true ok).symm
  | _ :: us, _, _ => (irredStep_foldl fTail r0 us _ _).trans (Bool.and_assoc ..)

private theorem length_irredStep_foldl_le (fTail r0 : Bits) (us : Rows) {n : ℕ} {s : Bool × Bits}
    (hs : s.2.length ≤ n) : (us.foldl (irredStep fTail r0) s).2.length ≤ n :=
  List.foldlRecOn us _ (motive := fun s : Bool × Bits => s.2.length ≤ n) hs
    fun _ ht _ _ => (length_polyMulMod_le ..).trans ht

@[local fun_prop]
private theorem polyRaw_irredCheck {f : α → Bits} {us : α → Rows} (hf : PolyRaw f)
    (hus : PolyRaw us) : PolyRaw fun s => irredCheck (f s) (us s) := by
  have h := PolyRaw.foldl_ctx (c := fun p : Bits × Rows => (true, mulXMod p.1 (oneOf p.1)))
    (l := fun p => p.2) (f := fun x => irredStep x.1.1 (mulXMod x.1.1 (oneOf x.1.1)) x.2.1 x.2.2)
    (by fun_prop) (by fun_prop) (by simp only [irredStep]; fun_prop) (.C 3 * .X + .C 3)
    fun p j => by
      have := length_irredStep_foldl_le p.1 (mulXMod p.1 (oneOf p.1)) (p.2.take j)
        (s := (true, mulXMod p.1 (oneOf p.1))) (length_mulXMod (length_oneOf p.1)).le
      change (bitEncode (List.foldl (irredStep p.1 (mulXMod p.1 (oneOf p.1))) _ _)).length ≤ _
      simp only [PolyRaw.length_encode_prod, length_bitEncode_bits, PolyRaw.encode_bool,
        List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact (PolyRaw.comp (f := fun s => (f s, us s)) (by fun_prop) h.fst_comp).congr fun s =>
    irredStep_foldl (f s) (mulXMod (f s) (oneOf (f s))) (us s) true _

@[local fun_prop]
private theorem polyRaw_evalPoly {f x : α → Bits} {cs : α → Rows} (hf : PolyRaw f)
    (hx : PolyRaw x) (hcs : PolyRaw cs) : PolyRaw fun s => evalPoly (f s) (x s) (cs s) := by
  have h := PolyRaw.foldl_ctx (c := fun p : Bits × Bits × Rows => zeroOf p.1)
    (l := fun p => p.2.2)
    (f := fun y => List.zipWith xor (polyMulMod y.1.1 y.2.1 y.1.2.1) y.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (.C 3 * .X) fun p j => by
      have := List.foldlRecOn (p.2.2.take j)
        (fun acc c => List.zipWith xor (polyMulMod p.1 acc p.2.1) c)
        (motive := fun s : Bits => s.length ≤ p.1.length) (b := zeroOf p.1) (by simp [zeroOf])
        fun s hs c _ => (List.length_zipWith.trans_le (min_le_left _ _)).trans
          ((length_polyMulMod_le ..).trans hs)
      simp only [PolyRaw.length_encode_prod, length_bitEncode_bits, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact .comp (f := fun s => (f s, x s, cs s)) (by fun_prop) h

private theorem polyRaw_accepts : PolyRaw fun z :
    MaximumLikelihoodDecodingOfReedSolomonCodesInstance × Certificate =>
      decide (Accepts z.1 z.2) := by
  have hz := PolyRaw.zip (δ := Bits) (β := Bits)
  simp only [Accepts, hammingCount, List.dropLast_eq_take]
  fun_prop

end PolyRaw

/-- **MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLikelihoodDecodingOfReedSolomonCodes_mem_NP :
    maximumLikelihoodDecodingOfReedSolomonCodesDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Rows := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hd : PolyDecodable Rows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod hc
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod hd
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))))
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd)
    (P := fun i => WellFormed i ∧ MaximumLikelihoodDecodingOfReedSolomonCodesFeasible i)
    (fun x => ?_) polyRaw_accepts (fun _ _ h => sound (of_decide_eq_true h)) _
    fun _ h => (complete h).imp fun _ hw => ⟨decide_eq_true hw.1, hw.2⟩
  unfold maximumLikelihoodDecodingOfReedSolomonCodesDec
  cases bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
