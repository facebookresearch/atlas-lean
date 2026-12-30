/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.Computability.TuringMachine.Iteration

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

Both checks reuse a single polynomial-time multiplication primitive `polyMulMod` in
`(ZMod 2)[X] / (f)`, built from shift-and-XOR reduction (`mulXMod`) and bounded iteration
(`IsPolyTime.iterate`). Each helper on raw bit strings (`irredCheckRaw`, `evalPolyRaw`,
`hammingErrsRaw`) agrees with its decoded specification on well-formed encodings as produced by
`bitEncode` (and noncanonical binary natural payloads for `k` and `w`). Hamming distance is counted
in unary as empty self-delimiting frames and compared against the binary bound `w` with
`FrameLoop.frameLt`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

open Polynomial
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)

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

private def mulLoop (fTail : Bits) : Bits → Bits → Bits → Bits
  | [], _, acc => acc
  | b :: bs, cur, acc =>
    mulLoop fTail bs (mulXMod fTail cur) (if b then List.zipWith xor acc cur else acc)

private def polyMulMod (fTail a b : Bits) : Bits :=
  mulLoop fTail b a (zeroOf a)

private theorem length_mulLoop_le (fTail : Bits) :
    ∀ (b cur acc : Bits), (mulLoop fTail b cur acc).length ≤ acc.length
  | [], _, _ => le_rfl
  | b :: bs, cur, acc => by
    have ih := length_mulLoop_le fTail bs (mulXMod fTail cur)
      (if b then List.zipWith xor acc cur else acc)
    refine ih.trans ?_
    cases b <;> simp

private theorem length_polyMulMod_le (fTail a b : Bits) :
    (polyMulMod fTail a b).length ≤ a.length := by
  simpa [polyMulMod, zeroOf] using length_mulLoop_le fTail b a (zeroOf a)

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
    rw [mulLoop, mk_polyOfBits_mulLoop hm bs _ _ (length_mulXMod hcur) hacc',
      mk_polyOfBits_mulXMod hm hcur, polyOfBits_cons, map_add, map_mul, AdjoinRoot.mk_C,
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

private def evalLoop (fTail x : Bits) : Bits → Rows → Bits
  | acc, [] => acc
  | acc, c :: cs => evalLoop fTail x (List.zipWith xor (polyMulMod fTail acc x) c) cs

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

private def hammingCount (fTail : Bits) (cs : Rows) : Rows → Rows → ℕ
  | x :: xs, y :: ys =>
    (if evalPoly fTail x cs = y then 0 else 1) + hammingCount fTail cs xs ys
  | _, _ => 0

private theorem hammingCount_eq_card (fTail : Bits) (cs : Rows) :
    ∀ (D Y : Rows), Y.length = D.length →
      hammingCount fTail cs D Y =
        (Finset.univ.filter fun j : Fin D.length => evalPoly fTail D[j] cs ≠ Y.getD j []).card
  | [], [], _ => by simp [hammingCount]
  | x :: xs, y :: ys, hlen => by
    have hlen' : ys.length = xs.length := by simpa using hlen
    have ih := hammingCount_eq_card fTail cs xs ys hlen'
    rw [hammingCount, ih, Finset.card_filter, Finset.card_filter]
    change (if evalPoly fTail x cs = y then 0 else 1) + _ =
      ∑ j : Fin (xs.length + 1),
        if evalPoly fTail (x :: xs)[j.val] cs ≠ (y :: ys).getD j.val [] then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, List.getD_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.getD_cons_succ]
    by_cases hxy : evalPoly fTail x cs = y <;> simp [hxy]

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

/-! ### Canonical encodings and raw frame helpers -/

@[local simp]
private theorem firstFrame_delimit_nil (p : Bits) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

@[local simp]
private theorem afterFrame_delimit_nil (p : Bits) : afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

private theorem bitDecode_bits_eq {r v : Bits} (h : bitDecode r = some v) :
    r = bitEncode v := by
  change (undelimitBlocks r).bind (List.mapM (bitDecode (α := Bool))) = some v at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfor : List.Forall₂ (fun p b => p = bitEncode b) ps v :=
    (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ hb => bool_eq_of_decode hb
  have hmap : ps = v.map bitEncode := by
    have := List.forall₂_map_right_iff.mpr hfor
    rwa [List.forall₂_eq_eq_eq] at this
  rw [blocks_decode_sound hp, hmap]
  rfl

private theorem bitDecode_rows_eq {r : Bits} {rs : Rows} (h : bitDecode r = some rs) :
    r = bitEncode rs := by
  change (undelimitBlocks r).bind (List.mapM (bitDecode (α := Bits))) = some rs at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfor : List.Forall₂ (fun p v => p = bitEncode v) ps rs :=
    (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ hv => bitDecode_bits_eq hv
  have hmap : ps = rs.map bitEncode := by
    have := List.forall₂_map_right_iff.mpr hfor
    rwa [List.forall₂_eq_eq_eq] at this
  rw [blocks_decode_sound hp, hmap]
  rfl

private theorem blocks_rows (rs : Rows) :
    undelimitBlocks (bitEncode rs) = some (rs.map bitEncode) :=
  undelimitBlocks_flatten_delimit _

private theorem replicate_false_eq_frames : ∀ n : ℕ,
    List.replicate n false = ((List.replicate n ([] : Bits)).map delimit).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.flatten_cons,
      ← replicate_false_eq_frames n]
    rfl

private theorem undelimitBlocks_replicate_false (n : ℕ) :
    undelimitBlocks (List.replicate n false) = some (List.replicate n []) := by
  rw [replicate_false_eq_frames, undelimitBlocks_flatten_delimit]

private def eqBits (a b : Bits) : Bool :=
  all2 (fun _ p q => p.headD false == q.headD false) [] (bitEncode a) (bitEncode b)

private theorem eqBits_eq (a b : Bits) : eqBits a b = decide (a = b) := by
  have hall : eqBits a b = (decide (a.length = b.length) && (a.zip b).all fun p => p.1 == p.2) :=
    all2_decode (Q := fun x y : Bool => x == y) (bitDecode_bitEncode a) (bitDecode_bitEncode b)
      fun p q x y hp hq => by rw [bool_eq_of_decode hp, bool_eq_of_decode hq]; rfl
  rw [hall]
  clear hall
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        List.cons.injEq]
      cases x <;> cases y
      · simp [ih b]
      · simp
      · simp
      · simp [ih b]

private def sameLen (xs ys : Bits) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

private theorem sameLen_blocks {xs ys : Bits} {bs cs : Rows}
    (hx : undelimitBlocks xs = some bs) (hy : undelimitBlocks ys = some cs) :
    sameLen xs ys = decide (bs.length = cs.length) := by
  simp [sameLen, all2, hx, hy]

private def allLenEq (tEnc rowsEnc : Bits) : Bool :=
  allF sameLen tEnc rowsEnc

private theorem allLenEq_eq (t : Bits) (rs : Rows) :
    allLenEq (bitEncode t) (bitEncode rs) = rs.all fun v => decide (v.length = t.length) := by
  refine allF_decode (Q := fun v : Bits => decide (v.length = t.length)) (bitDecode_bitEncode rs)
    fun b v hv => ?_
  rw [bitDecode_bits_eq hv]
  have ht : undelimitBlocks (bitEncode t) = some (t.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  have hvb : undelimitBlocks (bitEncode v) = some (v.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  rw [sameLen_blocks ht hvb, List.length_map, List.length_map]
  exact decide_eq_decide.mpr eq_comm

private theorem nodup_of_countCheck (rs : Rows) :
    FrameCount.countCheck false (bitEncode rs) [true, true] = true ↔ rs.Nodup := by
  have hinj : Function.Injective (bitEncode (α := Bits)) := fun a b hab => by
    have := congrArg unframeBits hab
    simpa [unframeBits_encode] using this
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, blocks_rows, List.all_eq_true, beq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  constructor
  · intro h s
    by_cases hs : s ∈ rs.map bitEncode
    · have := h s hs; omega
    · rw [List.count_eq_zero.mpr hs]; omega
  · intro h s hs
    have := h s
    omega

/-! ### Iterated raw implementations of multiplication, irreducibility, evaluation and distance -/

private def mulSt (fTail remB cur acc : Bits) : Bits :=
  delimit fTail ++ (delimit remB ++ (delimit cur ++ acc))

private def mulStep (s : Bits) : Bits :=
  let fTail := firstFrame s
  let s1 := afterFrame s
  let remB := firstFrame s1
  let s2 := afterFrame s1
  let cur := firstFrame s2
  let acc := afterFrame s2
  if remB.isEmpty then s
  else
    mulSt fTail remB.tail (mulXMod fTail cur)
      (if remB.headD false then List.zipWith xor acc cur else acc)

private theorem mulStep_iterate (fTail : Bits) :
    ∀ (k : ℕ) (b cur acc : Bits), b.length ≤ k →
      afterFrame (afterFrame (afterFrame (mulStep^[k] (mulSt fTail b cur acc)))) =
        mulLoop fTail b cur acc
  | _, [], cur, acc, _ => by
    rw [Function.iterate_fixed (f := mulStep) (by simp [mulStep, mulSt])]
    simp [mulSt, mulLoop]
  | 0, _ :: _, _, _, hk => by simp at hk
  | k + 1, b :: bs, cur, acc, hk => by
    rw [Function.iterate_succ_apply]
    have hstep : mulStep (mulSt fTail (b :: bs) cur acc) =
        mulSt fTail bs (mulXMod fTail cur) (if b then List.zipWith xor acc cur else acc) := by
      simp [mulStep, mulSt]
    rw [hstep, mulStep_iterate fTail k bs _ _ (by simpa using hk), mulLoop]

private theorem length_mulStep (s : Bits) : (mulStep s).length ≤ s.length + 3 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  unfold mulStep
  dsimp only
  split
  · omega
  · have hmul := length_mulXMod_le (firstFrame s) (firstFrame (afterFrame (afterFrame s)))
    have hacc : (if (firstFrame (afterFrame s)).headD false then
        List.zipWith xor (afterFrame (afterFrame (afterFrame s)))
          (firstFrame (afterFrame (afterFrame s)))
        else afterFrame (afterFrame (afterFrame s))).length ≤
        (afterFrame (afterFrame (afterFrame s))).length := by
      split <;> simp
    simp only [mulSt, List.length_append, length_delimit, List.length_tail]
    omega

private def polyMulModRaw (fTail a b : Bits) : Bits :=
  let init := mulSt fTail b a (zeroOf a)
  afterFrame (afterFrame (afterFrame (mulStep^[(bitEncode init).length + 1] init)))

private theorem polyMulModRaw_eq (fTail a b : Bits) :
    polyMulModRaw fTail a b = polyMulMod fTail a b := by
  refine mulStep_iterate fTail _ b a (zeroOf a) ?_
  rw [length_bitEncode_bits]
  simp only [mulSt, List.length_append, length_delimit]
  omega

private def irredSt (ok : Bool) (fTail r0 curR remUs : Bits) : Bits :=
  delimit [ok] ++ (delimit fTail ++ (delimit r0 ++ (delimit curR ++ remUs)))

private def irredStep (s : Bits) : Bits :=
  let ok := (firstFrame s).headD false
  let s1 := afterFrame s
  let fTail := firstFrame s1
  let s2 := afterFrame s1
  let r0 := firstFrame s2
  let s3 := afterFrame s2
  let curR := firstFrame s3
  let remUs := afterFrame s3
  if remUs.isEmpty then s
  else
    let u := unframeBits (firstFrame remUs)
    let nextR := polyMulMod fTail curR curR
    let g := List.zipWith xor nextR r0
    let prod := polyMulMod fTail u g
    irredSt (ok && eqBits prod (oneOf fTail)) fTail r0 nextR (afterFrame remUs)

private theorem irredStep_iterate (fTail r0 : Bits) :
    ∀ (k : ℕ) (ok : Bool) (curR : Bits) (us : Rows), us.length ≤ k →
      (firstFrame (irredStep^[k] (irredSt ok fTail r0 curR (bitEncode us)))).headD false =
        (ok && irredLoop fTail r0 curR us)
  | _, ok, curR, [], _ => by
    have hnil : bitEncode ([] : Rows) = [] := rfl
    rw [hnil, Function.iterate_fixed (f := irredStep) (by simp [irredStep, irredSt])]
    simp [irredSt, irredLoop]
  | 0, _, _, _ :: _, hk => by simp at hk
  | k + 1, ok, curR, u :: us, hk => by
    rw [Function.iterate_succ_apply]
    have hcons : bitEncode (u :: us) = delimit (bitEncode u) ++ bitEncode us := rfl
    have hne : (delimit (bitEncode u) ++ bitEncode us).isEmpty = false := by
      cases bitEncode u <;> simp [delimit]
    have hstep : irredStep (irredSt ok fTail r0 curR (bitEncode (u :: us))) =
        irredSt (ok && decide (polyMulMod fTail u
          (List.zipWith xor (polyMulMod fTail curR curR) r0) = oneOf fTail))
          fTail r0 (polyMulMod fTail curR curR) (bitEncode us) := by
      simp only [irredStep, irredSt, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
        hcons, hne, Bool.false_eq_true, ↓reduceIte, unframeBits_encode, eqBits_eq]
    rw [hstep, irredStep_iterate fTail r0 k _ _ us (by simpa using hk)]
    simp [irredLoop, Bool.and_assoc]

private theorem length_irredStep (s : Bits) : (irredStep s).length ≤ s.length + 7 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame s)))
  unfold irredStep
  dsimp only
  split
  · omega
  · have hmul := length_polyMulMod_le (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame (afterFrame s))))
      (firstFrame (afterFrame (afterFrame (afterFrame s))))
    have ha := length_afterFrame_le (afterFrame (afterFrame (afterFrame (afterFrame s))))
    simp only [irredSt, List.length_append, length_delimit, List.length_singleton]
    omega

private def irredCheckRaw (fTail usEnc : Bits) : Bool :=
  let r0 := mulXMod fTail (oneOf fTail)
  let init := irredSt true fTail r0 r0 usEnc
  (firstFrame (irredStep^[(bitEncode init).length + 1] init)).headD false

private theorem irredCheckRaw_eq (fTail : Bits) (us : Rows) :
    irredCheckRaw fTail (bitEncode us) = irredCheck fTail us := by
  have hlen : us.length ≤ (bitEncode (irredSt true fTail (mulXMod fTail (oneOf fTail))
      (mulXMod fTail (oneOf fTail)) (bitEncode us))).length + 1 := by
    have hus : us.length ≤ (bitEncode us).length := decoded_list_length_le (bitDecode_bitEncode us)
    rw [length_bitEncode_bits]
    simp only [irredSt, List.length_append, length_delimit]
    omega
  simpa [irredCheckRaw, irredCheck] using irredStep_iterate fTail (mulXMod fTail (oneOf fTail))
    _ true (mulXMod fTail (oneOf fTail)) us hlen

private def evalSt (fTail x acc remCs : Bits) : Bits :=
  delimit fTail ++ (delimit x ++ (delimit acc ++ remCs))

private def evalStep (s : Bits) : Bits :=
  let fTail := firstFrame s
  let s1 := afterFrame s
  let x := firstFrame s1
  let s2 := afterFrame s1
  let acc := firstFrame s2
  let remCs := afterFrame s2
  if remCs.isEmpty then s
  else
    let c := unframeBits (firstFrame remCs)
    evalSt fTail x (List.zipWith xor (polyMulMod fTail acc x) c) (afterFrame remCs)

private theorem evalStep_iterate (fTail x : Bits) :
    ∀ (k : ℕ) (acc : Bits) (cs : Rows), cs.length ≤ k →
      firstFrame (afterFrame (afterFrame (evalStep^[k] (evalSt fTail x acc (bitEncode cs))))) =
        evalLoop fTail x acc cs
  | _, acc, [], _ => by
    have hnil : bitEncode ([] : Rows) = [] := rfl
    rw [hnil, Function.iterate_fixed (f := evalStep) (by simp [evalStep, evalSt])]
    simp [evalSt, evalLoop]
  | 0, _, _ :: _, hk => by simp at hk
  | k + 1, acc, c :: cs, hk => by
    rw [Function.iterate_succ_apply]
    have hcons : bitEncode (c :: cs) = delimit (bitEncode c) ++ bitEncode cs := rfl
    have hne : (delimit (bitEncode c) ++ bitEncode cs).isEmpty = false := by
      cases bitEncode c <;> simp [delimit]
    have hstep : evalStep (evalSt fTail x acc (bitEncode (c :: cs))) =
        evalSt fTail x (List.zipWith xor (polyMulMod fTail acc x) c) (bitEncode cs) := by
      simp only [evalStep, evalSt, firstFrame_delimit, afterFrame_delimit, hcons, hne,
        Bool.false_eq_true, ↓reduceIte, unframeBits_encode]
    rw [hstep, evalStep_iterate fTail x k _ cs (by simpa using hk), evalLoop]

private theorem length_evalStep (s : Bits) : (evalStep s).length ≤ s.length + 3 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  unfold evalStep
  dsimp only
  split
  · omega
  · have hmul := length_polyMulMod_le (firstFrame s) (firstFrame (afterFrame (afterFrame s)))
      (firstFrame (afterFrame s))
    have hzip : (List.zipWith xor (polyMulMod (firstFrame s)
        (firstFrame (afterFrame (afterFrame s))) (firstFrame (afterFrame s)))
        (unframeBits (firstFrame (afterFrame (afterFrame (afterFrame s)))))).length ≤
        (polyMulMod (firstFrame s) (firstFrame (afterFrame (afterFrame s)))
          (firstFrame (afterFrame s))).length := by simp
    have ha := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
    simp only [evalSt, List.length_append, length_delimit]
    omega

private def evalPolyRaw (fTail x csEnc : Bits) : Bits :=
  let init := evalSt fTail x (zeroOf fTail) csEnc
  firstFrame (afterFrame (afterFrame (evalStep^[(bitEncode init).length + 1] init)))

private theorem evalPolyRaw_eq (fTail x : Bits) (cs : Rows) :
    evalPolyRaw fTail x (bitEncode cs) = evalPoly fTail x cs := by
  have hlen :
      cs.length ≤ (bitEncode (evalSt fTail x (zeroOf fTail) (bitEncode cs))).length + 1 := by
    have hcs : cs.length ≤ (bitEncode cs).length := decoded_list_length_le (bitDecode_bitEncode cs)
    rw [length_bitEncode_bits]
    simp only [evalSt, List.length_append, length_delimit]
    omega
  exact evalStep_iterate fTail x _ (zeroOf fTail) cs hlen

private def hamSt (fTail csEnc remD remY errs : Bits) : Bits :=
  delimit fTail ++ (delimit csEnc ++ (delimit remD ++ (delimit remY ++ errs)))

private def hamStep (s : Bits) : Bits :=
  let fTail := firstFrame s
  let s1 := afterFrame s
  let csEnc := firstFrame s1
  let s2 := afterFrame s1
  let remD := firstFrame s2
  let s3 := afterFrame s2
  let remY := firstFrame s3
  let errs := afterFrame s3
  if remD.isEmpty || remY.isEmpty then s
  else
    let x := unframeBits (firstFrame remD)
    let y := unframeBits (firstFrame remY)
    let ev := evalPolyRaw fTail x csEnc
    let errs' := if eqBits ev y then errs else false :: errs
    hamSt fTail csEnc (afterFrame remD) (afterFrame remY) errs'

private theorem hamStep_iterate (fTail : Bits) (cs : Rows) :
    ∀ (k : ℕ) (D Y : Rows) (errs : Bits), D.length ≤ k →
      afterFrame (afterFrame (afterFrame (afterFrame
        (hamStep^[k] (hamSt fTail (bitEncode cs) (bitEncode D) (bitEncode Y) errs))))) =
        List.replicate (hammingCount fTail cs D Y) false ++ errs
  | _, [], Y, errs, _ => by
    have hnil : bitEncode ([] : Rows) = [] := rfl
    rw [hnil, Function.iterate_fixed (f := hamStep) (by simp [hamStep, hamSt])]
    simp [hamSt, hammingCount]
  | _, _ :: _, [], errs, _ => by
    have hnil : bitEncode ([] : Rows) = [] := rfl
    rw [hnil, Function.iterate_fixed (f := hamStep) (by simp [hamStep, hamSt])]
    simp [hamSt, hammingCount]
  | 0, _ :: _, _ :: _, _, hk => by simp at hk
  | k + 1, x :: xs, y :: ys, errs, hk => by
    rw [Function.iterate_succ_apply]
    have hxd : bitEncode (x :: xs) = delimit (bitEncode x) ++ bitEncode xs := rfl
    have hyd : bitEncode (y :: ys) = delimit (bitEncode y) ++ bitEncode ys := rfl
    have hne1 : (delimit (bitEncode x) ++ bitEncode xs).isEmpty = false := by
      cases bitEncode x <;> simp [delimit]
    have hne2 : (delimit (bitEncode y) ++ bitEncode ys).isEmpty = false := by
      cases bitEncode y <;> simp [delimit]
    have hstep : hamStep (hamSt fTail (bitEncode cs) (bitEncode (x :: xs))
        (bitEncode (y :: ys)) errs) =
        hamSt fTail (bitEncode cs) (bitEncode xs) (bitEncode ys)
          (if evalPoly fTail x cs = y then errs else false :: errs) := by
      simp only [hamStep, hamSt, firstFrame_delimit, afterFrame_delimit, hxd, hyd, hne1, hne2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, unframeBits_encode, evalPolyRaw_eq,
        eqBits_eq, decide_eq_true_eq]
    rw [hstep, hamStep_iterate fTail cs k xs ys _ (by simpa using hk)]
    by_cases heq : evalPoly fTail x cs = y
    · simp [hammingCount, heq]
    · simp only [hammingCount, heq, ↓reduceIte]
      rw [Nat.add_comm, List.replicate_succ']
      simp [List.append_assoc]

private theorem length_hamStep (s : Bits) : (hamStep s).length ≤ s.length + 5 := by
  have h1 := length_frames s
  have h2 := length_frames (afterFrame s)
  have h3 := length_frames (afterFrame (afterFrame s))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame s)))
  unfold hamStep
  dsimp only
  split
  · omega
  · have ha1 := length_afterFrame_le (firstFrame (afterFrame (afterFrame s)))
    have ha2 := length_afterFrame_le (firstFrame (afterFrame (afterFrame (afterFrame s))))
    have herr : (if eqBits (evalPolyRaw (firstFrame s)
        (unframeBits (firstFrame (firstFrame (afterFrame (afterFrame s)))))
        (firstFrame (afterFrame s)))
        (unframeBits (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame s))))))
        then afterFrame (afterFrame (afterFrame (afterFrame s)))
        else false :: afterFrame (afterFrame (afterFrame (afterFrame s)))).length ≤
        (afterFrame (afterFrame (afterFrame (afterFrame s)))).length + 1 := by
      split <;> simp
    simp only [hamSt, List.length_append, length_delimit]
    omega

private def hammingErrsRaw (fTail csEnc dEnc yEnc : Bits) : Bits :=
  let init := hamSt fTail csEnc dEnc yEnc []
  afterFrame (afterFrame (afterFrame (afterFrame (hamStep^[(bitEncode init).length + 1] init))))

private theorem hammingErrsRaw_eq (fTail : Bits) (cs D Y : Rows) :
    hammingErrsRaw fTail (bitEncode cs) (bitEncode D) (bitEncode Y) =
      List.replicate (hammingCount fTail cs D Y) false := by
  have hlen : D.length ≤ (bitEncode (hamSt fTail (bitEncode cs) (bitEncode D)
      (bitEncode Y) [])).length + 1 := by
    have hD : D.length ≤ (bitEncode D).length := decoded_list_length_le (bitDecode_bitEncode D)
    rw [length_bitEncode_bits]
    simp only [hamSt, List.length_append, length_delimit]
    omega
  simpa [hammingErrsRaw] using hamStep_iterate fTail cs _ D Y [] hlen

/-! ### The certificate verifier -/

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let fEnc := firstFrame x
  let x1 := afterFrame x
  let dEnc := firstFrame x1
  let x2 := afterFrame x1
  let kRaw := firstFrame x2
  let x3 := afterFrame x2
  let yEnc := firstFrame x3
  let wRaw := afterFrame x3
  let usEnc := firstFrame w
  let csEnc := afterFrame w
  let fBits := unframeBits fEnc
  let fTail := fBits.dropLast
  let fTailEnc := bitEncode fTail
  (bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    !fBits.tail.isEmpty &&
    fBits.getLastD false &&
    allLenEq fTailEnc dEnc &&
    FrameCount.countCheck false dEnc [true, true] &&
    sameLen dEnc yEnc &&
    allLenEq fTailEnc yEnc &&
    !kRaw.isEmpty &&
    (frameLt kRaw dEnc || frameCountEq kRaw dEnc) &&
    !wRaw.isEmpty &&
    sameLen usEnc (zeroOf fBits.tail.tail) &&
    allLenEq fTailEnc usEnc &&
    frameCountEq kRaw csEnc &&
    allLenEq fTailEnc csEnc &&
    irredCheckRaw fTail usEnc &&
    !frameLt wRaw (hammingErrsRaw fTail csEnc dEnc yEnc)

private theorem verify_iff {x w : Bits}
    {i : MaximumLikelihoodDecodingOfReedSolomonCodesInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    verify (x, w) = true ↔
      2 ≤ i.1.length ∧
      i.1.getLast? = some true ∧
      (∀ v ∈ i.2.1, v.length = i.1.length - 1) ∧
      i.2.1.Nodup ∧
      i.2.2.2.1.length = i.2.1.length ∧
      (∀ v ∈ i.2.2.2.1, v.length = i.1.length - 1) ∧
      0 < i.2.2.1 ∧
      i.2.2.1 ≤ i.2.1.length ∧
      0 < i.2.2.2.2 ∧
      cert.1.length = i.1.length - 2 ∧
      (∀ u ∈ cert.1, u.length = i.1.length - 1) ∧
      cert.2.length = i.2.2.1 ∧
      (∀ c ∈ cert.2, c.length = i.1.length - 1) ∧
      irredCheck i.1.dropLast cert.1 = true ∧
      hammingCount i.1.dropLast cert.2 i.2.1 i.2.2.2.1 ≤ i.2.2.2.2 := by
  obtain ⟨fBits, D, k, Y, bound⟩ := i
  obtain ⟨us, cs⟩ := cert
  obtain ⟨hf, hx1⟩ := decode_pair_fields hx
  obtain ⟨hD, hx2⟩ := decode_pair_fields hx1
  obtain ⟨hk, hx3⟩ := decode_pair_fields hx2
  obtain ⟨hY, hbound⟩ := decode_pair_fields hx3
  obtain ⟨hus, hcs⟩ := decode_pair_fields hw
  have hf_eq : firstFrame x = bitEncode fBits := bitDecode_bits_eq hf
  have hD_eq : firstFrame (afterFrame x) = bitEncode D := bitDecode_rows_eq hD
  have hY_eq : firstFrame (afterFrame (afterFrame (afterFrame x))) = bitEncode Y :=
    bitDecode_rows_eq hY
  have hus_eq : firstFrame w = bitEncode us := bitDecode_rows_eq hus
  have hcs_eq : afterFrame w = bitEncode cs := bitDecode_rows_eq hcs
  have hk_val : decodeNat (firstFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  have hb_val : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = bound :=
    Option.some.inj hbound
  have hlen2 : (!fBits.tail.isEmpty) = true ↔ 2 ≤ fBits.length := by
    cases fBits with
    | nil => simp
    | cons _ t => cases t <;> simp
  have hlast_iff : fBits.getLastD false = true ↔ fBits.getLast? = some true := by
    rw [List.getLastD_eq_getLast?]
    cases fBits.getLast? <;> simp
  have hpos_k : (!((firstFrame (afterFrame (afterFrame x))).isEmpty)) = true ↔ 0 < k := by
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, ← decodeNat_eq_zero_iff, hk_val]
    omega
  have hpos_b : (!((afterFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty)) = true ↔
      0 < bound := by
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, ← decodeNat_eq_zero_iff, hb_val]
    omega
  have hk_le : (frameLt (firstFrame (afterFrame (afterFrame x))) (bitEncode D) ||
      frameCountEq (firstFrame (afterFrame (afterFrame x))) (bitEncode D)) = true ↔
      k ≤ D.length := by
    rw [Bool.or_eq_true, frameLt_decode (bitDecode_bitEncode D),
      frameCountEq_decode (bitDecode_bitEncode D), hk_val, decide_eq_true_eq, decide_eq_true_eq]
    omega
  have hus_len : sameLen (bitEncode us) (zeroOf fBits.tail.tail) = true ↔
      us.length = fBits.length - 2 := by
    rw [zeroOf, sameLen_blocks (blocks_rows us) (undelimitBlocks_replicate_false _)]
    simp only [List.length_map, List.length_replicate, List.length_tail, decide_eq_true_eq]
    omega
  have hham : (!frameLt (afterFrame (afterFrame (afterFrame (afterFrame x))))
      (List.replicate (hammingCount fBits.dropLast cs D Y) false)) = true ↔
      hammingCount fBits.dropLast cs D Y ≤ bound := by
    simp only [Bool.not_eq_true', frameLt, undelimitBlocks_replicate_false, List.length_replicate,
      hb_val, decide_eq_false_iff_not, not_lt]
  have hdy : sameLen (bitEncode D) (bitEncode Y) = true ↔ Y.length = D.length := by
    rw [sameLen_blocks (blocks_rows D) (blocks_rows Y), List.length_map, List.length_map,
      decide_eq_true_eq]
    exact eq_comm
  have hcs_len : frameCountEq (firstFrame (afterFrame (afterFrame x))) (bitEncode cs) = true ↔
      cs.length = k := by
    rw [frameCountEq_decode (bitDecode_bitEncode cs), hk_val, decide_eq_true_eq]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hf_eq, hD_eq, hY_eq, hus_eq,
    hcs_eq, unframeBits_encode, allLenEq_eq, List.all_eq_true, decide_eq_true_eq,
    List.length_dropLast, irredCheckRaw_eq, hammingErrsRaw_eq, Bool.and_eq_true,
    hlen2, hlast_iff, nodup_of_countCheck, hdy, hpos_k, hk_le, hpos_b, hus_len,
    hcs_len, hham, and_assoc]

private theorem sound {x w : Bits} (h : verify (x, w) = true) :
    maximumLikelihoodDecodingOfReedSolomonCodesDec x = true := by
  cases hx : bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) x with
  | none => simp [verify, hx] at h
  | some i =>
    cases hw : bitDecode (α := Certificate) w with
    | none => simp [verify, hw] at h
    | some cert =>
      obtain ⟨h2, hlast, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos, huslen, husrows, hcslen,
        hcsrows, hirred, hham⟩ := (verify_iff hx hw).mp h
      have hf_eq : i.1.dropLast ++ [true] = i.1 := List.dropLast_append_getLast? true hlast
      have hm_pos : 0 < i.1.dropLast.length := by simp; omega
      have hirr_drop : Irreducible (polyOfBits (i.1.dropLast ++ [true])) :=
        irreducible_of_irredCheck hm_pos (by simp [huslen]; omega)
          (by simpa [List.length_dropLast] using husrows) hirred
      have hirr : Irreducible (modulus i) := by
        change Irreducible (polyOfBits i.1)
        rwa [← hf_eq]
      have hwf : WellFormed i :=
        ⟨h2, hlast, hirr, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos⟩
      have hfeas : MaximumLikelihoodDecodingOfReedSolomonCodesFeasible i := by
        refine ⟨hirr, ?_⟩
        have : Fact (Irreducible (modulus i)) := ⟨hirr⟩
        refine ⟨Cslib.CodingTheory.ReedSolomon.encode (points i) (polyOfCoeffs i cert.2), ?_, ?_⟩
        · refine Cslib.CodingTheory.ReedSolomon.encode_mem_code (points i) ?_
          rw [← hcslen]
          exact degree_polyOfCoeffs_lt hirr cert.2
        · rw [← hammingCount_eq_hammingDist h2 hlast hylen hyrows hcsrows]
          exact hham
      simp [maximumLikelihoodDecodingOfReedSolomonCodesDec, hx, hwf, hfeas]

private theorem length_bitEncode_rows_of_eq {rs : Rows} {m : ℕ} (h : ∀ v ∈ rs, v.length = m) :
    (bitEncode rs).length = rs.length * (6 * m + 1) := by
  induction rs with
  | nil =>
    change ([] : Bits).length = _
    simp
  | cons v rs ih =>
    have hv : v.length = m := h v (by simp)
    have hrs : ∀ u ∈ rs, u.length = m := fun u hu => h u (by simp [hu])
    change (delimit (bitEncode v) ++ bitEncode rs).length = _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, hv, ih hrs,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem complete {x : Bits}
    (h : maximumLikelihoodDecodingOfReedSolomonCodesDec x = true) :
    ∃ w : Bits, w.length ≤ (Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
      Polynomial.C 1).eval x.length ∧ verify (x, w) = true := by
  unfold maximumLikelihoodDecodingOfReedSolomonCodesDec at h
  cases hx : bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) x with
  | none => simp [hx] at h
  | some i =>
    simp only [hx, decide_eq_true_eq] at h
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
    refine ⟨bitEncode (us, cs), ?_, (verify_iff hx (bitDecode_bitEncode (us, cs))).mpr
      ⟨h2, hlast, hdrows, hnd, hylen, hyrows, hkpos, hkle, hwpos,
        huslen', husrows', hcslen, hcsrows, hirred, hham⟩⟩
    have hf_len : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    have hD_len : i.2.1.length ≤ x.length := by
      obtain ⟨_, hx1⟩ := decode_pair_fields hx
      exact (decoded_fst_list_length_le hx1).trans (length_afterFrame_le x)
    have hm_le : i.1.length - 1 ≤ x.length := by omega
    have hus_le : us.length ≤ x.length := by omega
    have hcs_le : cs.length ≤ x.length := by omega
    have h1 : (bitEncode us).length ≤ x.length * (6 * x.length + 1) := by
      rw [length_bitEncode_rows_of_eq husrows']
      exact Nat.mul_le_mul hus_le (by omega)
    have h2' : (bitEncode cs).length ≤ x.length * (6 * x.length + 1) := by
      rw [length_bitEncode_rows_of_eq hcsrows]
      exact Nat.mul_le_mul hcs_le (by omega)
    change (delimit (bitEncode us) ++ bitEncode cs).length ≤ _
    simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith

/-! ### Polynomial running time -/

private def dropLastStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some a, b => (some b, [a])

private theorem scan_dropLast_some (a : Bool) :
    ∀ l : Bits, scan dropLastStep (fun _ => []) (some a) l = (a :: l).dropLast
  | [] => rfl
  | b :: l => by simp [scan, dropLastStep, scan_dropLast_some b l]

private theorem scan_dropLast : ∀ l : Bits,
    scan dropLastStep (fun _ => []) none l = l.dropLast
  | [] => rfl
  | a :: l => by simp [scan, dropLastStep, scan_dropLast_some a l]

private theorem polyDropLast : IsPolyTime (List.dropLast : Bits → Bits) := by
  have h := polyScan dropLastStep (fun _ => []) none
  rwa [show scan dropLastStep (fun _ => []) none = List.dropLast from funext scan_dropLast] at h

private theorem scan_getLastD : ∀ (q : Bool) (l : Bits),
    scan (fun (_ : Bool) b => (b, ([] : Bits))) (fun r => [r]) q l = [l.getLastD q]
  | _, [] => rfl
  | _, b :: l => by rw [scan, List.nil_append, scan_getLastD b l, List.getLastD_cons]

private theorem polyGetLastD : IsPolyTime (fun l : Bits => l.getLastD false) := by
  have h := polyHead (polyScan (fun (_ : Bool) b => (b, ([] : Bits))) (fun r => [r]) false)
  convert h using 2 with l
  simp [scan_getLastD]

private theorem scan_zeroOf : ∀ l : Bits,
    scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () l = zeroOf l
  | [] => rfl
  | _ :: l => by simp [scan, zeroOf, List.replicate_succ, scan_zeroOf l]

private theorem polyZeroOf : IsPolyTime zeroOf := by
  have h := polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()
  rwa [show scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () = zeroOf from
    funext scan_zeroOf] at h

private theorem scan_oneOf_false : ∀ l : Bits,
    scan (fun q _ => (false, [q])) (fun _ => []) false l = List.replicate l.length false
  | [] => rfl
  | _ :: l => by simp [scan, List.replicate_succ, scan_oneOf_false l]

private theorem scan_oneOf : ∀ l : Bits,
    scan (fun q _ => (false, [q])) (fun _ => []) true l = oneOf l
  | [] => rfl
  | _ :: l => by simp [scan, oneOf, scan_oneOf_false l]

private theorem polyOneOf : IsPolyTime oneOf := by
  have h := polyScan (fun q _ => (false, [q])) (fun _ => []) true
  rwa [show scan (fun q _ => (false, [q])) (fun _ => []) true = oneOf from funext scan_oneOf] at h

private theorem polyZipXor {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => List.zipWith xor (a s) (b s) :=
  (polyPair ha hb).comp ZipXor.isPolyTime_zipWith_xor

private theorem polyEqBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => eqBits (a s) (b s) := by
  unfold eqBits
  refine polyAll2 ?_ (polyConst []) (ha.comp polyEncode) (hb.comp polyEncode)
  exact combine (fun x y => x == y) (polyHead (polyAfterFrame.comp polyFirstFrame))
    (polyHead (polyAfterFrame.comp polyAfterFrame))

private theorem polySameLen {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => sameLen (a s) (b s) :=
  polyAll2 (polyHead (polyConst [true])) (polyConst []) ha hb

private theorem polyAllLenEq {t r : Bits → Bits} (ht : IsPolyTime t) (hr : IsPolyTime r) :
    IsPolyTime fun s => allLenEq (t s) (r s) :=
  polyAllF (polySameLen polyFirstFrame polyAfterFrame) ht hr

private theorem polyMulXMod {fTail a : Bits → Bits} (hf : IsPolyTime fTail) (ha : IsPolyTime a) :
    IsPolyTime fun s => mulXMod (fTail s) (a s) := by
  have hshift := polyAppend (polyConst [false]) (ha.comp polyDropLast)
  exact polyIte (ha.comp polyIsEmpty) (polyConst [])
    (polyIte (ha.comp polyGetLastD) (polyZipXor hshift hf) hshift)

private theorem polyMulStep : IsPolyTime mulStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hf := hF
  have hb := hA.comp hF
  have hc := (hA.comp hA).comp hF
  have ha := (hA.comp hA).comp hA
  have hstep := polyPack hf (polyPack (hb.comp polyTail)
    (polyPack (polyMulXMod hf hc) (polyIte (polyHead hb) (polyZipXor ha hc) ha)))
  exact polyIte (hb.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩ hstep

private theorem polyPolyMulMod {fTail a b : Bits → Bits} (hf : IsPolyTime fTail)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => polyMulMod (fTail s) (a s) (b s) := by
  have hinit := polyPack hf (polyPack hb (polyPack ha (ha.comp polyZeroOf)))
  have hiter := polyMulStep.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_mulStep s
    omega
  have h := (hinit.comp hiter).comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
  convert h using 2 with s
  exact (polyMulModRaw_eq (fTail s) (a s) (b s)).symm

private theorem polyIrredStep : IsPolyTime irredStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hok := polyHead hF
  have hf := hA.comp hF
  have hr0 := (hA.comp hA).comp hF
  have hcur := ((hA.comp hA).comp hA).comp hF
  have hrem := ((hA.comp hA).comp hA).comp hA
  have hu := (hrem.comp hF).comp (polyBlocks [] (fun b => [b]) (fun _ => []))
  have hnext := polyPolyMulMod hf hcur hcur
  have hg := polyZipXor hnext hr0
  have hprod := polyPolyMulMod hf hu hg
  have hok' := combine Bool.and hok (polyEqBits hprod (hf.comp polyOneOf))
  have hstep := polyPack (hok'.comp polyEncode)
    (polyPack hf (polyPack hr0 (polyPack hnext (hrem.comp hA))))
  exact polyIte (hrem.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩ hstep

private theorem polyIrredCheckRaw {fTail usEnc : Bits → Bits} (hf : IsPolyTime fTail)
    (hus : IsPolyTime usEnc) : IsPolyTime fun s => irredCheckRaw (fTail s) (usEnc s) := by
  have hr0 := polyMulXMod hf (hf.comp polyOneOf)
  have hinit := polyPack (polyConst [true])
    (polyPack hf (polyPack hr0 (polyPack hr0 hus)))
  have hiter := polyIrredStep.iterate 21 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_irredStep s
    omega
  exact (hinit.comp hiter).comp (polyHead polyFirstFrame)

private theorem polyEvalStep : IsPolyTime evalStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hf := hF
  have hx := hA.comp hF
  have hacc := (hA.comp hA).comp hF
  have hrem := (hA.comp hA).comp hA
  have hc := (hrem.comp hF).comp (polyBlocks [] (fun b => [b]) (fun _ => []))
  have hacc' := polyZipXor (polyPolyMulMod hf hacc hx) hc
  have hstep := polyPack hf (polyPack hx (polyPack hacc' (hrem.comp hA)))
  exact polyIte (hrem.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩ hstep

private theorem polyEvalPolyRaw {fTail x csEnc : Bits → Bits} (hf : IsPolyTime fTail)
    (hx : IsPolyTime x) (hcs : IsPolyTime csEnc) :
    IsPolyTime fun s => evalPolyRaw (fTail s) (x s) (csEnc s) := by
  have hinit := polyPack hf (polyPack hx (polyPack (hf.comp polyZeroOf) hcs))
  have hiter := polyEvalStep.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_evalStep s
    omega
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyHamStep : IsPolyTime hamStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hf := hF
  have hcs := hA.comp hF
  have hD := (hA.comp hA).comp hF
  have hY := ((hA.comp hA).comp hA).comp hF
  have herr := ((hA.comp hA).comp hA).comp hA
  have hx := (hD.comp hF).comp hu
  have hy := (hY.comp hF).comp hu
  have hev := polyEvalPolyRaw hf hx hcs
  have herr' := polyIte (polyEqBits hev hy) herr (polyAppend (polyConst [false]) herr)
  have hstep := polyPack hf (polyPack hcs (polyPack (hD.comp hA) (polyPack (hY.comp hA) herr')))
  exact polyIte (combine Bool.or (hD.comp polyIsEmpty) (hY.comp polyIsEmpty))
    ⟨Turing.idComputableInPolyTime _⟩ hstep

private theorem polyHammingErrsRaw {fTail csEnc dEnc yEnc : Bits → Bits} (hf : IsPolyTime fTail)
    (hcs : IsPolyTime csEnc) (hD : IsPolyTime dEnc) (hY : IsPolyTime yEnc) :
    IsPolyTime fun s => hammingErrsRaw (fTail s) (csEnc s) (dEnc s) (yEnc s) := by
  have hinit := polyPack hf (polyPack hcs (polyPack hD (polyPack hY (polyConst []))))
  have hiter := polyHamStep.iterate 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_hamStep s
    omega
  exact (hinit.comp hiter).comp
    (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))

private theorem polyVerify : IsPolyTime verify := by
  have hbits : PolyDecodable Bits := polyDecodable_list polyDecodable_bool
  have hrows : PolyDecodable Rows := polyDecodable_list hbits
  have hinst : PolyDecodable MaximumLikelihoodDecodingOfReedSolomonCodesInstance :=
    polyDecodable_prod hbits (polyDecodable_prod hrows (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hrows polyDecodable_nat)))
  have hcert : PolyDecodable Certificate := polyDecodable_prod hrows hrows
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hfEnc := hx.comp hF
  have hx1 := hx.comp hA
  have hdEnc := hx1.comp hF
  have hx2 := hx1.comp hA
  have hkRaw := hx2.comp hF
  have hx3 := hx2.comp hA
  have hyEnc := hx3.comp hF
  have hwRaw := hx3.comp hA
  have husEnc := hw.comp hF
  have hcsEnc := hw.comp hA
  have hfBits := hfEnc.comp hu
  have hfTail := hfBits.comp polyDropLast
  have hfTailEnc := hfTail.comp polyEncode
  have h1 := combine Bool.and (hinst _ hx) (hcert _ hw)
  have h2 := combine Bool.and h1 (polyNotB ((hfBits.comp polyTail).comp polyIsEmpty))
  have h3 := combine Bool.and h2 (hfBits.comp polyGetLastD)
  have h4 := combine Bool.and h3 (polyAllLenEq hfTailEnc hdEnc)
  have h5 := combine Bool.and h4
    ((polyPair hdEnc (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false))
  have h6 := combine Bool.and h5 (polySameLen hdEnc hyEnc)
  have h7 := combine Bool.and h6 (polyAllLenEq hfTailEnc hyEnc)
  have h8 := combine Bool.and h7 (polyNotB (hkRaw.comp polyIsEmpty))
  have h9 := combine Bool.and h8
    (combine Bool.or (polyFrameLt hkRaw hdEnc) (polyFrameCountEq hkRaw hdEnc))
  have h10 := combine Bool.and h9 (polyNotB (hwRaw.comp polyIsEmpty))
  have h11 := combine Bool.and h10
    (polySameLen husEnc (((hfBits.comp polyTail).comp polyTail).comp polyZeroOf))
  have h12 := combine Bool.and h11 (polyAllLenEq hfTailEnc husEnc)
  have h13 := combine Bool.and h12 (polyFrameCountEq hkRaw hcsEnc)
  have h14 := combine Bool.and h13 (polyAllLenEq hfTailEnc hcsEnc)
  have h15 := combine Bool.and h14 (polyIrredCheckRaw hfTail husEnc)
  have h16 := combine Bool.and h15
    (polyNotB (polyFrameLt hwRaw (polyHammingErrsRaw hfTail hcsEnc hdEnc hyEnc)))
  refine polyFromRaw h16 ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLikelihoodDecodingOfReedSolomonCodes_mem_NP :
    maximumLikelihoodDecodingOfReedSolomonCodesDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 1,
    verify, polyVerify, fun x => ?_⟩
  exact ⟨complete, fun ⟨_, _, h⟩ => sound h⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
