/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BallSortPuzzle
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Chain

/-!
# Ball sort puzzle belongs to NP

The certificate lists the empty bins actually reserved and the configurations after each
move. The verifier is a Boolean check on the decoded instance and certificate. It tests that
every given bin is full, that no more bins are reserved than the instance has and that they
are empty, that one ball move leads from each configuration to the next, and that the final
configuration is sorted. For each move it tries every two bins and every color in the first.
The binary number of empty bins is compared with a list length, never expanded to unary.

By `exists_short_solution`, a well-formed, solvable puzzle has an accepted certificate of
encoded length polynomial in that of the instance, and `mem_NP_of_polyRaw` gives membership
in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_list polyDecodable_nat polyDecodable_prod)

private abbrev Row := List (List ℕ)
private abbrev Cert := Row × List Row

/-! ### The verifier on decoded data -/

-- The test that the top ball of `b` has color `c`.
private def topCheck (b : List ℕ) (c : ℕ) : Bool := decide (b = b.take (b.length - 1) ++ [c])

-- The test that some ball move with capacity `h` turns `s` into `t`: a ball of color `c` goes from
-- the bin `a.1` at position `a.2` to the bin `b.1` at position `b.2`.
private def moveCheck (h : ℕ) (s t : Row) : Bool :=
  s.zipIdx.any fun a => s.zipIdx.any fun b => a.1.any fun c =>
    !decide (a.2 = b.2) && topCheck a.1 c && (b.1.isEmpty || topCheck b.1 c) &&
      decide (b.1.length < h) && decide (t = s.zipIdx.map fun d =>
        if d.2 = b.2 then b.1 ++ [c] else if d.2 = a.2 then a.1.take (a.1.length - 1) else d.1)

-- The configurations of a certificate, starting with the full bins and the reserved empty bins.
private def boards (i : BallSortPuzzleInstance) (z : Cert) : List Row := (i.2.2 ++ z.1) :: z.2

-- The check of a certificate `w.2` for the instance `w.1`.
private def verify (w : BallSortPuzzleInstance × Cert) : Bool :=
  w.1.2.2.all (fun b => decide (b.length = w.1.1)) && !decide (w.1.2.1 < w.2.1.length) &&
    w.2.1.all (fun b => b.isEmpty) &&
    (List.range w.2.2.length).all (fun k =>
      moveCheck w.1.1 ((boards w.1 w.2).getD k []) (w.2.2.getD k [])) &&
    ((boards w.1 w.2).getD w.2.2.length []).all fun b =>
      b.isEmpty || decide (b.length = w.1.1) && b.all fun c => decide (c = b.headD 0)

private theorem polyRaw_verify : PolyRaw verify := by
  unfold verify boards moveCheck topCheck
  fun_prop

/-! ### What the verifier accepts -/

private theorem topCheck_iff {b : List ℕ} {c : ℕ} :
    topCheck b c = true ↔ b.getLast? = some c := by
  rw [topCheck, decide_eq_true_eq, List.getLast?_eq_some_iff]
  exact ⟨fun h => ⟨_, h⟩, by rintro ⟨r, rfl⟩; simp⟩

private theorem set_set (s : Row) (i j : ℕ) (a b : List ℕ) : (s.set i a).set j b =
    s.zipIdx.map fun d => if d.2 = j then b else if d.2 = i then a else d.1 :=
  List.ext_getElem (by simp) fun n _ _ => by simp [List.getElem_set, eq_comm]

private theorem moveCheck_iff {h : ℕ} {s t : Row} : moveCheck h s t = true ↔ BallMove h s t := by
  simp only [moveCheck, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.isEmpty_iff, topCheck_iff, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, ← set_set]
  constructor
  · rintro ⟨a, i, ⟨hi, ha⟩, b, j, ⟨hj, hbj⟩, c, -, ⟨⟨⟨hn, hc⟩, hb⟩, hl⟩, ht⟩
    rw [← hbj] at hb hl ht
    obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp hc
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, by simpa using hn, c, r, ha, hb, hl, by simpa using ht⟩
  · rintro ⟨i, j, hn, c, r, hi, hb, hl, ht⟩
    exact ⟨r ++ [c], i, ⟨i.isLt, hi⟩, _, j, ⟨j.isLt, rfl⟩, c, by simp,
      ⟨⟨⟨Fin.val_ne_of_ne hn, by simp⟩, hb⟩, hl⟩, by simpa using ht⟩

private theorem verify_iff {i : BallSortPuzzleInstance} {e : Row} {p : List Row} :
    verify (i, e, p) = true ↔ WellFormed i ∧ e.length ≤ i.2.1 ∧ (∀ b ∈ e, b = []) ∧
      ((i.2.2 ++ e) :: p).IsChain (BallMove i.1) ∧
        Sorted i.1 (((i.2.2 ++ e) :: p).getLast (List.cons_ne_nil _ _)) := by
  have hmono (b : List ℕ) : (b = [] ∨ b.length = i.1 ∧ ∀ c ∈ b, c = b.headD 0) ↔
      b = [] ∨ ∃ c, b = List.replicate i.1 c := by
    simp only [List.eq_replicate_iff]
    refine or_congr_right' fun hb => ⟨fun h => ⟨_, h⟩, fun ⟨c, hl, h⟩ => ⟨hl, fun d hd => ?_⟩⟩
    cases b with
    | nil => exact absurd rfl hb
    | cons a b => exact (h d hd).trans (h a (by simp)).symm
  simp only [verify, boards, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.isEmpty_iff, not_lt, moveCheck_iff, hmono,
    List.mem_range, List.isChain_iff_getElem, List.getLast_eq_getElem, List.length_cons,
    Nat.add_lt_add_iff_right, List.getElem_cons_succ, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_congr' fun k => forall_congr' fun hk => ?_) ?_)))
  · rw [List.getD_eq_getElem _ _ (hk.trans (Nat.lt_succ_self _)), List.getD_eq_getElem _ _ hk]
  · rw [List.getD_eq_getElem _ _ (Nat.lt_succ_self _)]
    rfl

private theorem pad {h : ℕ} (r : Row) {s t : Row} (hm : BallMove h s t) :
    BallMove h (s ++ r) (t ++ r) := by
  obtain ⟨i, j, hn, c, a, hi, hj, hl, rfl⟩ := hm
  let extend (k : Fin s.length) : Fin (s ++ r).length :=
    ⟨k, by rw [List.length_append]; exact k.isLt.trans_le (Nat.le_add_right _ _)⟩
  have he (k : Fin s.length) : (s ++ r)[extend k] = s[k] := List.getElem_append_left k.isLt
  refine ⟨extend i, extend j, fun h => hn (Fin.ext (congrArg (fun t => t.val) h :
    (extend i).val = (extend j).val)), c, a, (he i).trans hi, ?_, ?_, ?_⟩
  · rwa [he]
  · rwa [he]
  · rw [he, List.set_append_left _ _ i.isLt, List.set_append_left _ _ (by simp [extend])]

private theorem sound {i : BallSortPuzzleInstance} {z : Cert} (hz : verify (i, z) = true) :
    WellFormed i ∧ BallSortPuzzleFeasible i := by
  obtain ⟨h, k, l⟩ := i
  obtain ⟨e, p⟩ := z
  obtain ⟨hw, hk, he, hc, hs⟩ := verify_iff.mp hz
  obtain ⟨n, rfl⟩ : ∃ n, e = List.replicate n [] := ⟨_, List.eq_replicate_iff.mpr ⟨rfl, he⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨hw, _ ++ List.replicate m [], ?_, fun b hb => (List.mem_append.mp hb).elim (hs b)
    fun hb => .inl (List.eq_of_mem_replicate hb)⟩
  rw [show initial _ = (l ++ List.replicate n []) ++ List.replicate m [] by
    simp [initial]]
  exact (List.relationReflTransGen_of_exists_isChain_cons p hc rfl).lift
    (· ++ List.replicate m []) fun _ _ => pad _

/-! ### The certificate of a solvable puzzle -/

private theorem length_encode_row (s : Row) :
    (bitEncode s).length = 2 * (bitEncode s.flatten).length + s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [PolyTimeKit.length_bitEncode_cons, List.flatten_cons, PolyRaw.encode_append,
      List.length_append, List.length_cons, ih]
    omega

private theorem length_encode_perm {a b : List ℕ} (h : a.Perm b) :
    (bitEncode a).length = (bitEncode b).length :=
  ((h.map bitEncode).map delimit).flatten.length_eq

-- By `complete`, a well-formed, solvable puzzle has an accepted certificate of encoded length at
-- most this polynomial in the encoded length of the instance.
private noncomputable def bound : Polynomial ℕ :=
  let n := (Polynomial.X + 1) ^ 2
  2 * n + 1 + n * (2 * (Polynomial.X + n) + 1)

private theorem complete {i : BallSortPuzzleInstance} (hw : WellFormed i)
    (hs : BallSortPuzzleFeasible i) :
    ∃ z, verify (i, z) = true ∧ (bitEncode z).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨j, hj, hj', p, hp, hc, ht, hrows⟩ := exists_short_solution hw hs
  refine ⟨(List.replicate j [], p), verify_iff.mpr ⟨hw, by simpa using hj,
    fun _ hb => List.eq_of_mem_replicate hb, hc, ht⟩, ?_⟩
  obtain ⟨h, k, l⟩ := i
  have hx := PolyTimeKit.length_bitEncode_prod (h, k, l)
  have hx' := PolyTimeKit.length_bitEncode_prod (k, l)
  have hl := length_encode_row l
  have hl' := PolyRaw.length_le_encode_list l.flatten
  have he := length_encode_row (List.replicate j [])
  simp only [List.flatten_replicate_nil, List.length_replicate, PolyRaw.encode_nil,
    List.length_nil] at hx hx' he hj' hp hrows
  have hn := Nat.pow_le_pow_left (show l.flatten.length + 1 ≤ (bitEncode (h, k, l)).length + 1 by
    omega) 2
  have hb := PolyTimeKit.length_bitEncode_list_le (l := p)
    (m := (bitEncode (h, k, l)).length + ((bitEncode (h, k, l)).length + 1) ^ 2) fun v hv => by
      have hv' := length_encode_row v
      rw [(hrows v hv).1, length_encode_perm (hrows v hv).2] at hv'
      omega
  have hb' := hb.trans (Nat.mul_le_mul_right _ (hp.trans hn))
  simp only [bound, PolyTimeKit.length_bitEncode_prod (List.replicate j [], p),
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-! ### NP membership -/

/-- **BALL SORT PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ballSortPuzzle_mem_NP : ballSortPuzzleDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hr := polyCanonical_list (polyCanonical_list hn)
  have dr := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod hn (polyCanonical_prod hn hr))
    (polyDecodable_prod dn (polyDecodable_prod dn dr))
    (polyCanonical_prod hr (polyCanonical_list hr)) (polyDecodable_prod dr (polyDecodable_list dr))
    (P := fun i => WellFormed i ∧ BallSortPuzzleFeasible i) (fun x => ?_) polyRaw_verify
    (fun _ _ => sound) bound fun _ h => complete h.1 h.2
  cases h : bitDecode (α := BallSortPuzzleInstance) x <;> simp [ballSortPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
