/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MagnetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAGNETS belongs to NP

The certificate is a table of signs, written as numbers. The verifier works on the decoded instance
and the decoded table. It checks that the numbers of row clues and column clues are the height and
the width. Every loop runs over the dominoes or over the positions of these two lists of clues, so
no loop runs to a binary bound. The dominoes cover each square exactly once when they have as many
ends as there are squares and every square is one of these ends.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Pos := ℕ × ℕ

/-! ### Signs as numbers -/

-- The entry of a certificate that stands for a sign.
private def code : SignType → ℕ
  | .pos => 1
  | .neg => 2
  | .zero => 0

-- The sign that an entry stands for. Every number other than `1` and `2` stands for `0`.
private def signOf (n : ℕ) : SignType := if n = 1 then 1 else if n = 2 then -1 else 0

private theorem signOf_code (s : SignType) : signOf (code s) = s := by cases s <;> rfl

private instance signEncoding : BitstringEncoding SignType where
  encode s := bitEncode (code s)
  decode x := (bitDecode x).map signOf
  decode_encode s := by rw [bitDecode_bitEncode, Option.map_some, signOf_code]

/-! ### The verifier -/

-- The sign of the square `p` in the table `T`. A missing entry reads as `0`.
private def sign (T : List (List ℕ)) (p : Pos) : SignType := signOf ((T.getD p.1 []).getD p.2 0)

-- Whether the squares `p` and `q` are horizontally or vertically adjacent.
private def adj (p q : Pos) : Bool :=
  decide (p.1 + 1 = q.1 ∧ p.2 = q.2) || decide (q.1 + 1 = p.1 ∧ p.2 = q.2) ||
    decide (p.1 = q.1 ∧ p.2 + 1 = q.2) || decide (p.1 = q.1 ∧ q.2 + 1 = p.2)

-- The squares of a rectangle with one row for each entry of `R` and one column for each entry of
-- `C`.
private def squares (R C : List Pos) : List Pos :=
  (List.range R.length).flatMap fun r => (List.range C.length).map fun c => (r, c)

-- Whether the line `l` of signs has `u.1` entries `1` and `u.2` entries `-1`.
private def clue (l : List SignType) (u : Pos) : Bool :=
  decide ((l.filter fun s => decide (s = 1)).length = u.1 ∧
    (l.filter fun s => decide (s = -1)).length = u.2)

private def check : MagnetsInstance × List (List ℕ) → Bool
  | ((w, h, D, R, C), T) =>
    decide (R.length = h ∧ C.length = w) &&
    (decide ((D.flatMap fun d => [d.1, d.2]).length = (squares R C).length) &&
      (squares R C).all fun p => decide (p ∈ D.flatMap fun d => [d.1, d.2])) &&
    (D.all fun d => adj d.1 d.2 &&
      decide ((sign T d.1, sign T d.2) ∈ [((0 : SignType), (0 : SignType)), (1, -1), (-1, 1)])) &&
    ((squares R C).all fun p => (squares R C).all fun q =>
      !adj p q || (decide (sign T p = 0 ∧ sign T q = 0) || !decide (sign T p = sign T q))) &&
    ((List.range R.length).all fun r =>
      clue ((List.range C.length).map fun c => sign T (r, c)) (R.getD r (0, 0))) &&
    (List.range C.length).all fun c =>
      clue ((List.range R.length).map fun r => sign T (r, c)) (C.getD c (0, 0))

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [squares, clue, adj, sign, signOf]
  fun_prop

/-! ### Soundness and completeness -/

private abbrev Cell (i : MagnetsInstance) := Fin i.2.1 × Fin i.1

-- The three rules of the puzzle for an assignment `v` of signs to the squares.
private def Solves (i : MagnetsInstance) (v : Cell i → SignType) : Prop :=
  (∀ d ∈ i.2.2.1, ∀ a b : Cell i, toNatPair a = d.1 → toNatPair b = d.2 →
    (v a : ℤ) + (v b : ℤ) = 0) ∧
  (∀ a b, (Grid i).Adj a b → (v a = 0 ∧ v b = 0) ∨ v a ≠ v b) ∧
  (∀ r, (Finset.univ.filter fun c => v (r, c) = 1).card = (i.2.2.2.1.getD r (0, 0)).1 ∧
    (Finset.univ.filter fun c => v (r, c) = -1).card = (i.2.2.2.1.getD r (0, 0)).2) ∧
  ∀ c, (Finset.univ.filter fun r => v (r, c) = 1).card = (i.2.2.2.2.getD c (0, 0)).1 ∧
    (Finset.univ.filter fun r => v (r, c) = -1).card = (i.2.2.2.2.getD c (0, 0)).2

private theorem adj_iff {h w : ℕ} (a b : Fin h × Fin w) : adj (toNatPair a) (toNatPair b) = true ↔
    (SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w).Adj a b := by
  simp only [adj, Bool.or_eq_true, decide_eq_true_eq]
  simp only [toNatPair, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  omega

private theorem clue_iff {n : ℕ} (f : ℕ → SignType) (u : Pos) :
    clue ((List.range n).map f) u = true ↔
      (Finset.univ.filter fun k : Fin n => f k = 1).card = u.1 ∧
        (Finset.univ.filter fun k : Fin n => f k = -1).card = u.2 := by
  have h (z : SignType) : (((List.range n).map f).filter fun s => decide (s = z)).length =
      (Finset.univ.filter fun k : Fin n => f k = z).card := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.filter_map, List.length_map]
    rfl
  simp only [clue, decide_eq_true_eq, h]

private theorem mem_squares {R C : List Pos} {p : Pos} :
    p ∈ squares R C ↔ ∃ a : Fin R.length × Fin C.length, toNatPair a = p := by
  obtain ⟨r, c⟩ := p
  simp [squares, toNatPair, Prod.ext_iff, Fin.exists_iff]

private theorem check_iff (i : MagnetsInstance) (T : List (List ℕ)) :
    check (i, T) = true ↔ WellFormed i ∧ Solves i fun a => sign T (toNatPair a) := by
  obtain ⟨w, h, D, R, C⟩ := i
  by_cases hl : R.length = h ∧ C.length = w
  swap
  · simp only [check, hl, WellFormed, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    tauto
  obtain ⟨rfl, rfl⟩ := hl
  have hz (s t : SignType) :
      (s, t) ∈ [((0 : SignType), (0 : SignType)), (1, -1), (-1, 1)] ↔ (s : ℤ) + (t : ℤ) = 0 := by
    revert s t; decide
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_self, true_and, hz,
    List.mem_range, clue_iff, WellFormed, Solves, Grid, mem_squares, forall_exists_index,
    forall_apply_eq_imp_iff, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, adj_iff,
    ← imp_iff_not_or, Fin.forall_iff (n := R.length), Fin.forall_iff (n := C.length)]
  constructor
  · rintro ⟨⟨⟨⟨⟨he, hs⟩, hd⟩, hn⟩, hr⟩, hc⟩
    have hp : (D.flatMap fun d => [d.1, d.2]).Perm (squares R C) :=
      ((List.subperm_of_subset (List.nodup_range.product List.nodup_range) fun p h => by
        obtain ⟨a, rfl⟩ := mem_squares.1 h
        exact hs a).perm_of_length_le he.le).symm
    refine ⟨⟨fun d hd' => ?_, hp⟩, fun d hd' a b ha hb => ?_, hn, hr, hc⟩
    · obtain ⟨a, ha⟩ := mem_squares.1 (hp.subset (List.mem_flatMap.2 ⟨d, hd', by simp⟩) : d.1 ∈ _)
      obtain ⟨b, hb⟩ := mem_squares.1 (hp.subset (List.mem_flatMap.2 ⟨d, hd', by simp⟩) : d.2 ∈ _)
      exact ⟨a, b, ha, hb, (adj_iff a b).1 (ha ▸ hb ▸ (hd d hd').1)⟩
    · rw [ha, hb]
      exact (hd d hd').2
  · rintro ⟨⟨hg, hp⟩, hs, hn, hr, hc⟩
    refine ⟨⟨⟨⟨⟨hp.length_eq, fun a => hp.mem_iff.2 (mem_squares.2 ⟨a, rfl⟩)⟩, fun d hd => ?_⟩,
      hn⟩, hr⟩, hc⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hg d hd
    have := hs d hd a b ha hb
    rw [← ha, ← hb]
    exact ⟨(adj_iff a b).2 hab, this⟩

-- The certificate for a solution `v`.
private def table {i : MagnetsInstance} (v : Cell i → SignType) : List (List ℕ) :=
  List.ofFn fun r => List.ofFn fun c => code (v (r, c))

private theorem sign_table {i : MagnetsInstance} (v : Cell i → SignType) (a : Cell i) :
    sign (table v) (toNatPair a) = v a := by
  simp [sign, table, toNatPair, List.getD_eq_getElem?_getD, signOf_code]

-- For a well-formed instance with an encoding of length `n`, the table of any assignment `v` has an
-- encoding of length at most `n * (10 * n + 1)`.
private theorem length_table {i : MagnetsInstance} (hi : WellFormed i) (v : Cell i → SignType) :
    (bitEncode (table v)).length ≤ (bitEncode i).length * (10 * (bitEncode i).length + 1) := by
  have hR := hi.1 ▸ PolyRaw.length_le_encode_list i.2.2.2.1
  have hC := hi.2.1 ▸ PolyRaw.length_le_encode_list i.2.2.2.2
  have hT := PolyRaw.length_encode_list_le (table v) (i.1 * (2 * 2 + 1)) (by
    intro l hl
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hl
    refine (PolyRaw.length_encode_list_le _ 2 ?_).trans (by simp)
    intro n hn
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hn
    cases v (r, c) <;> decide)
  simp only [table, List.length_ofFn] at hT
  simp only [PolyRaw.length_encode_prod]
  refine hT.trans (Nat.mul_le_mul ?_ ?_) <;> omega

/-- **MAGNETS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem magnets_mem_NP :
    magnetsDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Pos := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd : PolyDecodable Pos := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MagnetsFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc hc))
      (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_list hc)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd hd))
      (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list hd)))))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (fun x => ?_) polyRaw_check
    (fun i T h => ?_) (.X * (10 * .X + 1)) fun i ⟨hi, v, hv⟩ => ⟨table v, ?_, ?_⟩
  · unfold magnetsDec
    split <;> simp_all
  · exact ⟨((check_iff i T).1 h).1, _, ((check_iff i T).1 h).2⟩
  · rw [check_iff]
    simp only [sign_table]
    exact ⟨hi, hv⟩
  · simpa using length_table hi v

end MetaMathlibExt.Complexity.NPComplete.Magnets
