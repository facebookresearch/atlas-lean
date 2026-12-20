/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BallSortPuzzle
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.VerifierSpec
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2

/-!
# Ball sort puzzle belongs to NP

The certificate lists the empty bins actually reserved, the intermediate configurations,
the final configuration and a record of each move. A record splits the board at the two
affected bins. Its two readings, before and after the move, share the untouched bins and
the moved color. This lets two lockstep checks verify an entire walk without iterating a
state update on arbitrary inputs. Binary capacities and empty-bin counts are compared to
list lengths, never expanded to unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.WireSemantics
  (encode_append)
open InternalMacroDataCompressionFixedPointerCost
  (enc_chunks decoded_append all2_iff eqChunks eqChunks_iff polyChunks)

private abbrev Row := List (List ℕ)
private abbrev Parts := Row × Row × Row
private abbrev Move := Parts × (List ℕ × List ℕ) × ℕ × Bool × Bool
private abbrev Cert := Row × Row × List Row × List Move

-- Insert two distinguished bins into the three untouched parts, in board order.
private def lay (p : Parts) (a b : List ℕ) : Row := p.1 ++ a :: (p.2.1 ++ b :: p.2.2)

-- The penultimate field indicates a nonempty destination; the last one says the
-- source comes first. The eventual destination receives precisely one extra ball.
private def dest (m : Move) : List ℕ := if m.2.2.2.1 then m.2.1.2 ++ [m.2.2.1] else []

private def board (after : Bool) (m : Move) : Row :=
  let a := if after then m.2.1.1 else m.2.1.1 ++ [m.2.2.1]
  let b := if after then dest m ++ [m.2.2.1] else dest m
  if m.2.2.2.2 then lay m.1 a b else lay m.1 b a

private theorem sites (p : Parts) (a b a' b' : List ℕ) :
    ∃ i j : Fin (lay p a b).length, i ≠ j ∧ (lay p a b)[i] = a ∧ (lay p a b)[j] = b ∧
      ((lay p a b).set i a').set j b' = lay p a' b' := by
  obtain ⟨l, u, v⟩ := p
  let i := l.length
  let j := l.length + (u.length + 1)
  have hi : i < (lay (l, u, v) a b).length := by simp [lay, i]
  have hj : j < (lay (l, u, v) a b).length := by simp [lay, j]
  refine ⟨⟨i, hi⟩, ⟨j, hj⟩, fun h => ?_, ?_, ?_, ?_⟩
  · have := congrArg Fin.val h
    simp [i, j] at this
  · apply (List.getElem_eq_iff hi).mpr
    simp [lay, i]
  · apply (List.getElem_eq_iff hj).mpr
    simp [lay, j]
  · change ((l ++ a :: (u ++ b :: v)).set i a').set j b' = _
    simp only [i, j, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
      List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.set_cons_succ, lay]

private theorem board_move {m : Move} {h : ℕ} (hl : (dest m).length < h) :
    BallMove h (board false m) (board true m) := by
  have ha : dest m = [] ∨ (dest m).getLast? = some m.2.2.1 := by
    unfold dest
    split
    · exact .inr List.getLast?_concat
    · exact .inl rfl
  simp only [board, Bool.false_eq_true, ↓reduceIte]
  split
  · obtain ⟨i, j, hn, hi, hj, hs⟩ := sites m.1 (m.2.1.1 ++ [m.2.2.1]) (dest m)
      m.2.1.1 (dest m ++ [m.2.2.1])
    exact ⟨i, j, hn, _, _, hi, by rwa [hj], by rwa [hj], by rw [hj, hs]⟩
  · obtain ⟨i, j, hn, hi, hj, hs⟩ := sites m.1 (dest m) (m.2.1.1 ++ [m.2.2.1])
      (dest m ++ [m.2.2.1]) m.2.1.1
    exact ⟨j, i, hn.symm, _, _, hj, by rwa [hi], by rwa [hi], by
      rw [hi, List.set_comm _ _ (Fin.val_ne_of_ne hn.symm), hs]⟩

private theorem split_one {s : Row} {j : ℕ} (hj : j < s.length) (b : List ℕ) :
    ∃ l r, s = l ++ s[j] :: r ∧ s.set j b = l ++ b :: r := by
  refine ⟨s.take j, s.drop (j + 1), ?_, List.set_eq_take_cons_drop _ hj⟩
  rw [← List.set_eq_take_cons_drop _ hj, List.set_getElem_self hj]

private theorem split_two {s : Row} {i j : ℕ} (hi : i < s.length) (hj : j < s.length)
    (hij : i < j) (a b : List ℕ) :
    ∃ p, s = lay p s[i] s[j] ∧ (s.set i a).set j b = lay p a b := by
  induction s generalizing i j with
  | nil => simp at hi
  | cons d s ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain ⟨l, r, he, hs⟩ := split_one (s := s) (j := j) (by simpa using hj) b
        exact ⟨([], l, r), congrArg (d :: ·) he, congrArg (a :: ·) hs⟩
      | succ i =>
        obtain ⟨⟨l, u, v⟩, he, hs⟩ := ih (i := i) (j := j) (by simpa using hi)
          (by simpa using hj) (by omega)
        exact ⟨(d :: l, u, v), congrArg (d :: ·) he, congrArg (d :: ·) hs⟩

private theorem len_cons {α : Type} [BitstringEncoding α] (x : α) (xs : List α) :
    (bitEncode (x :: xs)).length = 2 * (bitEncode x).length + 1 + (bitEncode xs).length := by
  change (delimit (bitEncode x) ++ bitEncode xs).length = _
  rw [List.length_append, length_delimit]

private theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
    (bitEncode (x, y)).length = 2 * (bitEncode x).length + 1 + (bitEncode y).length := by
  change (delimit (bitEncode x) ++ bitEncode y).length = _
  rw [List.length_append, length_delimit]

private theorem len_nil {α : Type} [BitstringEncoding α] : (bitEncode ([] : List α)).length = 0 :=
  rfl

private theorem move_record {h : ℕ} {s t : Row} (hs : BallMove h s t) :
    ∃ m, board false m = s ∧ board true m = t ∧ (dest m).length < h ∧
      (bitEncode m).length ≤ 8 * (bitEncode s).length + 20 := by
  obtain ⟨i, j, hn, c, a, hi, hj, hl, rfl⟩ := hs
  obtain ⟨b, e, hd, he⟩ : ∃ b : List ℕ, ∃ e : Bool,
      s[j] = (if e then b ++ [c] else []) ∧ (e = false → b = []) := by
    rcases hj with hj | hj
    · exact ⟨[], false, hj, fun _ => rfl⟩
    obtain ⟨b, hb⟩ := List.getLast?_eq_some_iff.mp hj
    exact ⟨b, true, hb, by simp⟩
  have hsize (l u v : Row) (d : Bool) :
      (bitEncode (((l, u, v), (a, b), c, e, d) : Move)).length ≤
        8 * (bitEncode (board false ((l, u, v), (a, b), c, e, d))).length + 20 := by
    have hbool (z : Bool) : (bitEncode z).length = 1 := rfl
    cases e <;> cases d <;>
      simp only [board, dest, lay, Bool.false_eq_true, ↓reduceIte, len_pair, hbool,
        encode_append, List.length_append, len_cons, len_nil] <;>
      first | omega | rw [he rfl, len_nil]; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hij | hij
  · obtain ⟨⟨l, u, v⟩, h₁, h₂⟩ := split_two i.isLt j.isLt hij a (s[j] ++ [c])
    change s = lay _ s[i] s[j] at h₁
    rw [hi, hd] at h₁
    rw [hd] at h₂ hl ⊢
    exact ⟨((l, u, v), (a, b), c, e, true), h₁.symm, h₂.symm, hl,
      (h₁.symm ▸ hsize l u v true)⟩
  · obtain ⟨⟨l, u, v⟩, h₁, h₂⟩ := split_two j.isLt i.isLt hij (s[j] ++ [c]) a
    change s = lay _ s[j] s[i] at h₁
    rw [hi, hd] at h₁
    rw [List.set_comm _ _ (Fin.val_ne_of_ne hn)]
    rw [hd] at h₂ hl ⊢
    exact ⟨((l, u, v), (a, b), c, e, false), h₁.symm, h₂.symm, hl,
      (h₁.symm ▸ hsize l u v false)⟩

/-! ### A bounded certificate on decoded data -/

private def Reads (h : ℕ) (after : Bool) (m : Move) (s : Row) : Prop :=
  (dest m).length < h ∧ board after m = s

private def Tracks (h : ℕ) (s t : Row) (p : List Row) (ms : List Move) : Prop :=
  (s = t ∧ p = [] ∧ ms = []) ∨
    (List.Forall₂ (Reads h false) ms (s :: p) ∧ List.Forall₂ (Reads h true) ms (p ++ [t]))

private def Valid (i : BallSortPuzzleInstance) (z : Cert) : Prop :=
  WellFormed i ∧ z.1.length ≤ i.2.1 ∧ (∀ b ∈ z.1, b = []) ∧ Sorted i.1 z.2.1 ∧
    Tracks i.1 (i.2.2 ++ z.1) z.2.1 z.2.2.1 z.2.2.2

private theorem follow {h : ℕ} {s t : Row} {p : List Row} {ms : List Move}
    (hl : List.Forall₂ (Reads h false) ms (s :: p))
    (hr : List.Forall₂ (Reads h true) ms (p ++ [t])) : Relation.ReflTransGen (BallMove h) s t := by
  induction p generalizing s ms with
  | nil =>
    cases hl with
    | cons h₁ _ =>
      cases hr with
      | cons h₂ _ => exact .single (h₁.2 ▸ h₂.2 ▸ board_move h₁.1)
  | cons x p ih =>
    cases hl with
    | cons h₁ hl =>
      cases hr with
      | cons h₂ hr => exact .head (h₁.2 ▸ h₂.2 ▸ board_move h₁.1) (ih hl hr)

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

private theorem sound {i : BallSortPuzzleInstance} {z : Cert} (hz : Valid i z) :
    WellFormed i ∧ BallSortPuzzleFeasible i := by
  obtain ⟨h, k, l⟩ := i
  obtain ⟨e, t, p, ms⟩ := z
  obtain ⟨hw, hk, he, ht, hr⟩ := hz
  have reach : Relation.ReflTransGen (BallMove h) (l ++ e) t := by
    rcases hr with ⟨heq, _, _⟩ | ⟨hl, hr⟩
    · exact heq ▸ Relation.ReflTransGen.refl
    · exact follow hl hr
  let r : Row := List.replicate (k - e.length) []
  have hstart : initial (h, k, l) = (l ++ e) ++ r := by
    have hrep : e = List.replicate e.length [] := List.eq_replicate_iff.mpr ⟨rfl, he⟩
    change e.length ≤ k at hk
    rw [List.append_assoc, show e ++ r = List.replicate k [] by
      calc
        e ++ r = List.replicate e.length [] ++ r := congrArg (· ++ r) hrep
        _ = _ := by rw [show r = List.replicate (k - e.length) [] from rfl,
          ← List.replicate_add, Nat.add_sub_of_le hk]]
    rfl
  refine ⟨hw, t ++ r, ?_, ?_⟩
  · rw [hstart]
    exact Relation.ReflTransGen.lift (· ++ r) (fun _ _ => pad r) _ _ reach
  · intro b hb
    exact (List.mem_append.mp hb).elim (ht b) (fun hb => .inl (List.eq_of_mem_replicate hb))

-- Build the two aligned lists for a nonempty walk. Charge each intermediate row
-- and each record against the same upper bound on one board.
private theorem records {s t : Row} {p : List Row} {h B : ℕ}
    (hc : (s :: (p ++ [t])).IsChain (BallMove h))
    (hb : ∀ x ∈ s :: p, (bitEncode x).length ≤ B) :
    ∃ ms, List.Forall₂ (Reads h false) ms (s :: p) ∧ List.Forall₂ (Reads h true) ms (p ++ [t]) ∧
      2 * (bitEncode p).length + (bitEncode ms).length ≤ (p.length + 1) * (20 * B + 43) := by
  induction p generalizing s with
  | nil =>
    obtain ⟨m, h₁, h₂, hl, hm⟩ := move_record (List.isChain_cons_cons.mp hc).1
    refine ⟨[m], .cons ⟨hl, h₁⟩ .nil, .cons ⟨hl, h₂⟩ .nil, ?_⟩
    have := hb s (by simp)
    simp only [len_nil, len_cons, List.length_nil, zero_add, one_mul]
    omega
  | cons x p ih =>
    obtain ⟨hs, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨m, h₁, h₂, hl, hm⟩ := move_record hs
    obtain ⟨ms, h₃, h₄, hms⟩ := ih hc fun _ hy => hb _ (List.mem_cons_of_mem _ hy)
    refine ⟨m :: ms, .cons ⟨hl, h₁⟩ h₃, .cons ⟨hl, h₂⟩ h₄, ?_⟩
    have hs' := hb s (by simp)
    have hx := hb x (by simp)
    rw [len_cons, len_cons, List.length_cons, Nat.succ_mul (p.length + 1)]
    omega

private theorem len_perm {a b : List ℕ} (hp : a.Perm b) :
    (bitEncode a).length = (bitEncode b).length := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => rw [len_cons, len_cons, ih]
  | swap => simp only [len_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private noncomputable def bound : Polynomial ℕ :=
  let n := (Polynomial.X + 1) ^ 2
  let B := 3 * Polynomial.X + n
  2 * n + 2 * B + 3 + n * (20 * B + 43)

private theorem complete {x : List Bool} {i : BallSortPuzzleInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hs : BallSortPuzzleFeasible i) :
    ∃ z, (bitEncode z).length ≤ bound.eval x.length ∧ Valid i z := by
  obtain ⟨h, k, l⟩ := i
  obtain ⟨j, hj, hj', p, hp, hc, ht, hrows⟩ := exists_short_solution hw hs
  change j ≤ k at hj
  change j ≤ (l.flatten.length + 1) ^ 2 at hj'
  change p.length ≤ (l.flatten.length + 1) ^ 2 at hp
  let n := (x.length + 1) ^ 2
  let B := 3 * x.length + n
  let e : Row := List.replicate j []
  let s := l ++ e
  have he : (bitEncode e).length = j := by
    suffices ∀ m : ℕ, (bitEncode (List.replicate m ([] : List ℕ))).length = m from this j
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, len_cons, len_nil, ih]; omega
  have hi := (decode_pair_fields (decode_pair_fields hx).2).2
  have hraw := (length_afterFrame_le _).trans (length_afterFrame_le x)
  have hlen : l.flatten.length ≤ x.length := by
    rw [List.length_flatten]
    exact (sum_le_of_decode List.length (fun _ _ hd => decoded_list_length_le hd) hi).trans hraw
  have henc := (FlowShopScheduling.Verification.decoded_rows_encode_length_le hi).trans
    (Nat.mul_le_mul_left 3 hraw)
  have hn : (l.flatten.length + 1) ^ 2 ≤ n := Nat.pow_le_pow_left (by omega) _
  have hje := hj'.trans hn
  have hpe := hp.trans hn
  have hb : ∀ y ∈ s :: p, (bitEncode y).length ≤ B := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [show s = l ++ e from rfl, encode_append, List.length_append, he]
      exact Nat.add_le_add henc hje
    · obtain ⟨hyl, hyp⟩ := hrows y hy
      change y.length = l.length + j at hyl
      rw [enc_chunks, len_perm hyp, hyl]
      rw [enc_chunks] at henc
      dsimp only [B]
      omega
  have hbound : bound.eval x.length = 2 * n + 2 * B + 3 + n * (20 * B + 43) := by
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, B, n]
  have haux : ∃ t p ms, Sorted h t ∧ Tracks h s t p ms ∧ (bitEncode t).length ≤ B ∧
      2 * (bitEncode p).length + (bitEncode ms).length ≤ n * (20 * B + 43) := by
    induction p using List.reverseRecOn with
    | nil => exact ⟨s, [], [], ht, .inl ⟨rfl, rfl, rfl⟩, hb s (by simp), by simp [len_nil]⟩
    | append_singleton p t _ =>
      have hbt := hb t (by simp)
      obtain ⟨ms, h₁, h₂, hm⟩ := records (s := s) (t := t) (p := p) (B := B) hc (by
        intro y hy
        exact hb y (by simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto))
      refine ⟨t, p, ms, ?_, .inr ⟨h₁, h₂⟩, hbt, hm.trans (Nat.mul_le_mul_right _ ?_)⟩
      · simpa using ht
      · simpa using hpe
  obtain ⟨t, p', ms, ht', hr, hbt, hm⟩ := haux
  refine ⟨(e, t, p', ms), ?_, hw, by simpa [e] using hj,
    fun _ hb => List.eq_of_mem_replicate hb, ht', hr⟩
  rw [hbound, len_pair, len_pair, len_pair, he]
  omega

/-! ### Checking the raw bitstrings -/

private abbrev Bits := List Bool

private def layRaw (p a b : Bits) : Bits :=
  firstFrame p ++ (delimit a ++ (firstFrame (afterFrame p) ++
    (delimit b ++ afterFrame (afterFrame p))))

private def color (m : Bits) := firstFrame (afterFrame (afterFrame m))
private def flags (m : Bits) := afterFrame (afterFrame (afterFrame m))

private def destRaw (m : Bits) :=
  if (firstFrame (flags m)).headD false then
    afterFrame (firstFrame (afterFrame m)) ++ delimit (color m) else []

private def boardRaw (after : Bool) (m : Bits) : Bits :=
  let rest := firstFrame (firstFrame (afterFrame m))
  let a := if after then rest else rest ++ delimit (color m)
  let b := if after then destRaw m ++ delimit (color m) else destRaw m
  if (afterFrame (flags m)).headD false then layRaw (firstFrame m) a b
  else layRaw (firstFrame m) b a

private def readRaw (after : Bool) (h m s : Bits) :=
  !frameLt h (destRaw m ++ delimit (color m)) && eqChunks (boardRaw after m) s

private def tracksRaw (h s t p ms : Bits) :=
  (eqChunks s t && frameCountEq [] p && frameCountEq [] ms) ||
    (all2 (readRaw false) h ms (delimit s ++ p) && all2 (readRaw true) h ms (p ++ delimit t))

-- Require every pair of colors in the bin to agree. No default color is needed.
private def monoRaw (h b : Bits) :=
  frameCountEq [] b || (frameCountEq h b && allF (fun bin c =>
    allF (fun d e => decide (decodeNat d = decodeNat e)) c bin) b b)

private def raw (x z : Bits) :=
  let h := firstFrame x
  let k := firstFrame (afterFrame x)
  let l := afterFrame (afterFrame x)
  let e := firstFrame z
  let t := firstFrame (afterFrame z)
  let p := firstFrame (afterFrame (afterFrame z))
  let ms := afterFrame (afterFrame (afterFrame z))
  allF frameCountEq h l && !frameLt k e && allF frameCountEq [] e &&
    allF monoRaw h t && tracksRaw h (l ++ e) t p ms

private def verify (w : Bits × Bits) : Bool :=
  (bitDecode (α := BallSortPuzzleInstance) w.1).isSome && (bitDecode (α := Cert) w.2).isSome &&
    raw w.1 w.2

private theorem decoded_cons {α : Type} [BitstringEncoding α] {x y : Bits} {a : α} {l : List α}
    (hx : bitDecode x = some a) (hy : bitDecode y = some l) :
    bitDecode (delimit x ++ y) = some (a :: l) := by
  simp only [decode_list_delimit, hx, hy, Option.bind_some, Option.map_some]

private theorem decoded_single {α : Type} [BitstringEncoding α] {x : Bits} {a : α}
    (hx : bitDecode x = some a) : bitDecode (delimit x) = some [a] := by
  simpa using decoded_cons hx (show bitDecode [] = some ([] : List α) from rfl)

private theorem layRaw_eq {r x y : Bits} {p : Parts} {a b : List ℕ} (hr : bitDecode r = some p)
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (layRaw r x y) = some (lay p a b) := by
  obtain ⟨hl, hu⟩ := decode_pair_fields hr
  obtain ⟨hm, hv⟩ := decode_pair_fields hu
  exact decoded_append hl (decoded_cons hx (decoded_append hm (decoded_cons hy hv)))

private theorem readRaw_iff (after : Bool) {d x y : Bits} {h : ℕ} {m : Move} {s : Row}
    (hd : bitDecode d = some h) (hx : bitDecode x = some m) (hy : bitDecode y = some s) :
    readRaw after d x y = true ↔ Reads h after m s := by
  obtain ⟨hp, hrest⟩ := decode_pair_fields hx
  obtain ⟨hab, hce⟩ := decode_pair_fields hrest
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  obtain ⟨hc, hf⟩ := decode_pair_fields hce
  obtain ⟨he, hi⟩ := decode_pair_fields hf
  have hcolor : bitDecode (delimit (color x)) = some [m.2.2.1] := decoded_single hc
  have hdest : bitDecode (destRaw x) = some (dest m) := by
    simp only [destRaw, flags, bool_eq_of_decode he, List.headD_cons, dest]
    split
    · exact decoded_append hb hcolor
    · rfl
  have hnew := decoded_append hdest hcolor
  have hboard : bitDecode (boardRaw after x) = some (board after m) := by
    simp only [boardRaw, flags, bool_eq_of_decode hi, List.headD_cons, board]
    have hsrc := decoded_append ha hcolor
    cases after <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
    · exact layRaw_eq hp hsrc hdest
    · exact layRaw_eq hp hdest hsrc
    · exact layRaw_eq hp ha hnew
    · exact layRaw_eq hp hnew ha
  simp only [readRaw, Reads, Bool.and_eq_true, frameLt_decode hnew, Option.some.inj hd,
    List.length_append, List.length_singleton, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, eqChunks_iff hboard hy]
  exact Iff.rfl

private theorem tracksRaw_iff {d a b c e : Bits} {h : ℕ} {s t : Row} {p : List Row} {ms : List Move}
    (hd : bitDecode d = some h) (ha : bitDecode a = some s) (hb : bitDecode b = some t)
    (hc : bitDecode c = some p) (he : bitDecode e = some ms) :
    tracksRaw d a b c e = true ↔ Tracks h s t p ms := by
  rw [tracksRaw, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    eqChunks_iff ha hb, frameCountEq_decode hc, frameCountEq_decode he,
    all2_iff he (decoded_cons ha hc) (Reads h false) (fun _ _ _ _ => readRaw_iff false hd),
    all2_iff he (decoded_append hc (decoded_single hb)) (Reads h true)
      (fun _ _ _ _ => readRaw_iff true hd)]
  simp [Tracks, and_assoc, show decodeNat [] = 0 from rfl]

private theorem allF_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} (hx : bitDecode x = some l) (Q : α → Prop)
    (hQ : ∀ a b, bitDecode a = some b → (P c a = true ↔ Q b)) :
    allF P c x = true ↔ ∀ b ∈ l, Q b := by
  classical
  rw [allF_decode (Q := fun b => decide (Q b)) hx (fun a b hb =>
    Bool.eq_iff_iff.mpr ((hQ a b hb).trans decide_eq_true_iff.symm))]
  simp only [List.all_eq_true, decide_eq_true_iff]

private theorem monoRaw_iff {d x : Bits} {h : ℕ} {b : List ℕ} (hd : bitDecode d = some h)
    (hx : bitDecode x = some b) : monoRaw d x = true ↔ b = [] ∨ ∃ c, b = List.replicate h c := by
  unfold monoRaw
  rw [Bool.or_eq_true, Bool.and_eq_true, frameCountEq_decode hx, frameCountEq_decode hx,
    Option.some.inj hd, allF_iff hx (fun c => ∀ e ∈ b, c = e) (fun _ _ hc =>
      allF_iff hx _ (fun _ _ he => by
        simp only [Option.some.inj hc, Option.some.inj he, decide_eq_true_iff]))]
  simp only [show decodeNat [] = 0 from rfl, decide_eq_true_iff, List.length_eq_zero_iff]
  constructor
  · rintro (he | ⟨hl, hm⟩)
    · exact .inl he
    cases b with
    | nil => exact .inl rfl
    | cons c b => exact .inr ⟨c, List.eq_replicate_iff.mpr ⟨hl,
        fun e he => (hm c (by simp) e he).symm⟩⟩
  · rintro (he | ⟨c, rfl⟩)
    · exact .inl he
    exact .inr ⟨List.length_replicate, fun _ ha _ hb =>
      (List.eq_of_mem_replicate ha).trans (List.eq_of_mem_replicate hb).symm⟩

private theorem raw_iff {x z : Bits} {i : BallSortPuzzleInstance} {q : Cert}
    (hx : bitDecode x = some i) (hz : bitDecode z = some q) : raw x z = true ↔ Valid i q := by
  obtain ⟨hh, hkl⟩ := decode_pair_fields hx
  obtain ⟨hk, hl⟩ := decode_pair_fields hkl
  obtain ⟨he, htp⟩ := decode_pair_fields hz
  obtain ⟨ht, hpm⟩ := decode_pair_fields htp
  obtain ⟨hp, hm⟩ := decode_pair_fields hpm
  simp only [raw, Bool.and_eq_true, Bool.not_eq_true', frameLt_decode he,
    Option.some.inj hk, decide_eq_false_iff_not, not_lt,
    allF_iff (P := frameCountEq) (c := firstFrame x) hl (fun b => b.length = i.1) (fun _ _ hb => by
      rw [frameCountEq_decode hb, Option.some.inj hh, decide_eq_true_iff]),
    allF_iff (P := frameCountEq) (c := []) he (fun b => b = []) (fun _ _ hb => by
      rw [frameCountEq_decode hb, decide_eq_true_iff, show decodeNat [] = 0 from rfl,
        List.length_eq_zero_iff]),
    allF_iff ht (fun b => b = [] ∨ ∃ c, b = List.replicate i.1 c) (fun _ _ => monoRaw_iff hh),
    tracksRaw_iff hh (decoded_append hl he) ht hp hm, Valid, WellFormed, Sorted, and_assoc]

/-! ### Polynomial time and NP membership -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyLay {p a b : Bits → Bits} (hp : IsPolyTime p) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun z => layRaw (p z) (a z) (b z) := by
  have hu := hp.comp polyAfterFrame
  exact polyAppend (hp.comp polyFirstFrame) (polyPack ha
    (polyAppend (hu.comp polyFirstFrame) (polyPack hb (hu.comp polyAfterFrame))))

private theorem polyRead (after : Bool) : IsPolyTime fun z => readRaw after (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have hm := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hp := hm.comp polyFirstFrame
  have hu := hm.comp polyAfterFrame
  have hr := hu.comp polyFirstFrame
  have hv := hu.comp polyAfterFrame
  have hc := (hv.comp polyFirstFrame).comp polyDelimit
  have hf := hv.comp polyAfterFrame
  have hdir := polyHead (hf.comp polyAfterFrame)
  have ha := hr.comp polyFirstFrame
  have hb := polyIte (polyHead (hf.comp polyFirstFrame))
    (polyAppend (hr.comp polyAfterFrame) hc) (polyConst [])
  have hb' := polyAppend hb hc
  have hlen := polyNotB (polyFrameLt polyFirstFrame hb')
  have hboard : IsPolyTime fun z => boardRaw after (firstFrame (afterFrame z)) := by
    cases after with
    | false =>
      have ha' := polyAppend ha hc
      exact polyIte hdir (polyLay hp ha' hb) (polyLay hp hb ha')
    | true => exact polyIte hdir (polyLay hp ha hb') (polyLay hp hb' ha)
  exact combine Bool.and hlen (polyChunks hboard hs)

private theorem polyTracks {h s t p ms : Bits → Bits} (hh : IsPolyTime h) (hs : IsPolyTime s)
    (ht : IsPolyTime t) (hp : IsPolyTime p) (hm : IsPolyTime ms) :
    IsPolyTime fun z => tracksRaw (h z) (s z) (t z) (p z) (ms z) := by
  have he := polyConst []
  have hn := combine Bool.and (combine Bool.and (polyChunks hs ht) (polyFrameCountEq he hp))
    (polyFrameCountEq he hm)
  have hl := polyAll2 (P := readRaw false) (polyRead false) hh hm (polyPack hs hp)
  have hr := polyAll2 (P := readRaw true) (polyRead true) hh hm
    (polyAppend hp (ht.comp polyDelimit))
  exact combine Bool.or hn (combine Bool.and hl hr)

private theorem polyMono : IsPolyTime fun z => monoRaw (firstFrame z) (afterFrame z) := by
  have inner := polyAllF (P := fun d e => decide (decodeNat d = decodeNat e))
    (polyNatEq polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame
  have outer := polyAllF (P := fun b c =>
    allF (fun d e => decide (decodeNat d = decodeNat e)) c b) inner polyAfterFrame polyAfterFrame
  exact combine Bool.or (polyFrameCountEq (polyConst []) polyAfterFrame)
    (combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame) outer)

private theorem polyRaw {x z : Bits → Bits} (hx : IsPolyTime x) (hz : IsPolyTime z) :
    IsPolyTime fun w => raw (x w) (z w) := by
  have hh := hx.comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hl := (hx.comp polyAfterFrame).comp polyAfterFrame
  have he := hz.comp polyFirstFrame
  have ht := (hz.comp polyAfterFrame).comp polyFirstFrame
  have hrest := (hz.comp polyAfterFrame).comp polyAfterFrame
  have hcount := polyFrameCountEq polyFirstFrame polyAfterFrame
  have hw := polyAllF (P := frameCountEq) hcount hh hl
  have hbudget := polyNotB (polyFrameLt hk he)
  have hempty := polyAllF (P := frameCountEq) hcount (polyConst []) he
  have hsorted := polyAllF (P := monoRaw) polyMono hh ht
  have hwalk := polyTracks hh (polyAppend hl he) ht (hrest.comp polyFirstFrame)
    (hrest.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hw hbudget)
    hempty) hsorted) hwalk

private theorem polyVerify : IsPolyTime verify := by
  have bin := polyDecodable_list polyDecodable_nat
  have row := polyDecodable_list bin
  have inst : PolyDecodable BallSortPuzzleInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat row)
  have move : PolyDecodable Move := polyDecodable_prod
    (polyDecodable_prod row (polyDecodable_prod row row))
    (polyDecodable_prod (polyDecodable_prod bin bin) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_bool polyDecodable_bool)))
  have cert : PolyDecodable Cert := polyDecodable_prod row (polyDecodable_prod row
    (polyDecodable_prod (polyDecodable_list row) (polyDecodable_list move)))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unpack
  have hz := polyAfterFrame.comp unpack
  have ok := combine Bool.and (inst _ hx) (cert _ hz)
  apply polyFromRaw (combine Bool.and ok (polyRaw hx hz))
  rintro ⟨x, z⟩
  simp only [Function.comp_apply, show bitEncode (x, z) = delimit (bitEncode x) ++ bitEncode z
    from rfl, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode, verify]

/-- **BALL SORT PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ballSortPuzzle_mem_NP : ballSortPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BallSortPuzzleInstance) x with
  | none => simp [ballSortPuzzleDec, verify, hx]
  | some i =>
    simp only [ballSortPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨q, hq, hv⟩ := complete hx hw hs
      refine ⟨bitEncode q, hq, ?_⟩
      have hr := (raw_iff hx (bitDecode_bitEncode q)).mpr hv
      simp [verify, hx, hr]
    · rintro ⟨z, _, hz⟩
      cases hd : bitDecode (α := Cert) z with
      | none => simp [verify, hd] at hz
      | some q =>
        have hr : raw x z = true := by simpa [verify, hx, hd] using hz
        exact sound ((raw_iff hx hd).mp hr)

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
