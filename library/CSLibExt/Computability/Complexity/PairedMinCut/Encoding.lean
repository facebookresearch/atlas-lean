/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.Walk

/-!
# Canonical encoding of the reverse paired-cut gadget walk

The physical walk reads pairs in reverse and prepends a gadget for every true bit. Starting
from the original vertex count plus the number of true bits assigns the auxiliary indices in
the original filtered edge order. The resulting stream is the ordinary weighted-edge encoding.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Encoding

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BitstringEncoding

/-- The four weighted edges of the conflict gadget at auxiliary index `c`. -/
def fourEdges (n M P c : ℕ) (e : ℕ × ℕ) : List WeightedEdge :=
  [(((n, true), (c, true)), P), (((e.1, true), (e.2, false)), M),
    (((e.1, true), (c, true)), M), (((e.2, true), (c, true)), M)]

/-- Gadgets of consecutive edges at consecutive auxiliary indices starting at `c`. -/
def gadgets (n M P : ℕ) : ℕ → List (ℕ × ℕ) → List WeightedEdge
  | _, [] => []
  | c, e :: es => fourEdges n M P c e ++ gadgets n M P (c + 1) es

private def gstep (n M P : ℕ) (s : ℕ × List Bool) (e : ℕ × ℕ) : ℕ × List Bool :=
  (s.1 - 1, Row.block n M P e.1 e.2 (s.1 - 1) ++ s.2)

private theorem bitEncode_nil {α : Type} [MetaMathlibExt.BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem bitEncode_cons {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem bitEncode_append {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (l₁ l₂ : List α) : bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, bitEncode_cons, bitEncode_cons, ih, List.append_assoc]

/-- A row's four list frames are exactly the encoded four-edge gadget. -/
theorem block_eq (n M P u v c : ℕ) :
    Row.block n M P u v c = bitEncode (fourEdges n M P c (u, v)) := by
  simp only [Row.block, fourEdges, bitEncode_cons, bitEncode_nil, List.append_nil,
    List.append_assoc]

/-- Consecutive gadget indices agree with the ordinary indexed edge-list construction. -/
theorem gadgets_eq_zipIdx (n M P b : ℕ) (es : List (ℕ × ℕ)) (s : ℕ) :
    gadgets n M P (b + s) es =
      (es.zipIdx s).flatMap fun t => fourEdges n M P (b + t.2) t.1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, ← ih (s + 1)]
    rfl

private theorem markedEdges_nil (w : List Bool) : markedEdges [] w = [] := rfl

private theorem markedEdges_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (b : Bool) (w : List Bool) :
    markedEdges (e :: es) (b :: w) = if b then e :: markedEdges es w else markedEdges es w := by
  cases b <;> rfl

private theorem markedEdges_append {ps qs : List (ℕ × ℕ)} {xs ys : List Bool}
    (h : ps.length = xs.length) :
    markedEdges (ps ++ qs) (xs ++ ys) = markedEdges ps xs ++ markedEdges qs ys := by
  simp only [markedEdges, List.zip_append h, List.filterMap_append]

private theorem markedEdges_reverse : ∀ {ps : List (ℕ × ℕ)} {xs : List Bool},
    ps.length = xs.length → markedEdges ps.reverse xs.reverse = (markedEdges ps xs).reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, b :: xs, h => by
    have ht : ps.length = xs.length := by simpa using h
    rw [List.reverse_cons, List.reverse_cons, markedEdges_append (by simpa using ht),
      markedEdges_reverse ht]
    cases b <;> simp [markedEdges_cons, markedEdges_nil]

private theorem length_markedEdges : ∀ {ps : List (ℕ × ℕ)} {xs : List Bool},
    ps.length = xs.length → (markedEdges ps xs).length = xs.count true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, b :: xs, h => by
    have ht : ps.length = xs.length := by simpa using h
    rw [markedEdges_cons]
    cases b <;> simp [length_markedEdges ht]

private theorem row_eq_foldl (n M P i : ℕ) (j c : ℕ) (xs out : List Bool) :
    Row.row n M P i j c xs out =
      (markedEdges ((List.range' j xs.length).map (i, ·)) xs).foldl (gstep n M P) (c, out) := by
  induction xs generalizing j c out with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, List.range'_succ, List.map_cons, markedEdges_cons]
    cases b with
    | false => exact ih (j + 1) c out
    | true => exact ih (j + 1) (c - 1) (Row.block n M P i j (c - 1) ++ out)

private theorem emitPrefix_eq_foldl (n M P i : ℕ) : ∀ (bits : List Bool) (c : ℕ)
    (out : List Bool), bits.length = (CliqueWalk.revPairsPrefix n i).length →
    Walk.emitPrefix n M P i bits c out =
      (markedEdges (CliqueWalk.revPairsPrefix n i) bits).foldl (gstep n M P) (c, out) := by
  induction i with
  | zero => intro bits c out _; rfl
  | succ i ih =>
    intro bits c out h
    have hlen : bits.length = (n - (i + 1)) + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix] using h
    have htake : (bits.take (n - (i + 1))).length = n - (i + 1) := by
      simp [Nat.min_eq_left (by omega : n - (i + 1) ≤ bits.length)]
    have hdrop : (bits.drop (n - (i + 1))).length = (CliqueWalk.revPairsPrefix n i).length := by
      simp [hlen]
    have hrow : ((List.range' (i + 1) (n - (i + 1))).map (i, ·)).length =
        (bits.take (n - (i + 1))).length := by simp [htake]
    change Walk.emitPrefix n M P i (bits.drop (n - (i + 1)))
        (Row.row n M P i (i + 1) c (bits.take (n - (i + 1))) out).1
        (Row.row n M P i (i + 1) c (bits.take (n - (i + 1))) out).2 = _
    rw [ih _ _ _ hdrop, row_eq_foldl, htake, Prod.mk.eta]
    rw [show CliqueWalk.revPairsPrefix n (i + 1) =
        (List.range' (i + 1) (n - (i + 1))).map (i, ·) ++ CliqueWalk.revPairsPrefix n i from rfl]
    conv_rhs => rw [← List.take_append_drop (n - (i + 1)) bits]
    rw [markedEdges_append hrow, List.foldl_append]

private theorem foldl_reverse_gstep (n M P : ℕ) : ∀ (es : List (ℕ × ℕ)) (base : ℕ)
    (out : List Bool), es.reverse.foldl (gstep n M P) (base + es.length, out) =
      (base, bitEncode (gadgets n M P base es) ++ out)
  | [], base, out => by simp [gadgets, bitEncode_nil]
  | e :: es, base, out => by
    rw [List.reverse_cons, List.foldl_append, List.length_cons,
      show base + (es.length + 1) = (base + 1) + es.length by omega,
      foldl_reverse_gstep n M P es (base + 1) out]
    simp only [List.foldl_cons, List.foldl_nil, gstep, Nat.add_sub_cancel, gadgets,
      bitEncode_append, block_eq, Prod.mk.eta, List.append_assoc]

private theorem filter_eq_markedEdges : ∀ (ps : List (ℕ × ℕ)) (xs : List Bool)
    (f : ℕ × ℕ → Bool), ps.Nodup → ps.length = xs.length →
    (∀ e ∈ ps, f e = ((ps.zip xs).lookup e).getD false) → ps.filter f = markedEdges ps xs
  | [], _, _, _, _, _ => by simp [markedEdges_nil]
  | _ :: _, [], _, _, h, _ => by simp at h
  | p :: ps, b :: xs, f, hnd, h, hf => by
    have ht : ps.length = xs.length := by simpa using h
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.mp hnd
    have hp : f p = b := by
      have h₀ := hf p List.mem_cons_self
      simpa [List.lookup] using h₀
    have htail : ∀ e ∈ ps, f e = ((ps.zip xs).lookup e).getD false := by
      intro e he
      have hne : (e == p) = false := beq_eq_false_iff_ne.mpr (fun h => hp_notin (h ▸ he))
      have h₀ := hf e (List.mem_cons_of_mem _ he)
      simpa [List.lookup, hne] using h₀
    rw [List.filter_cons, markedEdges_cons, hp, filter_eq_markedEdges ps xs f hnd' ht htail]

private theorem adjBits_eq_lookup (n : ℕ) (bits : List Bool) :
    ∀ e ∈ pairs n, adjBits n bits e.1 e.2 = (((pairs n).zip bits).lookup e).getD false := by
  intro ⟨u, v⟩ he
  have huv := (mem_pairs.mp he).1
  simp [adjBits, min_eq_left huv.le, max_eq_right huv.le]

private theorem found_eq_markedEdges (n : ℕ) (bits : List Bool)
    (h : bits.length = (pairs n).length) :
    (pairs n).filter (fun e => adjBits n bits e.1 e.2) = markedEdges (pairs n) bits :=
  filter_eq_markedEdges _ _ _ (pairs_nodup n) h.symm (adjBits_eq_lookup n bits)

/-- The valid adjacency stream contains one true bit per filtered graph edge. -/
theorem found_length (n : ℕ) (bits : List Bool) (h : bits.length = (pairs n).length) :
    ((pairs n).filter (fun e => adjBits n bits e.1 e.2)).length = bits.count true := by
  rw [found_eq_markedEdges n bits h]
  exact length_markedEdges h.symm

/-- With enough auxiliary indices, the reverse walk emits gadgets in original filtered order. -/
theorem walk_bridge (n M P c : ℕ) (bits out : List Bool)
    (hlen : bits.length = (pairs n).length) (hc : bits.count true ≤ c) :
    Walk.emitPrefix n M P n bits.reverse c out =
      (c - bits.count true, bitEncode (gadgets n M P (c - bits.count true)
        ((pairs n).filter fun e => adjBits n bits e.1 e.2)) ++ out) := by
  have hrev : bits.reverse.length = (CliqueWalk.revPairsPrefix n n).length := by
    rw [CliqueWalk.revPairs_eq, List.length_reverse, List.length_reverse, hlen]
  rw [emitPrefix_eq_foldl n M P n bits.reverse c out hrev, CliqueWalk.revPairs_eq,
    markedEdges_reverse hlen.symm, found_eq_markedEdges n bits hlen]
  have hm := length_markedEdges hlen.symm
  have hc' : c = (c - bits.count true) + (markedEdges (pairs n) bits).length := by omega
  conv_lhs => rw [hc']
  exact foldl_reverse_gstep n M P _ _ out

/-- Initializing at `n+1+m` gives consecutive indices from `n+1` in the target gadget list. -/
theorem walk_bridge_valid (n M P : ℕ) (bits out : List Bool)
    (hlen : bits.length = (pairs n).length) :
    let found := (pairs n).filter fun e => adjBits n bits e.1 e.2
    Walk.emitPrefix n M P n bits.reverse (n + 1 + bits.count true) out =
      (n + 1, bitEncode (found.zipIdx.flatMap (fun t =>
        let c := n + 1 + t.2
        [(((n, true), (c, true)), P), (((t.1.1, true), (t.1.2, false)), M),
          (((t.1.1, true), (c, true)), M), (((t.1.2, true), (c, true)), M)])) ++ out) := by
  intro found
  rw [walk_bridge n M P _ bits out hlen (by omega), Nat.add_sub_cancel]
  have hz := gadgets_eq_zipIdx n M P (n + 1) found 0
  rw [Nat.add_zero] at hz
  rw [hz]
  rfl

/-- The same canonical gadget list, with the initial index stated through the filtered count. -/
theorem walk_bridge_found (n M P : ℕ) (bits out : List Bool)
    (hlen : bits.length = (pairs n).length) :
    let found := (pairs n).filter fun e => adjBits n bits e.1 e.2
    Walk.emitPrefix n M P n bits.reverse (n + 1 + found.length) out =
      (n + 1, bitEncode (found.zipIdx.flatMap (fun t =>
        let c := n + 1 + t.2
        [(((n, true), (c, true)), P), (((t.1.1, true), (t.1.2, false)), M),
          (((t.1.1, true), (c, true)), M), (((t.1.2, true), (c, true)), M)])) ++ out) := by
  intro found
  rw [show found.length = bits.count true from found_length n bits hlen]
  exact walk_bridge_valid n M P bits out hlen

/-- Split the canonical instance into its header, framed weighted-edge list and raw bound. -/
theorem bitEncode_instance_split (N B : ℕ) (E₁ E₂ : List WeightedEdge) :
    bitEncode ((N, E₁ ++ E₂, B) : Instance) =
      delimit (Computability.encodeNat N) ++
        (delimit (bitEncode E₁ ++ bitEncode E₂) ++ Computability.encodeNat B) := by
  rw [← bitEncode_append]
  rfl

end CSLibExt.Complexity.NPComplete.PairedMinCut.Encoding
