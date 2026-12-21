/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP

A certificate lists just the internal vertices of each path, in order. The concatenation has
no repetitions and every entry occurs in the input edge list. At most one row can be empty:
it represents the single edge from the source to the target. This gives a quadratic bit bound
even with a binary vertex count and arbitrarily many isolated vertices.

The verifier checks the steps by scanning the rows with the source prepended and the target
appended, in parallel. For pairwise checks it rejects identical frames by counting, then
compares the decoded values of all *different* frames. This also catches repetitions written
with different binary encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := MaximumFixedLengthDisjointPathsInstance
private abbrev Rows := List (List ℕ)
private abbrev Bits := List Bool

private def Link (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private def Row (i : Inst) (r : List ℕ) : Prop :=
  r.length + 1 = i.2.2.2.2.2 ∧ (∀ v ∈ r, v < i.1) ∧
    (i.2.2.1 :: (r ++ [i.2.2.2.1])).Nodup ∧
    (i.2.2.1 :: (r ++ [i.2.2.2.1])).IsChain (Link i.2.1)

private def Apart (r u : List ℕ) : Prop := r.Disjoint u ∧ ¬ (r = [] ∧ u = [])

private theorem Apart.symm {r u : List ℕ} (h : Apart r u) : Apart u r :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

private theorem Apart.head_ne {r u : List ℕ} (h : Apart r u) : r.head? ≠ u.head? := by
  intro e
  cases hr : r.head? with
  | none => exact h.2 ⟨by simpa using hr, by simpa using e.symm.trans hr⟩
  | some x => exact h.1 (List.mem_of_mem_head? hr) (List.mem_of_mem_head? (e.symm.trans hr))

private def Valid (i : Inst) (c : Rows) : Prop :=
  c.length = i.2.2.2.2.1 ∧ (∀ r ∈ c, Row i r) ∧ c.Pairwise Apart

/-! ### Walks and rows -/

private theorem link_iff {i : Inst} (a b : Fin i.1) :
    Link i.2.1 a.val b.val ↔ (Graph i).Adj a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Link,
    ne_eq, Fin.val_inj]

private def inside {i : Inst} {s t : Fin i.1} (p : (Graph i).Walk s t) : List ℕ :=
  p.support.tail.dropLast.map Fin.val

private theorem support_split {i : Inst} {s t : Fin i.1} (p : (Graph i).Walk s t)
    (hp : 0 < p.length) : p.support.map Fin.val = s.val :: (inside p ++ [t.val]) := by
  have ht : p.support.tail ≠ [] := by
    rw [← List.length_pos_iff, List.length_tail, p.length_support]
    omega
  have h := List.dropLast_append_getLast ht
  rw [List.getLast_tail, p.getLast_support] at h
  have hs := List.cons_head_tail p.support_ne_nil
  rw [p.head_support] at hs
  have he : s :: (p.support.tail.dropLast ++ [t]) = p.support := by rw [h, hs]
  simpa [inside] using congrArg (List.map Fin.val) he.symm

private theorem valid_of_paths {i : Inst} (hw : WellFormed i)
    (hf : MaximumFixedLengthDisjointPathsFeasible i) : ∃ c, Valid i c := by
  obtain ⟨hs, ht, P, hinj, hp, hd⟩ := hf
  have hsplit (a) := support_split (P a) (by rw [(hp a).2]; exact hw.2.2.2.2.2.2.1)
  refine ⟨List.ofFn fun a => inside (P a), List.length_ofFn, ?_, List.pairwise_ofFn.mpr ?_⟩
  · intro r hr
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hl := congrArg List.length (hsplit a)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil, (hp a).2] at hl
      omega
    · intro v hv
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hv
      exact b.isLt
    · rw [← hsplit a]
      exact (hp a).1.support_nodup.map Fin.val_injective
    · rw [← hsplit a, List.isChain_map]
      exact (P a).isChain_adj_support.imp fun _ _ h => (link_iff (i := i) _ _).mpr h
  · intro a b hab
    refine ⟨List.disjoint_map Fin.val_injective (hd hab.ne), ?_⟩
    rintro ⟨ha, hb⟩
    apply hab.ne
    apply hinj
    apply SimpleGraph.Walk.ext_support
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [hsplit a, hsplit b, ha, hb]

private theorem walk_of_row {i : Inst} (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1)
    {r : List ℕ} (hr : Row i r) :
    ∃ p : (Graph i).Walk ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩,
      p.IsPath ∧ p.length = i.2.2.2.2.2 ∧ inside p = r := by
  let s : Fin i.1 := ⟨_, hs⟩
  let t : Fin i.1 := ⟨_, ht⟩
  let vs := r.pmap (fun a (h : a < i.1) => (⟨a, h⟩ : Fin i.1)) hr.2.1
  have hv : vs.map Fin.val = r := by simp [vs, List.map_pmap]
  let l := s :: (vs ++ [t])
  have hl : l.map Fin.val = i.2.2.1 :: (r ++ [i.2.2.2.1]) := by simp [l, s, t, hv]
  have hc := hr.2.2.2
  rw [← hl, List.isChain_map] at hc
  have ha : l.IsChain (Graph i).Adj := hc.imp fun _ _ h => (link_iff (i := i) _ _).mp h
  have hn : l ≠ [] := List.cons_ne_nil _ _
  have he : l.getLast hn = t := by simp [l]
  let p := (SimpleGraph.Walk.ofSupport l hn ha).copy (show l.head hn = s from rfl) he
  have hp : p.support = l := by simp [p]
  refine ⟨p, SimpleGraph.Walk.IsPath.mk' ?_, ?_, ?_⟩
  · rw [hp]
    apply List.Nodup.of_map Fin.val
    rw [hl]
    exact hr.2.2.1
  · have h := congrArg List.length hl
    rw [List.length_map, ← hp, p.length_support] at h
    simpa [hr.1] using h
  · simp [inside, hp, l, hv]

private theorem paths_of_valid {i : Inst} (hw : WellFormed i) {c : Rows} (hc : Valid i c) :
    MaximumFixedLengthDisjointPathsFeasible i := by
  let f : Fin i.2.2.2.2.1 → Fin c.length := Fin.cast hc.1.symm
  choose P hp using fun a => walk_of_row hw.2.1 hw.2.2.1 (hc.2.1 _ (c.get_mem (f a)))
  have hap {a b} (h : a ≠ b) : Apart (inside (P a)) (inside (P b)) := by
    rw [(hp a).2.2, (hp b).2.2]
    have hne : f a ≠ f b := fun he => h (Fin.ext (congrArg (@Fin.val c.length) he))
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact hc.2.2.rel_get_of_lt hab
    · exact (hc.2.2.rel_get_of_lt hab).symm
  refine ⟨_, _, P, ?_, fun a => ⟨(hp a).1, (hp a).2.1⟩, ?_⟩
  · intro a b he
    by_contra h
    exact (hap h).head_ne (by rw [he])
  · intro a b h
    exact (hap h).1.of_map

/-! ### Size in bits -/

private theorem row_subset {i : Inst} {r : List ℕ} (h : Row i r) :
    r ⊆ i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
  let vs := i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  have hall := h.2.2.2.induction (· ∈ vs) _ (by
    intro a b hab _
    apply List.mem_cons_of_mem
    rcases hab.2 with he | he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), he, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), he, rfl⟩))
    (fun _ => List.mem_cons_self)
  intro v hv
  exact hall v (List.mem_cons_of_mem _ (List.mem_append_left _ hv))

private theorem rows_size {i : Inst} {c : Rows} (h : Valid i c) :
    c.flatten.length ≤ 2 * i.2.1.length + 1 ∧ c.length ≤ c.flatten.length + 1 := by
  have nd : c.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun r hr => ?_, h.2.2.imp fun e => e.1⟩
    exact (List.nodup_append.mp (List.nodup_cons.mp (h.2.1 r hr).2.2.1).2).1
  have sub : c.flatten ⊆ i.2.2.1 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := List.mem_flatten.mp hv
    exact row_subset (h.2.1 r hr) hvr
  have heads : (c.map List.head?).Nodup := List.pairwise_map.mpr (h.2.2.imp fun e => e.head_ne)
  have sub' : c.map List.head? ⊆ none :: c.flatten.map some := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    cases he : r.head? with
    | none => exact List.mem_cons_self
    | some a =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, List.mem_flatten.mpr ⟨r, hr, List.mem_of_mem_head? he⟩, rfl⟩)
  exact ⟨by simpa [two_mul] using (nd.subperm sub).length_le,
    by simpa only [List.length_cons, List.length_map] using (heads.subperm sub').length_le⟩

private theorem encoded_rows_le (c : Rows) (n : ℕ) (h : ∀ r ∈ c, ∀ a ∈ r, a < n) :
    (bitEncode c).length ≤ c.flatten.length * (4 * n.size + 2) + c.length := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons r c ih =>
    have hr := list_nat_encode_length_le r n.size fun a ha =>
      Nat.size_le_size (h r List.mem_cons_self a ha).le
    have hc := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    change (delimit (bitEncode r) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, List.flatten_cons, List.length_cons]
    nlinarith

private theorem short {i : Inst} {x : Bits} (hx : bitDecode x = some i) {c : Rows}
    (hc : Valid i c) : (bitEncode c).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts hx
    have he : decodeNat u = i.1 := Option.some.inj hu
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le u).trans (by
      rw [List.length_append, length_delimit]; omega)
  obtain ⟨hf, hl⟩ := rows_size hc
  apply (encoded_rows_le c i.1 fun r hr => (hc.2.1 r hr).2.1).trans
  have hprod := Nat.mul_le_mul (show c.flatten.length ≤ 2 * x.length + 1 by omega)
    (show 4 * i.1.size + 2 ≤ 4 * (x.length + 1) + 2 by omega)
  nlinarith

/-! ### Pairwise tests on raw frames -/

-- Appending a high bit makes the payload canonical, so the numerical comparison below
-- tests equality of *strings*, even for two representations of the same number.
private def sameBits (x y : Bits) : Bool :=
  decide (decodeNat (x ++ [true]) = decodeNat (y ++ [true]))

private theorem sameBits_iff (x y : Bits) : sameBits x y = true ↔ x = y := by
  rw [sameBits, decide_eq_true_eq]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have he := congrArg encodeNat h
  simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat] using he

private def pairs (P : Bits → Bits → Bool) (x : Bits) : Bool :=
  FrameCount.countCheck false x [false, false] &&
    allF (fun ys a => allF (fun b d => sameBits b d || P b d) a ys) x x

private theorem count_iff {x : Bits} {xs : List Bits} (h : undelimitBlocks x = some xs) :
    FrameCount.countCheck false x [false, false] = true ↔ xs.Nodup := by
  simp only [FrameCount.countCheck, h, List.all_eq_true, List.length_cons, List.length_nil,
    beq_iff_eq, decide_eq_false_iff_not, not_le, List.nodup_iff_count_le_one]
  constructor
  · intro hc a
    by_cases ha : a ∈ xs
    · exact Nat.le_of_lt_succ (hc a ha)
    · simp [List.count_eq_zero_of_not_mem ha]
  · exact fun hc a _ => Nat.lt_succ_of_le (hc a)

private theorem pairs_iff {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (hx : bitDecode x = some as) {P : Bits → Bits → Bool} {R : α → α → Prop}
    (hs : ∀ {a b}, R a b → R b a) (hn : ∀ {a}, ¬ R a a)
    (hp : ∀ {u v a b}, bitDecode u = some a → bitDecode v = some b → (P u v = true ↔ R a b)) :
    pairs P x = true ↔ as.Pairwise R := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨hl, hd⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hm)
  simp only [pairs, Bool.and_eq_true, count_iff hb, allF, hb, List.all_eq_true,
    Bool.or_eq_true, sameBits_iff]
  constructor
  · rintro ⟨hnd, hall⟩
    refine List.pairwise_iff_get.mpr fun i j hij => ?_
    have hi := bs.get_mem (Fin.cast hl.symm i)
    have hj := bs.get_mem (Fin.cast hl.symm j)
    have hne : bs.get (Fin.cast hl.symm i) ≠ bs.get (Fin.cast hl.symm j) := fun e =>
      hij.ne (Fin.ext (congrArg (@Fin.val bs.length) (hnd.injective_get e)))
    exact (hp (hd i _ i.isLt) (hd j _ j.isLt)).mp ((hall _ hi _ hj).resolve_left hne)
  · intro h
    have rel {i j : Fin bs.length} (hij : i ≠ j) :
        R (as.get (Fin.cast hl i)) (as.get (Fin.cast hl j)) := by
      rcases lt_or_gt_of_ne hij with lt | gt
      · exact h.rel_get_of_lt lt
      · exact hs (h.rel_get_of_lt gt)
    constructor
    · refine List.nodup_iff_injective_get.mpr fun i j e => ?_
      by_contra hij
      have hi := hd i i.isLt (Fin.cast hl i).isLt
      rw [e, hd j j.isLt (Fin.cast hl j).isLt] at hi
      exact hn ((Option.some.inj hi) ▸ rel hij)
    · intro u hu v hv
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
      by_cases e : i = j
      · exact Or.inl (congrArg bs.get e)
      · exact Or.inr ((hp (hd i i.isLt _) (hd j j.isLt _)).mpr (rel e))

private theorem polyPairs {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {x : Bits → Bits} (hx : IsPolyTime x) : IsPolyTime fun s => pairs P (x s) := by
  have he : IsPolyTime fun s => sameBits (firstFrame s) (afterFrame s) :=
    polyNatEq (StreamScan.polyAppend polyFirstFrame (polyConst [true]))
      (StreamScan.polyAppend polyAfterFrame (polyConst [true]))
  have hcount := (StreamScan.polyPair hx (polyConst [false, false])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and hcount (polyAllF (P := fun ys a =>
    allF (fun b d => sameBits b d || P b d) a ys)
    (polyAllF (P := fun b d => sameBits b d || P b d) (combine Bool.or he hp)
      polyAfterFrame polyFirstFrame) hx hx)

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    (hx : bitDecode x = some as) {P : Bits → Bits → Bool} {R : α → Prop}
    (hp : ∀ {u a}, bitDecode u = some a → (P c u = true ↔ R a)) :
    allF P c x = true ↔ ∀ a ∈ as, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hx (fun u a ha =>
    Bool.eq_iff_iff.mpr ((hp ha).trans decide_eq_true_iff.symm))]
  simp

private def different (u v : Bits) : Bool := !decide (decodeNat u = decodeNat v)

private theorem different_iff {u v : Bits} {a b : ℕ} (ha : bitDecode u = some a)
    (hb : bitDecode v = some b) : different u v = true ↔ a ≠ b := by
  simp [different, Option.some.inj ha, Option.some.inj hb]

private def separate (r u : Bits) : Bool :=
  allF (fun xs a => allF different a xs) u r && !(frameCountEq [] r && frameCountEq [] u)

private theorem separate_iff {r u : Bits} {a b : List ℕ} (ha : bitDecode r = some a)
    (hb : bitDecode u = some b) : separate r u = true ↔ Apart a b := by
  rw [separate, Bool.and_eq_true, Apart, List.disjoint_iff_ne, frameCountEq_decode ha,
    frameCountEq_decode hb]
  apply and_congr
  · exact all_iff ha fun h => all_iff hb fun h' => different_iff h h'
  · simp [show decodeNat [] = 0 from rfl, ← Bool.not_eq_true, imp_iff_not_or]

/-! ### The bit-string verifier -/

private def edgeEq (u v : Bits) : Bool :=
  decide (decodeNat (firstFrame u) = decodeNat (firstFrame v)) &&
    decide (decodeNat (afterFrame u) = decodeNat (afterFrame v))

private def containsEdge (E a b : Bits) : Bool := anyF edgeEq (delimit a ++ b) E

private def edgeOK (x e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    (decide (decodeNat (afterFrame e) < decodeNat (firstFrame x)) &&
    (different (firstFrame e) (afterFrame e) &&
    !containsEdge (firstFrame (afterFrame x)) (afterFrame e) (firstFrame e)))

private def step (E a b : Bits) : Bool :=
  different a b && (containsEdge E a b || containsEdge E b a)

private def rowOK (x r : Bits) : Bool :=
  let y := afterFrame (afterFrame x)
  let left := delimit (firstFrame y) ++ r
  let right := r ++ delimit (firstFrame (afterFrame y))
  frameCountEq (afterFrame (afterFrame (afterFrame y))) left &&
    (allF (fun n v => decide (decodeNat v < decodeNat n)) (firstFrame x) r &&
    (pairs different (delimit (firstFrame y) ++ right) &&
    all2 step (firstFrame (afterFrame x)) left right))

private def bounds (n s t j k : Bits) : Bool :=
  decide (decodeNat s < decodeNat n) && (decide (decodeNat t < decodeNat n) &&
    (different s t && (decide (decodeNat [] < decodeNat j) &&
    (!decide (decodeNat n < decodeNat j) && (decide (decodeNat [] < decodeNat k) &&
    !decide (decodeNat n < decodeNat k))))))

private def check (x w : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let y := afterFrame (afterFrame x)
  let z := afterFrame (afterFrame y)
  ((pairs (fun a b => !edgeEq a b) E && allF edgeOK x E) &&
    bounds (firstFrame x) (firstFrame y) (firstFrame (afterFrame y)) (firstFrame z)
      (afterFrame z)) &&
    (frameCountEq (firstFrame z) w && (allF rowOK x w && pairs separate w))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome &&
    ((bitDecode (α := Rows) q.2).isSome && check q.1 q.2)

private theorem edgeEq_iff {u v : Bits} {a b : ℕ × ℕ} (ha : bitDecode u = some a)
    (hb : bitDecode v = some b) : edgeEq u v = true ↔ a = b := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp [edgeEq, Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hb₁,
    Option.some.inj hb₂, Prod.ext_iff]

private theorem containsEdge_iff {e : Bits} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (a b : Bits) : containsEdge e a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  have h : bitDecode (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    rw [Cslib.Complexity.PolynomialEncoding.NatPair.decode_pair_nat, undelimit_delimit]
    rfl
  rw [containsEdge, anyF_decode (Q := fun p => decide ((decodeNat a, decodeNat b) = p)) he
    (fun v p hp => Bool.eq_iff_iff.mpr ((edgeEq_iff h hp).trans decide_eq_true_iff.symm))]
  simp

private theorem edgeOK_iff {x u : Bits} {i : Inst} {a : ℕ × ℕ} (hx : bitDecode x = some i)
    (hu : bitDecode u = some a) : edgeOK x u = true ↔
    a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2 ∧ (a.2, a.1) ∉ i.2.1 := by
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨hf, hs⟩ := decode_pair_fields hu
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, different_iff hf hs,
    Bool.not_eq_true', ← Bool.not_eq_true, containsEdge_iff (decode_pair_fields hy).1,
    Option.some.inj hf, Option.some.inj hs, Option.some.inj hn]

private theorem step_iff {e u v : Bits} {E : List (ℕ × ℕ)} {a b : ℕ}
    (he : bitDecode e = some E) (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    step e u v = true ↔ Link E a b := by
  simp only [step, Link, Bool.and_eq_true, Bool.or_eq_true, different_iff hu hv,
    containsEdge_iff he, Option.some.inj hu, Option.some.inj hv]

private theorem sides {r : Bits} {vs : List ℕ} (h : bitDecode r = some vs) (s t : Bits) :
    bitDecode (delimit s ++ r) = some (decodeNat s :: vs) ∧
    bitDecode (r ++ delimit t) = some (vs ++ [decodeNat t]) ∧
    bitDecode (delimit s ++ (r ++ delimit t)) = some (decodeNat s :: (vs ++ [decodeNat t])) := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := blocks_decode_sound hp
  subst r
  have ht : (ps.map delimit).flatten ++ delimit t = ((ps ++ [t]).map delimit).flatten := by simp
  rw [ht]
  have cons (qs : List Bits) : delimit s ++ (qs.map delimit).flatten =
      ((s :: qs).map delimit).flatten := rfl
  rw [cons, cons]
  simp only [decode_list_nat, undelimitBlocks_flatten_delimit, Option.map_some]
  simp

private theorem zip_steps (E : List (ℕ × ℕ)) (s t : ℕ) (r : List ℕ) :
    (∀ p ∈ (s :: r).zip (r ++ [t]), Link E p.1 p.2) ↔ (s :: (r ++ [t])).IsChain (Link E) := by
  induction r generalizing s with
  | nil => simp
  | cons a r ih =>
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, List.isChain_cons_cons, ih]

private theorem rowOK_iff {x r : Bits} {i : Inst} {vs : List ℕ} (hx : bitDecode x = some i)
    (hr : bitDecode r = some vs) : rowOK x r = true ↔ Row i vs := by
  classical
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨he, hy⟩ := decode_pair_fields hy
  obtain ⟨hs, hy⟩ := decode_pair_fields hy
  obtain ⟨ht, hz⟩ := decode_pair_fields hy
  obtain ⟨-, hk⟩ := decode_pair_fields hz
  obtain ⟨hl, hright, hfull⟩ := sides hr (firstFrame (afterFrame (afterFrame x)))
    (firstFrame (afterFrame (afterFrame (afterFrame x))))
  unfold rowOK Row
  dsimp only
  rw [frameCountEq_decode hl, all2_decode (Q := fun a b => decide (Link i.2.1 a b)) hl hright
    (fun u v a b hu hv => Bool.eq_iff_iff.mpr ((step_iff he hu hv).trans decide_eq_true_iff.symm))]
  have hnd := pairs_iff (R := Ne) hfull Ne.symm (fun h => h rfl) (P := different)
    (fun ha hb => different_iff ha hb)
  have hlt := all_iff (P := fun n v => decide (decodeNat v < decodeNat n))
    (c := firstFrame x) (R := fun a => a < i.1) hr (fun ha => by
      simp only [decide_eq_true_eq, Option.some.inj ha, Option.some.inj hn])
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlt, hnd, List.length_cons,
    List.length_append, List.length_nil, List.all_eq_true, zip_steps, Option.some.inj hs,
    Option.some.inj ht, Option.some.inj hk, true_and, List.Nodup]

private theorem check_iff {x w : Bits} {i : Inst} {c : Rows}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ WellFormed i ∧ Valid i c := by
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨he, hy⟩ := decode_pair_fields hy
  obtain ⟨hs, hy⟩ := decode_pair_fields hy
  obtain ⟨ht, hz⟩ := decode_pair_fields hy
  obtain ⟨hj, hk⟩ := decode_pair_fields hz
  have hnd := pairs_iff (R := Ne) he Ne.symm (fun h => h rfl) (P := fun a b => !edgeEq a b)
    (fun ha hb => by rw [Bool.not_eq_true', ← Bool.not_eq_true, edgeEq_iff ha hb])
  have hap := pairs_iff (R := Apart) hw Apart.symm (fun h => h.head_ne rfl) (P := separate)
    (fun ha hb => separate_iff ha hb)
  have hedges := all_iff (P := edgeOK) (c := x) (R := fun a =>
    a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2 ∧ (a.2, a.1) ∉ i.2.1) he (fun ha => edgeOK_iff hx ha)
  have hrows := all_iff (P := rowOK) (c := x) (R := Row i) hw (fun ha => rowOK_iff hx ha)
  simp only [check, WellFormed, Valid, bounds, Bool.and_eq_true, hnd, hap, hedges, hrows,
    List.Nodup, frameCountEq_decode hw, different_iff hs ht, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Option.some.inj hn, Option.some.inj hs,
    Option.some.inj ht, Option.some.inj hj, Option.some.inj hk, show decodeNat [] = 0 from rfl]

/-! ### Polynomial time on all inputs -/

private theorem polyDifferent : IsPolyTime fun s => different (firstFrame s) (afterFrame s) :=
  polyNotB (polyNatEq polyFirstFrame polyAfterFrame)

private theorem polySeparate : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) := by
  have h := polyAllF (P := different) polyDifferent polyAfterFrame polyFirstFrame
  exact combine Bool.and
    (polyAllF (P := fun xs a => allF different a xs) h polyAfterFrame polyFirstFrame)
    (polyNotB (combine Bool.and (polyFrameCountEq (polyConst []) polyFirstFrame)
      (polyFrameCountEq (polyConst []) polyAfterFrame)))

private theorem polyEdgeEq : IsPolyTime fun s => edgeEq (firstFrame s) (afterFrame s) :=
  combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyContainsEdge {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => containsEdge (E s) (a s) (b s) :=
  polyAnyF polyEdgeEq (polyPack ha hb) hE

private theorem polyEdgeOK : IsPolyTime fun s => edgeOK (firstFrame s) (afterFrame s) := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have he := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyNatLt ha hn) (combine Bool.and (polyNatLt hb hn)
    (combine Bool.and (polyNotB (polyNatEq ha hb)) (polyNotB (polyContainsEdge he hb ha))))

private theorem polyStep : IsPolyTime fun s =>
    step (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyNotB (polyNatEq ha hb)) (combine Bool.or
    (polyContainsEdge polyFirstFrame ha hb) (polyContainsEdge polyFirstFrame hb ha))

private theorem polyRowOK : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) := by
  have hy := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hs := hy.comp polyFirstFrame
  have ht := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hl := polyPack hs polyAfterFrame
  have hr := StreamScan.polyAppend polyAfterFrame (ht.comp StreamScan.polyDelimit)
  have hlt := polyAllF (P := fun n v => decide (decodeNat v < decodeNat n))
    (polyNatLt polyAfterFrame polyFirstFrame) (polyFirstFrame.comp polyFirstFrame) polyAfterFrame
  exact combine Bool.and (polyFrameCountEq hk hl) (combine Bool.and hlt
    (combine Bool.and (polyPairs polyDifferent (polyPack hs hr))
      (polyAll2 polyStep ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame) hl hr)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun u => check (x u) (w u) := by
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hy := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hz := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hs := hy.comp polyFirstFrame
  have ht := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hj := hz.comp polyFirstFrame
  have hk := hz.comp polyAfterFrame
  have hg := combine Bool.and (polyPairs (P := fun a b => !edgeEq a b) (polyNotB polyEdgeEq) he)
    (polyAllF polyEdgeOK hx he)
  have hb := combine Bool.and (polyNatLt hs hn) (combine Bool.and (polyNatLt ht hn)
    (combine Bool.and (polyNotB (polyNatEq hs ht)) (combine Bool.and (polyNatLt (polyConst []) hj)
    (combine Bool.and (polyNotB (polyNatLt hn hj)) (combine Bool.and (polyNatLt (polyConst []) hk)
      (polyNotB (polyNatLt hn hk)))))))
  exact combine Bool.and (combine Bool.and hg hb) (combine Bool.and (polyFrameCountEq hj hw)
    (combine Bool.and (polyAllF polyRowOK hx hw) (polyPairs polySeparate hw)))

private theorem polyVerify : IsPolyTime verify := by
  have natPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list natPair)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat natPair)))
  have hc := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  apply polyFromRaw (combine Bool.and (hi _ hx) (combine Bool.and (hc _ hw) (polyCheck hx hw)))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthDisjointPaths_mem_NP :
    maximumFixedLengthDisjointPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [maximumFixedLengthDisjointPathsDec, verify, hx]
  | some i =>
    simp only [maximumFixedLengthDisjointPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := valid_of_paths hw hf
      refine ⟨bitEncode c, by simpa using short hx hc, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, check_iff hx (bitDecode_bitEncode c), hw, hc]
    · rintro ⟨w, -, h⟩
      cases hdec : bitDecode (α := Rows) w with
      | none => simp [verify, hdec] at h
      | some c =>
        have hpass : check x w = true := by simpa [verify, hx, hdec] using h
        obtain ⟨hw, hc⟩ := (check_iff hx hdec).mp hpass
        exact ⟨hw, paths_of_valid hw hc⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
