/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EvenHoleThroughVertexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# EVEN HOLE THROUGH A GIVEN VERTEX belongs to NP

A certificate supplies a coloring with `n` colors to check the edge list, the cycle length `k`,
its half and a table of pairs `(position, vertex)`. Position zero must occur and every position
short of the last must have a successor in the table. Thus it suffices to loop over the given
rows, even when a dishonest certificate claims an exponentially large length. Comparing every
pair of rows checks injectivity, consistency and both directions of induced adjacency.

Only vertices incident to edges occur on a cycle. Thus `2 |E|` rows suffice, independently of
the number of isolated vertices in the graph, and the binary labels fit a quadratic bit bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open OddHoleThroughVertex (Graph)
open GraphColoring.Verification (gcCheck ok)
open MaximumWeightConnectedSubgraph (polyNatAdd)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)

private def Next (k a b : ℕ) : Prop := a + 1 = b ∨ (a + 1 = k ∧ b = 0)

private theorem cycle_iff {k : ℕ} (hk : 4 ≤ k) (a b : Fin k) :
    (SimpleGraph.cycleGraph k).Adj a b ↔ Next k a b ∨ Next k b a := by
  rw [SimpleGraph.cycleGraph_adj']
  have hab := Fin.coe_int_sub_eq_ite a b
  have hba := Fin.coe_int_sub_eq_ite b a
  unfold Next
  split at hab <;> split at hba <;> omega

private def Joined (E : Pairs) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private theorem graph_iff {i : EvenHoleThroughVertexInstance} (a b : Fin i.1) :
    (Graph i).Adj a b ↔ Joined i.2.1 a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Joined,
    ne_eq, Fin.ext_iff]

private def Compatible (k : ℕ) (E : Pairs) (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ↔ p.2 = q.2) ∧
    (Joined E p.2 q.2 ↔ Next k p.1 q.1 ∨ Next k q.1 p.1)

private def Valid (i : EvenHoleThroughVertexInstance) (k d : ℕ) (T : Pairs) : Prop :=
  3 < k ∧ d + d = k ∧ (∃ p ∈ T, p.1 = 0) ∧ (∃ p ∈ T, p.2 = i.2.2) ∧
  ∀ p ∈ T, p.1 < k ∧ p.2 < i.1 ∧ (p.1 + 1 = k ∨ ∃ q ∈ T, p.1 + 1 = q.1) ∧
    ∀ q ∈ T, Compatible k i.2.1 p q

private theorem sound {i : EvenHoleThroughVertexInstance} {k d : ℕ} {T : Pairs}
    (h : Valid i k d T) : i.2.2 < i.1 ∧ EvenHoleThroughVertexFeasible i := by
  obtain ⟨hk, hd, ⟨p, hp, hp₀⟩, ⟨r, hr, hrv⟩, rows⟩ := h
  have cover : ∀ j : ℕ, j < k → ∃ y, (j, y) ∈ T := by
    intro j hj
    induction j with
    | zero => exact ⟨p.2, by rw [← hp₀]; exact hp⟩
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih (by omega)
      rcases (rows _ hy).2.2.1 with hlast | ⟨q, hq, hnext⟩
      · exact absurd hlast (Nat.ne_of_lt hj)
      · exact ⟨q.2, by rw [show j + 1 = q.1 from hnext]; exact hq⟩
  choose f hf using fun a : Fin k => cover a a.isLt
  let g : Fin k → Fin i.1 := fun a => ⟨f a, (rows _ (hf a)).2.1⟩
  have pair (a b : Fin k) := (rows _ (hf a)).2.2.2 _ (hf b)
  have hinj : Function.Injective g := fun a b h => Fin.ext ((pair a b).1.mpr (congrArg Fin.val h))
  have hadj (a b : Fin k) : (Graph i).Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b := by
    rw [graph_iff, cycle_iff hk]
    exact (pair a b).2
  let a : Fin k := ⟨r.1, (rows r hr).1⟩
  refine ⟨hrv ▸ (rows _ hr).2.1, k, hk, ⟨d, hd.symm⟩, ⟨⟨g, hinj⟩, hadj _ _⟩, a, ?_⟩
  exact ((rows _ (hf a)).2.2.2 r hr).1.mp rfl |>.trans hrv

private def table {i : EvenHoleThroughVertexInstance} {k : ℕ}
    (f : SimpleGraph.cycleGraph k ↪g Graph i) : Pairs :=
  List.ofFn fun a : Fin k => (a.val, (f a).val)

private theorem complete {i : EvenHoleThroughVertexInstance} {k d : ℕ} (hk : 4 ≤ k)
    (hd : k = d + d) (f : SimpleGraph.cycleGraph k ↪g Graph i)
    (hv : ∃ a, (f a).val = i.2.2) : Valid i k d (table f) := by
  have mem (a : Fin k) : (a.val, (f a).val) ∈ table f := List.mem_ofFn.mpr ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hv
  refine ⟨hk, hd.symm, ⟨_, mem ⟨0, by omega⟩, rfl⟩, ⟨_, mem a, ha⟩, ?_⟩
  intro p hp
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hp
  refine ⟨b.isLt, (f b).isLt, ?_, ?_⟩
  · by_cases h : b.val + 1 = k
    · exact Or.inl h
    · exact Or.inr ⟨_, mem ⟨b.val + 1, by omega⟩, rfl⟩
  · intro q hq
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨⟨fun h => congrArg (fun z => (f z).val) (Fin.ext h),
      fun h => congrArg Fin.val (f.injective (Fin.ext h))⟩, ?_⟩
    exact (graph_iff (i := i) (f b) (f c)).symm.trans (f.map_rel_iff.trans (cycle_iff hk b c))

private theorem cycle_bound {i : EvenHoleThroughVertexInstance} {k : ℕ} (hk : 4 ≤ k)
    (f : SimpleGraph.cycleGraph k ↪g Graph i) : k ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have mem (a : Fin k) : (f a).val ∈ ends := by
    obtain ⟨b, hn⟩ : ∃ b : Fin k, Next k a b := by
      by_cases h : a.val + 1 < k
      · exact ⟨⟨_, h⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
    have h := (graph_iff (i := i) (f a) (f b)).mp
      (f.map_rel_iff.mpr ((cycle_iff hk a b).mpr (Or.inl hn)))
    rcases h.2 with h | h
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
  have hinj : Function.Injective (fun a : Fin k => (f a).val) :=
    Fin.val_injective.comp f.injective
  calc
    k = (Finset.univ.image fun a : Fin k => (f a).val).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ ends.toFinset.card := Finset.card_le_card (by
      intro v hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (mem a))
    _ ≤ ends.length := List.toFinset_card_le _
    _ = 2 * i.2.1.length := by simp [ends, two_mul]

/-! ### Checks on the original bit strings -/

private abbrev Bits := List Bool

-- All equality tests compare decoded values, not necessarily canonical binary payloads.
private def edgeMatches (c e : Bits) : Bool :=
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  let a := decodeNat (firstFrame c)
  let b := decodeNat (afterFrame c)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

private def joined (E a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) && anyF edgeMatches (delimit a ++ b) E

private def nextPos (k a b : Bits) : Bool :=
  decide (decodeNat a + 1 = decodeNat b) ||
    (decide (decodeNat a + 1 = decodeNat k) && decide (decodeNat b = 0))

-- The context contains k, E and the first row p.
private def compareRows (c q : Bits) : Bool :=
  let k := firstFrame c
  let E := firstFrame (afterFrame c)
  let p := afterFrame (afterFrame c)
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ==
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) &&
  (joined E (afterFrame p) (afterFrame q) ==
    (nextPos k (firstFrame p) (firstFrame q) || nextPos k (firstFrame q) (firstFrame p)))

private def follows (a q : Bits) : Bool := decide (decodeNat a + 1 = decodeNat (firstFrame q))

-- The context contains the instance, k and the table itself.
private def checkRow (c p : Bits) : Bool :=
  let x := firstFrame c
  let k := firstFrame (afterFrame c)
  let T := afterFrame (afterFrame c)
  decide (decodeNat (firstFrame p) < decodeNat k) &&
    (decide (decodeNat (afterFrame p) < decodeNat (firstFrame x)) &&
    ((decide (decodeNat (firstFrame p) + 1 = decodeNat k) || anyF follows (firstFrame p) T) &&
    allF compareRows (delimit k ++ (delimit (firstFrame (afterFrame x)) ++ p)) T))

private def atPosition (a p : Bits) : Bool := decide (decodeNat (firstFrame p) = decodeNat a)

private def hasVertex (v p : Bits) : Bool := decide (decodeNat (afterFrame p) = decodeNat v)

private def check (x k d T : Bits) : Bool :=
  decide (3 < decodeNat k) && (decide (decodeNat d + decodeNat d = decodeNat k) &&
    (anyF atPosition [] T && (anyF hasVertex (afterFrame (afterFrame x)) T &&
      allF checkRow (delimit x ++ (delimit k ++ T)) T)))

-- Replacing the designated vertex by n turns the input into an n-coloring instance.
private def colorCheck (x w : Bits) : Bool :=
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  gcCheck (delimit n ++ (delimit E ++ n)) w

private theorem colorCheck_eq {x : Bits} {i : EvenHoleThroughVertexInstance}
    (hx : bitDecode x = some i) (w : Bits) :
    colorCheck x w = match bitDecode (α := Pairs) w with
      | some cs => ok i.1 i.1 i.2.1 cs
      | none => false := by
  obtain ⟨n, E, v⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  have h : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [colorCheck, gcCheck, h]
  cases bitDecode (α := Pairs) w <;> rfl

private def verify (q : Bits × Bits) : Bool :=
  let w := afterFrame q.2
  let T := afterFrame (afterFrame w)
  (bitDecode (α := EvenHoleThroughVertexInstance) q.1).isSome &&
    (colorCheck q.1 (firstFrame q.2) && ((bitDecode (α := Pairs) T).isSome &&
      check q.1 (firstFrame w) (firstFrame (afterFrame w)) T))

private theorem fields {b : Bits} {p : ℕ × ℕ} (h : bitDecode b = some p) :
    decodeNat (firstFrame b) = p.1 ∧ decodeNat (afterFrame b) = p.2 := by
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact ⟨Option.some.inj hu, Option.some.inj hv⟩

private theorem exists_iff {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop}
    {c t : Bits} {T : Pairs} (ht : bitDecode t = some T)
    (h : ∀ b p, bitDecode b = some p → (P c b = true ↔ Q p)) :
    anyF P c t = true ↔ ∃ p ∈ T, Q p := by
  classical
  rw [anyF_decode ht (Q := fun p => decide (Q p)) (fun b p hb =>
    Bool.eq_iff_iff.mpr ((h b p hb).trans decide_eq_true_iff.symm))]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem forall_iff {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop}
    {c t : Bits} {T : Pairs} (ht : bitDecode t = some T)
    (h : ∀ b p, bitDecode b = some p → (P c b = true ↔ Q p)) :
    allF P c t = true ↔ ∀ p ∈ T, Q p := by
  classical
  rw [allF_decode ht (Q := fun p => decide (Q p)) (fun b p hb =>
    Bool.eq_iff_iff.mpr ((h b p hb).trans decide_eq_true_iff.symm))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem edge_iff {e : Bits} {E : Pairs} (he : bitDecode e = some E) (a b : Bits) :
    anyF edgeMatches (delimit a ++ b) e = true ↔
      (decodeNat a, decodeNat b) ∈ E ∨ (decodeNat b, decodeNat a) ∈ E := by
  rw [exists_iff he (Q := fun p => p = (decodeNat a, decodeNat b) ∨ p = (decodeNat b, decodeNat a))]
  · simp [and_or_left, exists_or]
  · intro u p hu
    simp only [edgeMatches, firstFrame_delimit, afterFrame_delimit, (fields hu).1, (fields hu).2,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

private theorem compare_iff {e u v : Bits} {E : Pairs} {p q : ℕ × ℕ}
    (he : bitDecode e = some E) (hu : bitDecode u = some p) (hv : bitDecode v = some q)
    (k : Bits) : compareRows (delimit k ++ (delimit e ++ u)) v = true ↔
      Compatible (decodeNat k) E p q := by
  have hb (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, hb,
    joined, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    edge_iff he, nextPos, decide_eq_true_eq, (fields hu).1, (fields hu).2, (fields hv).1,
    (fields hv).2, Compatible, Joined, Next]

private theorem check_iff {x t : Bits} {i : EvenHoleThroughVertexInstance} {T : Pairs}
    (hx : bitDecode x = some i) (ht : bitDecode t = some T) (k d : Bits) :
    check x k d t = true ↔ Valid i (decodeNat k) (decodeNat d) T := by
  obtain ⟨n, E, v⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hv⟩ := decode_pair_fields hr
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ev : decodeNat (afterFrame (afterFrame x)) = v := Option.some.inj hv
  simp only [check, Valid, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · refine exists_iff ht fun b p hb => ?_
    rw [atPosition, (fields hb).1, decide_eq_true_eq]
    rfl
  · refine exists_iff ht fun b p hb => ?_
    rw [hasVertex, (fields hb).2, ev, decide_eq_true_eq]
  · refine forall_iff ht fun b p hb => ?_
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, en, (fields hb).1, (fields hb).2]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (or_congr_right ?_) ?_
    · refine exists_iff ht fun u q hu => ?_
      rw [follows, (fields hb).1, (fields hu).1, decide_eq_true_eq]
    · exact forall_iff ht fun u q hu => compare_iff he hb hu k

/-! ### Polynomial time, including on malformed strings -/

private theorem polyNext {K A B : Bits → Bits} (hk : IsPolyTime K) (ha : IsPolyTime A)
    (hb : IsPolyTime B) : IsPolyTime fun s => nextPos (K s) (A s) (B s) :=
  combine Bool.or (polyNatAdd ha (polyConst [true]) hb)
    (combine Bool.and (polyNatAdd ha (polyConst [true]) hk) (polyNatEq hb (polyConst [])))

private theorem polyCompare : IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have k := F.comp F
  have E := (F.comp A).comp F
  have p := (F.comp A).comp A
  have a := p.comp A
  have b := A.comp A
  have edge : IsPolyTime fun s => edgeMatches (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have adj := combine Bool.and (polyNotB (polyNatEq a b)) (polyAnyF edge (polyPack a b) E)
  exact combine Bool.and
    (combine (· == ·) (polyNatEq (p.comp F) (A.comp F)) (polyNatEq a b))
    (combine (· == ·) adj (combine Bool.or (polyNext k (p.comp F) (A.comp F))
      (polyNext k (A.comp F) (p.comp F))))

private theorem polyRow : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x := F.comp F
  have k := (F.comp A).comp F
  have T := (F.comp A).comp A
  have succCheck : IsPolyTime fun s => follows (firstFrame s) (afterFrame s) :=
    polyNatAdd F (polyConst [true]) (A.comp F)
  exact combine Bool.and (polyNatLt (A.comp F) k) (combine Bool.and
    (polyNatLt (A.comp A) (x.comp F)) (combine Bool.and
      (combine Bool.or (polyNatAdd (A.comp F) (polyConst [true]) k)
        (polyAnyF succCheck (A.comp F) T))
      (polyAllF polyCompare (polyPack k (polyPack ((x.comp A).comp F) A)) T)))

private theorem polyCheck {X K D T : Bits → Bits} (hx : IsPolyTime X) (hk : IsPolyTime K)
    (hd : IsPolyTime D) (ht : IsPolyTime T) :
    IsPolyTime fun s => check (X s) (K s) (D s) (T s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have pos : IsPolyTime fun s => atPosition (firstFrame s) (afterFrame s) :=
    polyNatEq (A.comp F) F
  have vertex : IsPolyTime fun s => hasVertex (firstFrame s) (afterFrame s) :=
    polyNatEq (A.comp A) F
  exact combine Bool.and (polyNatLt (polyConst [true, true]) hk) (combine Bool.and
    (polyNatAdd hd hd hk) (combine Bool.and (polyAnyF pos (polyConst []) ht) (combine Bool.and
      (polyAnyF vertex ((hx.comp A).comp A) ht)
      (polyAllF polyRow (polyPack hx (polyPack hk ht)) ht))))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have cert := polyAfterFrame.comp unframe
  have w := cert.comp polyAfterFrame
  have rest := w.comp polyAfterFrame
  have t := rest.comp polyAfterFrame
  have pairs : PolyDecodable Pairs := polyDecodable_list (polyDecodable_prod
    polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable EvenHoleThroughVertexInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have n := x.comp polyFirstFrame
  have edges := (x.comp polyAfterFrame).comp polyFirstFrame
  have coloring := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack n (polyPack edges n)) (cert.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (inst _ x) (combine Bool.and coloring
    (combine Bool.and (pairs _ t)
      (polyCheck x (w.comp polyFirstFrame) (rest.comp polyFirstFrame) t)))
  refine polyFromRaw h fun q => ?_
  obtain ⟨u, v⟩ := q
  have enc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, verify, colorCheck,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### A short certificate and the membership theorem -/

private def certificate (cs : Pairs) (k d : ℕ) (T : Pairs) : Bits :=
  delimit (bitEncode cs) ++ (delimit (encodeNat k) ++ (delimit (encodeNat d) ++ bitEncode T))

private theorem table_length {i : EvenHoleThroughVertexInstance} {k : ℕ}
    (f : SimpleGraph.cycleGraph k ↪g Graph i) (hkn : k ≤ i.1) :
    (bitEncode (table f)).length ≤ k * (6 * i.1.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  apply le_trans (List.sum_le_length_nsmul _ (6 * i.1.size + 3) ?_)
  · simp only [List.length_map, table, List.length_ofFn, smul_eq_mul, le_refl]
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    have ha := Nat.size_le_size (a.isLt.le.trans hkn)
    have hb := Nat.size_le_size (f a).isLt.le
    dsimp only
    omega

private theorem short {i : EvenHoleThroughVertexInstance} {x : Bits} (hx : bitDecode x = some i)
    {cs : Pairs} (hlen : cs.length = i.2.1.length)
    (hcs : ∀ c ∈ cs, c.1 < 2 * i.2.1.length ∧ c.2 < 2 * i.2.1.length)
    {k d : ℕ} (hk : 4 ≤ k) (hd : k = d + d) (f : SimpleGraph.cycleGraph k ↪g Graph i) :
    (certificate cs k d (table f)).length ≤
      (Polynomial.C 40 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have he : i.2.1.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨n, E, v⟩ := i
    have h : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have hs := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [h] at hs
    have := length_frames x
    dsimp only
    omega
  have hkn : k ≤ i.1 := by simpa using Fintype.card_le_of_injective f f.injective
  have hks := (Nat.size_le_size hkn).trans hn
  have hds := (Nat.size_le_size (show d ≤ k by omega)).trans hks
  have hc := GraphColoring.Verification.witness_length_le cs (2 * i.2.1.length) hcs
  rw [hlen] at hc
  have h₁ := hc.trans (Nat.mul_le_mul he (show 6 * (2 * i.2.1.length) + 3 ≤
    12 * x.length + 3 by omega))
  have h₂ := (table_length f hkn).trans (Nat.mul_le_mul
    ((cycle_bound hk f).trans (Nat.mul_le_mul_left 2 he))
    (show 6 * i.1.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
  simp only [certificate, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **EVEN HOLE THROUGH A GIVEN VERTEX belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem evenHoleThroughVertex_mem_NP :
    evenHoleThroughVertexDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EvenHoleThroughVertexInstance) x with
  | none => simp [evenHoleThroughVertexDec, hx, verify]
  | some i =>
    simp only [evenHoleThroughVertexDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, k, hk, ⟨d, hd⟩, f, hv⟩
      have col : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
        simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype
      obtain ⟨cs, hc, hl, hb⟩ := GraphColoring.Verification.complete (K := i.1) hw.1 col
      refine ⟨certificate cs k d (table f), short hx hl hb hk hd f, ?_⟩
      simp only [verify, certificate, firstFrame_delimit, afterFrame_delimit, hx,
        colorCheck_eq hx, bitDecode_bitEncode, hc, Option.isSome_some, Bool.true_and]
      rw [check_iff hx (bitDecode_bitEncode (table f)), decode_encodeNat, decode_encodeNat]
      exact complete hk hd f hv
    · rintro ⟨w, -, hw⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hw
      obtain ⟨hg, ht, hc⟩ := hw
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
      obtain ⟨hv, hf⟩ := sound ((check_iff hx hT _ _).mp hc)
      refine ⟨⟨?_, hv⟩, hf⟩
      rw [colorCheck_eq hx] at hg
      cases hcs : bitDecode (α := Pairs) (firstFrame w) with
      | none => simp [hcs] at hg
      | some cs =>
        rw [hcs] at hg
        exact (GraphColoring.Verification.sound hg).1

end MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex
