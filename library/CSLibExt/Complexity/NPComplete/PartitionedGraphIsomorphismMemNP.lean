/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Logic.Equiv.Fintype

/-!
# PARTITIONED GRAPH ISOMORPHISM belongs to NP

The vertex counts and number of parts are binary. Listing a permutation of all vertices for
all parts could take exponentially many bits. Instead, for each edge of the first graph we
record its part and its image, in both orientations. Within a part, the first endpoints must
have the same equality pattern on the two sides. Reversal gives the same guarantee for every
endpoint. `Equiv.Perm.exists_extending_pair` then extends this correspondence to the isolated
vertices, even in an empty part. We check the vertex counts separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × Edge × Edge
private abbrev src (r : Row) := r.2.1
private abbrev tgt (r : Row) := r.2.2
private def rev (r : Row) : Row := (r.1, (src r).swap, (tgt r).swap)

private def compatible (r s : Row) : Bool :=
  if decide (r.1 = s.1) then
    decide ((src r).1 = (src s).1) == decide ((tgt r).1 = (tgt s).1)
  else !(decide (src r = src s) || decide (tgt r = tgt s))

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    ((src r = src s ∨ tgt r = tgt s) → r.1 = s.1) ∧
      (r.1 = s.1 → ((src r).1 = (src s).1 ↔ (tgt r).1 = (tgt s).1)) := by
  by_cases h : r.1 = s.1
  · simp only [compatible, h, decide_true, ↓reduceIte, beq_iff_eq, implies_true, true_and,
      true_implies]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  · simp [compatible, h, not_or]

private def side (f : Row → Edge) (E : List Edge) (L : List Row) : Bool :=
  E.all (fun e => L.any fun r => decide (f r = e)) &&
    L.all fun r => E.any fun e => decide (f r = e) || decide (f r = e.swap)

private def check (E F : List Edge) (K : ℕ) (L : List Row) : Bool :=
  side src E L && side tgt F L && L.all (fun r => decide (r.1 < K)) &&
    L.all (fun r => L.any fun s => decide (s = rev r)) &&
    L.all fun r => L.all (compatible r)

private theorem side_iff (f : Row → Edge) (E : List Edge) (L : List Row) :
    side f E L = true ↔ (∀ e ∈ E, ∃ r ∈ L, f r = e) ∧
      ∀ r ∈ L, f r ∈ E ∨ (f r).swap ∈ E := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨e, he, h | h⟩ <;> simp [h, he]
  · rintro (h | h)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr (Prod.swap_swap _).symm⟩

private theorem check_iff (E F : List Edge) (K : ℕ) (L : List Row) :
    check E F K L = true ↔ side src E L = true ∧ side tgt F L = true ∧
      (∀ r ∈ L, r.1 < K) ∧ (∀ r ∈ L, rev r ∈ L) ∧
      ∀ r ∈ L, ∀ s ∈ L, compatible r s = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    exists_eq_right, and_assoc]

/-! ## Reconstructing the spanning subgraphs -/

private def part (n : ℕ) (L : List Row) (f : Row → Edge) (k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ r ∈ L, r.1 = k ∧ f r = (x.val, y.val)

private theorem part_adj {n : ℕ} {L : List Row} (hr : ∀ r ∈ L, rev r ∈ L)
    {f : Row → Edge} (hs : ∀ r, f (rev r) = (f r).swap) {k : ℕ} {x y : Fin n} :
    (part n L f k).Adj x y ↔ x ≠ y ∧ ∃ r ∈ L, r.1 = k ∧ f r = (x.val, y.val) := by
  rw [part, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨r, h, hk, he⟩)
  · exact h
  · exact ⟨rev r, hr r h, hk, by rw [hs, he]; rfl⟩

private theorem partition {n K : ℕ} {E : List Edge} {L : List Row} {f : Row → Edge}
    (hs : ∀ r, f (rev r) = (f r).swap) (h : side f E L = true)
    (hk : ∀ r ∈ L, r.1 < K) (hr : ∀ r ∈ L, rev r ∈ L)
    (hu : ∀ r ∈ L, ∀ s ∈ L, f r = f s → r.1 = s.1) :
    (Pairwise fun k l : Fin K => Disjoint (part n L f k) (part n L f l)) ∧
      (⨆ k : Fin K, part n L f k) = Cslib.Complexity.Karp.edgeGraph n E := by
  obtain ⟨hc, he⟩ := (side_iff ..).mp h
  constructor
  · intro k l hne
    rw [SimpleGraph.disjoint_left]
    intro x y hxy hyx
    obtain ⟨-, r, h₁, hkr, hxr⟩ := (part_adj hr hs).mp hxy
    obtain ⟨-, s, h₂, hls, hxs⟩ := (part_adj hr hs).mp hyx
    exact hne (Fin.ext (hkr.symm.trans ((hu r h₁ s h₂ (hxr.trans hxs.symm)).trans hls)))
  · ext x y
    rw [SimpleGraph.iSup_adj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨k, hxy⟩
      obtain ⟨hne, r, h₁, -, hxr⟩ := (part_adj hr hs).mp hxy
      exact ⟨hne, by simpa only [hxr, Prod.swap_prod_mk] using he r h₁⟩
    · rintro ⟨hne, hxy | hyx⟩
      · obtain ⟨r, h₁, hxr⟩ := hc _ hxy
        exact ⟨⟨r.1, hk r h₁⟩, (part_adj hr hs).mpr ⟨hne, r, h₁, rfl, hxr⟩⟩
      · obtain ⟨r, h₁, hyr⟩ := hc _ hyx
        exact ⟨⟨r.1, hk r h₁⟩, ((part_adj hr hs).mpr ⟨hne.symm, r, h₁, rfl, hyr⟩).symm⟩

private theorem bounds_of_side {n : ℕ} {E : List Edge} {L : List Row} {f : Row → Edge}
    (hw : GraphColoring.WellFormed (n, E, n)) (h : side f E L = true) {r : Row} (hr : r ∈ L) :
    (f r).1 < n ∧ (f r).2 < n := by
  rcases ((side_iff ..).mp h).2 r hr with he | he
  · exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.1⟩
  · exact ⟨(hw.2 _ he).2.1, (hw.2 _ he).1⟩

private theorem check_sound {n K : ℕ} {E F : List Edge} {L : List Row}
    (hw : WellFormed (n, E, n, F, K)) (h : check E F K L = true) :
    PartitionedGraphIsomorphismFeasible (n, E, n, F, K) := by
  obtain ⟨hG, hH, hk, hr, hc⟩ := (check_iff ..).mp h
  have hpair := fun r h₁ s h₂ => (compatible_iff r s).mp (hc r h₁ s h₂)
  obtain ⟨hd, hu⟩ := partition (n := n) (fun _ => rfl) hG hk hr
    (fun r h₁ s h₂ he => (hpair r h₁ s h₂).1 (.inl he))
  obtain ⟨hd', hu'⟩ := partition (n := n) (fun _ => rfl) hH hk hr
    (fun r h₁ s h₂ he => (hpair r h₁ s h₂).1 (.inr he))
  refine ⟨fun k => part n L src k, fun k => part n L tgt k, hd, hu, hd', hu', ?_⟩
  intro k
  let D := {p : Fin n × Fin n // ∃ r ∈ L, r.1 = k.val ∧
    (src r).1 = p.1.val ∧ (tgt r).1 = p.2.val}
  have key (a b : D) : a.val.1 = b.val.1 ↔ a.val.2 = b.val.2 := by
    obtain ⟨r, h₁, hkr, hr₁, hr₂⟩ := a.property
    obtain ⟨s, h₂, hks, hs₁, hs₂⟩ := b.property
    rw [← Fin.val_inj, ← Fin.val_inj (a := a.val.2), ← hr₁, ← hr₂, ← hs₁, ← hs₂]
    exact (hpair r h₁ s h₂).2 (hkr.trans hks.symm)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun p : D => p.val.1) (fun p => p.val.2)
    (fun a b ha => Subtype.ext (Prod.ext ha ((key a b).mp ha)))
    (fun a b ha => Subtype.ext (Prod.ext ((key a b).mpr ha) ha))
  have image (r : Row) (h₁ : r ∈ L) (hkr : r.1 = k.val) (x : Fin n) (hx : (src r).1 = x.val) :
      (tgt r).1 = (σ x).val := by
    have hb := (bounds_of_side (n := n) hw.2.1 hH h₁).1
    exact congrArg Fin.val (hσ ⟨(x, ⟨(tgt r).1, hb⟩), r, h₁, hkr, hx, rfl⟩).symm
  refine ⟨⟨σ, ?_⟩⟩
  intro x y
  change (part n L tgt k).Adj (σ x) (σ y) ↔ (part n L src k).Adj x y
  rw [part_adj hr (fun _ => rfl), part_adj hr (fun _ => rfl), σ.injective.ne_iff]
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun h₁ =>
    and_congr_right fun hkr => ?_
  obtain ⟨ha, hb⟩ := bounds_of_side (n := n) hw.1 hG h₁
  let a : Fin n := ⟨(src r).1, ha⟩
  let b : Fin n := ⟨(src r).2, hb⟩
  have he : tgt r = ((σ a).val, (σ b).val) :=
    Prod.ext (image r h₁ hkr a rfl) (image (rev r) (hr _ h₁) hkr b rfl)
  rw [he]
  change _ ↔ (a.val, b.val) = (x.val, y.val)
  simp only [Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]

/-! ## A short list of rows from a partition -/

private theorem listed_adj {n : ℕ} {E : List Edge} (hw : GraphColoring.WellFormed (n, E, n))
    (e : Edge) (he : e ∈ E) : ∃ x y : Fin n, (x.val, y.val) = e ∧
      (Cslib.Complexity.Karp.edgeGraph n E).Adj x y := by
  obtain ⟨hx, hy, hne, -⟩ := hw.2 e he
  exact ⟨⟨e.1, hx⟩, ⟨e.2, hy⟩, rfl, fun h => hne (congrArg Fin.val h), Or.inl he⟩

private theorem check_complete {n K : ℕ} {E F : List Edge}
    (hw : WellFormed (n, E, n, F, K)) (hf : PartitionedGraphIsomorphismFeasible (n, E, n, F, K)) :
    ∃ L : List Row, L.length = 2 * E.length ∧ check E F K L = true := by
  classical
  obtain ⟨G, H, hd, hu, hd', hu', hi⟩ := hf
  change (⨆ k : Fin K, G k) = Cslib.Complexity.Karp.edgeGraph n E at hu
  change (⨆ k : Fin K, H k) = Cslib.Complexity.Karp.edgeGraph n F at hu'
  let σ : ∀ k : Fin K, G k ≃g H k := fun k => (hi k).some
  let row (k : Fin K) (x y : Fin n) : Row := (k.val, (x.val, y.val), ((σ k x).val, (σ k y).val))
  let good (r : Row) := ∃ (k : Fin K) (x y : Fin n), (G k).Adj x y ∧ r = row k x y
  have pick (e : {e // e ∈ E}) : ∃ r, good r ∧ src r = e.val := by
    obtain ⟨x, y, he, hxy⟩ := listed_adj (n := n) hw.1 _ e.property
    rw [← hu, SimpleGraph.iSup_adj] at hxy
    obtain ⟨k, h⟩ := hxy
    exact ⟨row k x y, ⟨k, x, y, h, rfl⟩, he⟩
  choose f hgood hsrc using pick
  let A := E.attach.map f
  let L := A ++ A.map rev
  have hrev (r : Row) (hr : r ∈ L) : rev r ∈ L := by
    rcases List.mem_append.mp hr with ha | ha
    · exact List.mem_append_right _ (List.mem_map_of_mem ha)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact List.mem_append_left _ hs
  have valid (r : Row) (hr : r ∈ L) : good r := by
    rcases List.mem_append.mp hr with ha | ha
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
      exact hgood e
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      obtain ⟨k, x, y, h, he⟩ := hgood e
      exact ⟨k, y, x, h.symm, by rw [he]; rfl⟩
  have covers (e : Edge) (he : e ∈ E) : ∃ r ∈ L, src r = e :=
    ⟨f ⟨e, he⟩, List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach _ _)), hsrc _⟩
  have unique {k l : Fin K} {x y : Fin n} (h : (G k).Adj x y) (h' : (G l).Adj x y) : k = l :=
    Classical.byContradiction fun hne => SimpleGraph.disjoint_left.mp (hd hne) x y h h'
  have allRows (k : Fin K) (x y : Fin n) (h : (G k).Adj x y) : row k x y ∈ L := by
    have ha := (le_iSup G k : G k ≤ ⨆ l, G l) h
    rw [hu, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    have hex : ∃ r ∈ L, src r = (x.val, y.val) := by
      rcases ha.2 with he | he
      · exact covers _ he
      · obtain ⟨r, hr, he'⟩ := covers _ he
        exact ⟨rev r, hrev _ hr, by change (src r).swap = _; rw [he']; rfl⟩
    obtain ⟨r, hr, he⟩ := hex
    obtain ⟨l, a, b, hab, rfl⟩ := valid r hr
    simp only [src, row, Prod.mk.injEq, Fin.val_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    rwa [unique h hab]
  refine ⟨L, by simp [L, A, two_mul], (check_iff ..).mpr
    ⟨(side_iff ..).mpr ⟨covers, ?_⟩, (side_iff ..).mpr ⟨?_, ?_⟩, ?_, hrev, ?_⟩⟩
  · intro r hr
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    have ha := (le_iSup G k : G k ≤ ⨆ l, G l) h
    rw [hu, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    exact ha.2
  · intro e he
    obtain ⟨u, v, huv, h⟩ := listed_adj (n := n) hw.2.1 e he
    rw [← hu', SimpleGraph.iSup_adj] at h
    obtain ⟨k, hk⟩ := h
    obtain ⟨x, rfl⟩ := (σ k).surjective u
    obtain ⟨y, rfl⟩ := (σ k).surjective v
    exact ⟨_, allRows k x y ((σ k).map_adj_iff.mp hk), huv⟩
  · intro r hr
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    have ha := (le_iSup H k : H k ≤ ⨆ l, H l) ((σ k).map_adj_iff.mpr h)
    rw [hu', Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    exact ha.2
  · intro r hr
    obtain ⟨k, x, y, -, rfl⟩ := valid r hr
    exact k.isLt
  · intro r hr s hs
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    obtain ⟨l, a, b, h', rfl⟩ := valid s hs
    rw [compatible_iff]
    simp only [src, tgt, row, Prod.mk.injEq, Fin.val_inj]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hx, hy⟩)
      · exact unique h h'
      · by_contra hne
        have hh := (σ k).map_adj_iff.mpr h
        rw [hx, hy] at hh
        exact SimpleGraph.disjoint_left.mp (hd' hne) _ _ hh ((σ l).map_adj_iff.mpr h')
    · rintro rfl
      exact (σ k).injective.eq_iff.symm

/-! ## Reading the input and certificate

Use the graph coloring verifier with every vertex colored by its own number. Its certificate
is then the edge list itself. This checks well-formedness without a second witness.
-/

private abbrev Bits := List Bool

private def graphCheck (n e : Bits) : Bool :=
  gcCheck (delimit n ++ (delimit e ++ n)) e

private theorem graphCheck_iff {n e : Bits} {E : List Edge} (he : bitDecode e = some E) :
    graphCheck n e = true ↔ GraphColoring.WellFormed (decodeNat n, E, decodeNat n) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit n ++ (delimit e ++ n)) = some (decodeNat n, E, decodeNat n) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, Top.decode_nat,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, he,
      Option.map_some]
  simp only [graphCheck, gcCheck, hd, he]
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have hrec := recs_map E id
  rw [List.map_id] at hrec
  simp only [ok, hrec, id_eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨em _, ?_⟩, hw.1.imp_of_mem ?_⟩
  · intro e he'
    obtain ⟨ha, hb, hne, -⟩ := hw.2 e he'
    exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hne, hne⟩
  · intro a b ha hb hne
    refine (pairOk_iff ..).mpr ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    apply (hw.2 b hb).2.2.2
    rwa [show (b.2, b.1) = a from Prod.ext h.1.symm h.2.symm]

private def edge (s : Bits) : Edge := (decodeNat (firstFrame s), decodeNat (afterFrame s))
private def left (s : Bits) := firstFrame (afterFrame s)
private def right (s : Bits) := afterFrame (afterFrame s)
private def readRow (s : Bits) : Row := (decodeNat (firstFrame s), edge (left s), edge (right s))

private theorem edge_eq {s : Bits} {e : Edge} (h : bitDecode s = some e) : edge s = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readRow_eq {s : Bits} {r : Row} (h : bitDecode s = some r) : readRow s = r := by
  obtain ⟨k, a, b⟩ := r
  obtain ⟨hk, hab⟩ := decode_pair_fields h
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  exact Prod.ext (Option.some.inj hk) (Prod.ext (edge_eq ha) (edge_eq hb))

private def sideRaw (p : Bits → Bits) (e w : Bits) : Bool :=
  allF (fun l a => anyF (fun b r => decide (edge (p r) = edge b)) a l) w e &&
    allF (fun l r => anyF (fun b a => decide (edge b = edge a) ||
      decide (edge b = (edge a).swap)) (p r) l) e w

private theorem sideRaw_eq (p : Bits → Bits) (f : Row → Edge)
    (hp : ∀ r, edge (p r) = f (readRow r)) {e w : Bits} {E : List Edge} {L : List Row}
    (he : bitDecode e = some E) (hw : bitDecode w = some L) : sideRaw p e w = side f E L := by
  unfold sideRaw side
  congr 1
  · apply allF_decode he
    intro a b ha
    apply anyF_decode hw
    intro s r hs
    rw [hp, readRow_eq hs, edge_eq ha]
  · apply allF_decode hw
    intro s r hs
    apply anyF_decode he
    intro a b ha
    rw [hp, readRow_eq hs, edge_eq ha]

private def checkRaw (e f k w : Bits) : Bool :=
  sideRaw left e w && sideRaw right f w &&
    allF (fun b r => decide (decodeNat (firstFrame r) < decodeNat b)) k w &&
    allF (fun l r => anyF (fun a b => decide (readRow b = rev (readRow a))) r l) w w &&
    allF (fun l r => allF (fun a b => compatible (readRow a) (readRow b)) r l) w w

private theorem checkRaw_eq {e f w : Bits} (k : Bits) {E F : List Edge} {L : List Row}
    (he : bitDecode e = some E) (hf : bitDecode f = some F) (hw : bitDecode w = some L) :
    checkRaw e f k w = check E F (decodeNat k) L := by
  unfold checkRaw check
  rw [sideRaw_eq left src (fun _ => rfl) he hw, sideRaw_eq right tgt (fun _ => rfl) hf hw]
  congr 1
  · congr 1
    · congr 1
      apply allF_decode hw
      intro a r ha
      change decide ((readRow a).1 < _) = _
      rw [readRow_eq ha]
    · apply allF_decode hw
      intro a r ha
      apply anyF_decode hw
      intro b s hb
      rw [readRow_eq ha, readRow_eq hb]
  · apply allF_decode hw
    intro a r ha
    apply allF_decode hw
    intro b s hb
    rw [readRow_eq ha, readRow_eq hb]

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let y := right x
  (bitDecode (α := PartitionedGraphIsomorphismInstance) x).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    graphCheck (firstFrame x) (left x) && graphCheck (firstFrame y) (left y) &&
    decide (decodeNat (firstFrame x) = decodeNat (firstFrame y)) &&
    !decide (decodeNat (right y) = decodeNat []) &&
    checkRaw (left x) (left y) (right y) q.2

private theorem verify_iff {x w : Bits} {n m K : ℕ} {E F : List Edge} {L : List Row}
    (hx : bitDecode x = some (n, E, m, F, K)) (hw : bitDecode w = some L) :
    verify (x, w) = true ↔ WellFormed (n, E, m, F, K) ∧ n = m ∧ check E F K L = true := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hm, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hf, hk⟩ := decode_pair_fields h₃
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have em' : decodeNat (firstFrame (right x)) = m := Option.some.inj hm
  have ek : decodeNat (right (right x)) = K := Option.some.inj hk
  change bitDecode (left x) = some E at he
  change bitDecode (left (right x)) = some F at hf
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    graphCheck_iff he, graphCheck_iff hf, checkRaw_eq _ he hf hw, en, em', ek,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  change (((GraphColoring.WellFormed (n, E, n) ∧ GraphColoring.WellFormed (m, F, m)) ∧ n = m) ∧
    K ≠ 0) ∧ _ ↔ _
  rw [← Nat.pos_iff_ne_zero]
  unfold WellFormed GraphColoring.WellFormed
  dsimp only
  tauto

/-! ## Polynomial time on arbitrary bit strings -/

private theorem polyLeft : IsPolyTime left := polyAfterFrame.comp polyFirstFrame
private theorem polyRight : IsPolyTime right := polyAfterFrame.comp polyAfterFrame

private theorem polyEdgeEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (edge (a s) = edge (b s)) := by
  simp only [edge, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polySwapEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (edge (a s) = (edge (b s)).swap) := by
  simp only [edge, Prod.swap_prod_mk, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyAfterFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyFirstFrame))

private theorem polySide {p e w : Bits → Bits} (hp : IsPolyTime p) (he : IsPolyTime e)
    (hw : IsPolyTime w) : IsPolyTime fun s => sideRaw p (e s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  unfold sideRaw
  apply combine Bool.and
  · apply polyAllF _ hw he
    exact polyAnyF (P := fun b r => decide (edge (p r) = edge b))
      (polyEdgeEq (ha.comp hp) hf) ha hf
  · apply polyAllF _ he hw
    exact polyAnyF (P := fun b a => decide (edge b = edge a) || decide (edge b = (edge a).swap))
      (combine Bool.or (polyEdgeEq hf ha) (polySwapEq hf ha)) (ha.comp hp) hf

private theorem polyRev : IsPolyTime fun s =>
    decide (readRow (afterFrame s) = rev (readRow (firstFrame s))) := by
  simp only [readRow, rev, src, tgt, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq polyLeft (polyFirstFrame.comp polyFirstFrame))
    (combine Bool.and (polySwapEq (polyAfterFrame.comp polyLeft) (polyFirstFrame.comp polyLeft))
      (polySwapEq (polyAfterFrame.comp polyRight) (polyFirstFrame.comp polyRight)))

private theorem polyCompatible : IsPolyTime fun s =>
    compatible (readRow (firstFrame s)) (readRow (afterFrame s)) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  exact polyIteB (polyNatEq (hf.comp hf) (ha.comp hf))
    (combine (· == ·) (polyNatEq ((hf.comp polyLeft).comp hf) ((ha.comp polyLeft).comp hf))
      (polyNatEq ((hf.comp polyRight).comp hf) ((ha.comp polyRight).comp hf)))
    (polyNotB (combine Bool.or (polyEdgeEq (hf.comp polyLeft) (ha.comp polyLeft))
      (polyEdgeEq (hf.comp polyRight) (ha.comp polyRight))))

private theorem polyCheck {e f k w : Bits → Bits}
    (he : IsPolyTime e) (hf : IsPolyTime f) (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (e s) (f s) (k s) (w s) := by
  have hrev : IsPolyTime fun s => allF
      (fun l r => anyF (fun a b => decide (readRow b = rev (readRow a))) r l) (w s) (w s) := by
    apply polyAllF _ hw hw
    exact polyAnyF (P := fun a b => decide (readRow b = rev (readRow a)))
      polyRev polyAfterFrame polyFirstFrame
  have hc : IsPolyTime fun s => allF
      (fun l r => allF (fun a b => compatible (readRow a) (readRow b)) r l) (w s) (w s) := by
    apply polyAllF _ hw hw
    exact polyAllF (P := fun a b => compatible (readRow a) (readRow b))
      polyCompatible polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polySide polyLeft he hw) (polySide polyRight hf hw))
    (polyAllF (P := fun b r => decide (decodeNat (firstFrame r) < decodeNat b))
      (polyNatLt polyLeft polyFirstFrame) hk hw)) hrev) hc

private theorem polyGraphCheck {n e : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e) :
    IsPolyTime fun s => graphCheck (n s) (e s) :=
  (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hy := hx.comp polyRight
  have hn := hx.comp polyFirstFrame
  have hm := hy.comp polyFirstFrame
  have he := hx.comp polyLeft
  have hf := hy.comp polyLeft
  have hk := hy.comp polyRight
  have hp : PolyDecodable Edge := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list hp
  have hi : PolyDecodable PartitionedGraphIsomorphismInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl polyDecodable_nat)))
  have hc : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp hp))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyGraphCheck hn he))
    (polyGraphCheck hm hf)) (polyNatEq hn hm))
    (polyNotB (polyNatEq hk (Complexity.KeyTheorems.PHCollapse.polyConst []))))
    (polyCheck he hf hk hw)
  refine Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ## Bounding the certificate in terms of the original encoding -/

private theorem length_rows (M : ℕ) (L : List Row)
    (hb : ∀ r ∈ L, r.1.size ≤ M ∧ (src r).1.size ≤ M ∧ (src r).2.size ≤ M ∧
      (tgt r).1.size ≤ M ∧ (tgt r).2.size ≤ M) :
    (bitEncode L).length ≤ L.length * (22 * M + 11) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons r L ih =>
    have h := hb r List.mem_cons_self
    have ht := ih fun s hs => hb s (List.mem_cons_of_mem _ hs)
    change (delimit (delimit (bitEncode r.1) ++
      (delimit (bitEncode (src r)) ++ bitEncode (tgt r))) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem short {x : Bits} {n K : ℕ} {E F : List Edge} {L : List Row}
    (hx : bitDecode x = some (n, E, n, F, K)) (hw : WellFormed (n, E, n, F, K))
    (hl : L.length = 2 * E.length) (hc : check E F K L = true) :
    (bitEncode L).length ≤ (Polynomial.C 66 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hs (p : Bits) {a : ℕ} (ha : bitDecode p = some a) (hp : p.length ≤ x.length) :
      a.size ≤ x.length + 1 := by
    have he : decodeNat p = a := Option.some.inj ha
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (Nat.succ_le_succ hp)
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨-, h₃⟩ := decode_pair_fields h₂
  obtain ⟨-, hk⟩ := decode_pair_fields h₃
  have sn := hs _ hn (by have := length_frames x; omega)
  have sk := hs _ hk (((length_afterFrame_le _).trans (length_afterFrame_le _)).trans
    ((length_afterFrame_le _).trans (length_afterFrame_le _)))
  obtain ⟨hg, hh, hK, -⟩ := (check_iff ..).mp hc
  refine (length_rows (x.length + 1) L ?_).trans ?_
  · intro r hr
    obtain ⟨ha, hb⟩ := bounds_of_side (n := n) hw.1 hg hr
    obtain ⟨hu, hv⟩ := bounds_of_side (n := n) hw.2.1 hh hr
    exact ⟨(Nat.size_le_size (hK r hr).le).trans sk, (Nat.size_le_size ha.le).trans sn,
      (Nat.size_le_size hb.le).trans sn, (Nat.size_le_size hu.le).trans sn,
      (Nat.size_le_size hv.le).trans sn⟩
  · rw [hl]
    have he := decoded_middle_list_length_le hx
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

/-- **PARTITIONED GRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionedGraphIsomorphism_mem_NP :
    partitionedGraphIsomorphismDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 66 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionedGraphIsomorphismInstance) x with
  | none => simp [partitionedGraphIsomorphismDec, hx, verify]
  | some i =>
    obtain ⟨n, E, m, F, K⟩ := i
    simp only [partitionedGraphIsomorphismDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have he : n = m := by
        obtain ⟨G, H, -, -, -, -, hi⟩ := hf
        obtain ⟨σ⟩ := hi ⟨0, hw.2.2⟩
        exact Fin.equiv_iff_eq.mp ⟨σ.toEquiv⟩
      subst m
      obtain ⟨L, hl, hc⟩ := check_complete hw hf
      exact ⟨bitEncode L, short hx hw hl hc, (verify_iff hx (bitDecode_bitEncode L)).mpr
        ⟨hw, rfl, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some L =>
        obtain ⟨h, rfl, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨h, check_sound h hc⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
