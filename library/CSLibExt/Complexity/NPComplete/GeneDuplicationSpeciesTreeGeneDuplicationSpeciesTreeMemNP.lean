/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs
import CSLibExt.Bioinformatics.Phylogenetics.Splits
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Gene duplication belongs to NP

`geneDuplicationSpeciesTree_mem_NP` uses a species hierarchy and a list covering the
duplications, indexed by gene-tree occurrence. Nested polynomial-time scans check hierarchy
validity and duplication coverage. Species occurrence bounds the size of the hierarchy.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (unframeBits unframeBits_encode polyBlocks)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (comp)

private abbrev Bits := List Bool

/-- A polynomial-time reader, with its specification on any decodable payload. -/
private structure Field {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

/-- A polynomial-time test, with its specification on any decodable payload. -/
private structure Test {α : Type} [BitstringEncoding α] (p : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → (run s = true ↔ p a)

section Combinators

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem decodePacket {s t : Bits} {a : α} {b : β}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hs, ht]

private def Field.input : Field (id : α → α) :=
  ⟨id, polyDecode polyEncode, fun h => h⟩

private def Field.literal (b : β) : Field (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def Field.left {f : α → β × γ} (r : Field f) : Field (fun a => (f a).1) :=
  ⟨fun s => firstFrame (r.run s), r.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (r.spec h)).1⟩

private def Field.right {f : α → β × γ} (r : Field f) : Field (fun a => (f a).2) :=
  ⟨fun s => afterFrame (r.run s), r.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (r.spec h)).2⟩

private def Field.pair {f : α → β} {g : α → γ} (r : Field f) (t : Field g) :
    Field (fun a => (f a, g a)) :=
  ⟨fun s => delimit (r.run s) ++ t.run s, polyPack r.poly t.poly,
    fun h => decodePacket (r.spec h) (t.spec h)⟩

private theorem natValue {s : Bits} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

private def Field.next {f : α → ℕ} (r : Field f) : Field (fun a => f a + 1) :=
  ⟨fun s => encodeNat (decodeNat (r.run s) + decodeNat [true]),
    polyEncodeAdd r.poly (polyConst [true]), fun h => by
      rw [natValue (r.spec h)]
      exact bitDecode_bitEncode _⟩

private def Field.entry {f : α → List β} {j : α → ℕ} (r : Field f) (i : Field j)
    (fallback : β) : Field (fun a => (f a).getD (j a) fallback) := by
  refine ⟨fun s => if frameLt (i.run s) (r.run s) then frameAt (i.run s) (r.run s)
    else bitEncode fallback, polyIte (polyFrameLt i.poly r.poly)
      (polyFrameAt i.poly r.poly) (polyConst _), ?_⟩
  intro s a h
  have hi := natValue (i.spec h)
  rw [frameLt_decode (r.spec h), hi]
  by_cases hj : j a < (f a).length
  · have hr := frameAt_decode (r.spec h) (j := i.run s) (by simpa only [hi] using hj)
    rw [ite_eq_left (decide_eq_true hj), List.getD_eq_getElem _ _ hj]
    simpa only [hi] using hr
  · rw [ite_eq_right (by simpa using hj), List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    exact bitDecode_bitEncode fallback

private def Test.restate {p q : α → Prop} (t : Test p) (h : ∀ a, p a ↔ q a) : Test q :=
  ⟨t.run, t.poly, fun ha => (t.spec ha).trans (h _)⟩

private def Test.on {f : α → β} {p : β → Prop} (t : Test p) (r : Field f) :
    Test (fun a => p (f a)) :=
  ⟨fun s => t.run (r.run s), r.poly.comp t.poly, fun h => t.spec (r.spec h)⟩

private def Test.both {p q : α → Prop} (l : Test p) (r : Test q) :
    Test (fun a => p a ∧ q a) :=
  ⟨fun s => l.run s && r.run s,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and l.poly r.poly,
    fun h => by rw [Bool.and_eq_true, l.spec h, r.spec h]⟩

private def Test.either {p q : α → Prop} (l : Test p) (r : Test q) :
    Test (fun a => p a ∨ q a) :=
  ⟨fun s => l.run s || r.run s,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or l.poly r.poly,
    fun h => by rw [Bool.or_eq_true, l.spec h, r.spec h]⟩

private def Test.neg {p : α → Prop} (t : Test p) : Test (fun a => ¬ p a) :=
  ⟨fun s => !t.run s, polyNotB t.poly,
    fun h => by
      rw [← t.spec h]
      cases t.run _ <;> decide⟩

private def Test.truth : Test (fun _ : α => True) :=
  ⟨fun _ => true, polyHead (polyConst [true]), fun _ => by simp⟩

private def Test.eqNat {f g : α → ℕ} (r : Field f) (t : Field g) :
    Test (fun a => f a = g a) :=
  ⟨fun s => decide (decodeNat (r.run s) = decodeNat (t.run s)), polyNatEq r.poly t.poly,
    fun h => by simp [natValue (r.spec h), natValue (t.spec h)]⟩

private def Test.ltNat {f g : α → ℕ} (r : Field f) (t : Field g) :
    Test (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (r.run s) < decodeNat (t.run s)), polyNatLt r.poly t.poly,
    fun h => by simp [natValue (r.spec h), natValue (t.spec h)]⟩

private def Test.ltLength {f : α → ℕ} {g : α → List β} (r : Field f) (t : Field g) :
    Test (fun a => f a < (g a).length) :=
  ⟨fun s => frameLt (r.run s) (t.run s), polyFrameLt r.poly t.poly,
    fun h => by rw [frameLt_decode (t.spec h), natValue (r.spec h), decide_eq_true_eq]⟩

open Classical in
private def Test.every {f : α → List β} {p : α × β → Prop}
    (r : Field f) (t : Test p) :
    Test (fun a => ∀ b ∈ f a, p (a, b)) := by
  let run := fun c b => t.run (delimit c ++ b)
  have hp : IsPolyTime (fun s => run (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp t.poly
  refine ⟨fun s => allF run s (r.run s), polyAllF hp (polyDecode polyEncode) r.poly, ?_⟩
  intro s a h
  have he : ∀ b v, bitDecode b = some v → run s b = decide (p (a, v)) := by
    intro b v hb
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using t.spec (decodePacket h hb)
  rw [allF_decode (r.spec h) he]
  simp

open Classical in
private def Test.existsIn {f : α → List β} {p : α × β → Prop}
    (r : Field f) (t : Test p) :
    Test (fun a => ∃ b ∈ f a, p (a, b)) := by
  let run := fun c b => t.run (delimit c ++ b)
  have hp : IsPolyTime (fun s => run (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp t.poly
  refine ⟨fun s => anyF run s (r.run s), polyAnyF hp (polyDecode polyEncode) r.poly, ?_⟩
  intro s a h
  have he : ∀ b v, bitDecode b = some v → run s b = decide (p (a, v)) := by
    intro b v hb
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using t.spec (decodePacket h hb)
  rw [anyF_decode (r.spec h) he]
  simp

private def Test.implies {p q : α → Prop} (l : Test p) (r : Test q) :
    Test (fun a => p a → q a) :=
  (l.neg.either r).restate fun a =>
    ⟨fun h ha => h.resolve_left (fun hn => hn ha), fun h =>
      Classical.em (p a) |>.elim (fun hp => Or.inr (h hp)) Or.inl⟩

end Combinators

private abbrev Cluster := List ℕ
private abbrev Family := List Cluster

private def clusterFamily (h : Family) : Finset (Finset ℕ) :=
  (h.map List.toFinset).toFinset

private theorem cluster_mem {h : Family} {C : Finset ℕ} :
    C ∈ clusterFamily h ↔ ∃ c ∈ h, c.toFinset = C := by
  simp [clusterFamily]

private def memberTest : Test (fun z : ℕ × Cluster => z.1 ∈ z.2) :=
  (Test.existsIn Field.input.right (Test.eqNat Field.input.left.left Field.input.right)).restate
    fun _ => by simp [eq_comm]

private def subsetTest :
    Test (fun z : Cluster × Cluster => z.1.toFinset ⊆ z.2.toFinset) :=
  (Test.every Field.input.left (memberTest.on
    (Field.input.right.pair Field.input.left.right))).restate
    fun _ => by simp [Finset.subset_iff]

private def equalityTest :
    Test (fun z : Cluster × Cluster => z.1.toFinset = z.2.toFinset) :=
  (subsetTest.both (subsetTest.on (Field.input.right.pair Field.input.left))).restate
    fun _ => ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => by simp [h]⟩

private def properTest :
    Test (fun z : Cluster × Cluster => z.1.toFinset ⊂ z.2.toFinset) :=
  (subsetTest.both equalityTest.neg).restate fun _ => Finset.ssubset_iff_subset_ne.symm

private def nonemptyTest : Test (fun c : Cluster => c.toFinset.Nonempty) :=
  (Test.existsIn Field.input Test.truth).restate fun _ => by simp [Finset.Nonempty]

private def singletonTest : Test (fun z : ℕ × Cluster => z.2.toFinset = {z.1}) :=
  (memberTest.both (Test.every Field.input.right
    (Test.eqNat Field.input.right Field.input.left.left))).restate fun z => by
    constructor
    · intro h
      ext x
      simp only [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨h.2 x, fun hx => hx ▸ h.1⟩
    · intro h
      have mem (x : ℕ) : x ∈ z.2 ↔ x = z.1 := by
        rw [← List.mem_toFinset, h, Finset.mem_singleton]
      exact ⟨(mem _).mpr rfl, fun x => (mem x).mp⟩

private def disjointTest :
    Test (fun z : Cluster × Cluster => Disjoint z.1.toFinset z.2.toFinset) :=
  (Test.every Field.input.left
    (memberTest.on (Field.input.right.pair Field.input.left.right)).neg).restate
    fun _ => by simp [Finset.disjoint_left]

private def splitTest : Test (fun z : Cluster × Cluster × Cluster =>
    Disjoint z.2.1.toFinset z.2.2.toFinset ∧ z.2.1.toFinset ∪ z.2.2.toFinset = z.1.toFinset) :=
  (disjointTest.on Field.input.right |>.both
    (subsetTest.on (Field.input.right.left.pair Field.input.left) |>.both
      (subsetTest.on (Field.input.right.right.pair Field.input.left) |>.both
        (Test.every Field.input.left
          ((memberTest.on (Field.input.right.pair Field.input.left.right.left)).either
            (memberTest.on (Field.input.right.pair Field.input.left.right.right))))))).restate
    fun z => by
      simp only [id_eq, ← List.mem_toFinset, ← Finset.mem_union]
      constructor
      · rintro ⟨hd, hD, hE, hC⟩
        exact ⟨hd, Finset.Subset.antisymm (Finset.union_subset hD hE) (fun _ hx => hC _ hx)⟩
      · rintro ⟨hd, he⟩
        rw [← he]
        exact ⟨hd, Finset.subset_union_left, Finset.subset_union_right, fun _ hx => hx⟩

/-- An enumerated range contains zero when positive, stays inside its bound, and is closed under
successors inside the bound. Repeated entries are allowed. -/
private def rangeRules (n : ℕ) (xs : Cluster) : Prop :=
  (0 < n → 0 ∈ xs) ∧ ∀ x ∈ xs, x < n ∧ (x + 1 < n → x + 1 ∈ xs)

private theorem rangeRules_iff (n : ℕ) (xs : Cluster) :
    rangeRules n xs ↔ xs.toFinset = Finset.range n := by
  constructor
  · intro h
    have covered (x : ℕ) : x < n → x ∈ xs := by
      induction x with
      | zero => exact h.1
      | succ x ih =>
        intro hx
        exact (h.2 x (ih (by omega))).2 hx
    ext x
    simp only [List.mem_toFinset, Finset.mem_range]
    exact ⟨fun hx => (h.2 x hx).1, covered x⟩
  · intro h
    have hx (x : ℕ) : x ∈ xs ↔ x < n := by
      rw [← List.mem_toFinset, h, Finset.mem_range]
    exact ⟨(hx 0).mpr, fun x hmem => ⟨(hx x).mp hmem, (hx (x + 1)).mpr⟩⟩

private def rangeTest {α : Type} [BitstringEncoding α] {bound : α → ℕ}
    (lt : Test (fun z : α × ℕ => z.2 < bound z.1)) :
    Test (fun z : α × Cluster => z.2.toFinset = Finset.range (bound z.1)) :=
  ((lt.on (Field.input.left.pair (Field.literal 0))).implies
    (memberTest.on ((Field.literal 0).pair Field.input.right)) |>.both
    (Test.every Field.input.right
      ((lt.on (Field.input.left.left.pair Field.input.right)).both
        ((lt.on (Field.input.left.left.pair Field.input.right.next)).implies
          (memberTest.on (Field.input.right.next.pair Field.input.left.right)))))).restate
    fun z => rangeRules_iff (bound z.1) z.2

private def laminarTest : Test (fun z : Cluster × Cluster =>
    z.1.toFinset ⊆ z.2.toFinset ∨ z.2.toFinset ⊆ z.1.toFinset ∨
      Disjoint z.1.toFinset z.2.toFinset) :=
  subsetTest.either ((subsetTest.on (Field.input.right.pair Field.input.left)).either disjointTest)

private def canSplitTest : Test (fun z : Family × Cluster =>
    ∃ D ∈ clusterFamily z.1, ∃ E ∈ clusterFamily z.1,
      Disjoint D E ∧ D ∪ E = z.2.toFinset) :=
  (Test.existsIn Field.input.left (Test.existsIn Field.input.left.left
    (splitTest.on (Field.input.left.left.right.pair
      (Field.input.left.right.pair Field.input.right))))).restate
    fun _ => by simp [clusterFamily]

private def smallClusterTest : Test (fun c : Cluster => c.toFinset.card ≤ 1) :=
  (Test.every Field.input (Test.every Field.input.left
    (Test.eqNat Field.input.left.right Field.input.right))).restate fun c => by
    rw [Finset.card_le_one]
    simp

private def hierarchyRules (r : Finset ℕ) (h : Finset (Finset ℕ)) : Prop :=
  (∀ C ∈ h, C.Nonempty ∧ C ⊆ r ∧
    (∀ D ∈ h, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) ∧
    (1 < C.card → ∃ D ∈ h, ∃ E ∈ h, Disjoint D E ∧ D ∪ E = C)) ∧
  ∀ x ∈ r, {x} ∈ h

private def hierarchyRulesTest : Test (fun z : Cluster × Family =>
    hierarchyRules z.1.toFinset (clusterFamily z.2)) :=
  ((Test.every Field.input.right
    ((nonemptyTest.on Field.input.right).both
      ((subsetTest.on (Field.input.right.pair Field.input.left.left)).both
        ((Test.every Field.input.left.right
          (laminarTest.on (Field.input.left.right.pair Field.input.right))).both
          ((smallClusterTest.on Field.input.right).neg.implies
            (canSplitTest.on (Field.input.left.right.pair Field.input.right))))))).both
    (Test.every Field.input.left
      (Test.existsIn Field.input.left.right
        (singletonTest.on (Field.input.left.right.pair Field.input.right))))).restate
    fun _ => by simp [hierarchyRules, clusterFamily]

private def hierarchyTest {α : Type} [BitstringEncoding α] {bound : α → ℕ}
    (lt : Test (fun z : α × ℕ => z.2 < bound z.1)) :
    Test (fun z : α × Family => IsBinaryHierarchy (Finset.range (bound z.1)) (clusterFamily z.2)) :=
  (Test.existsIn Field.input.right
    (((rangeTest lt).on (Field.input.left.left.pair Field.input.right)).both
      (hierarchyRulesTest.on (Field.input.right.pair Field.input.left.right)))).restate fun z => by
    change (∃ r ∈ z.2, r.toFinset = Finset.range (bound z.1) ∧
      hierarchyRules r.toFinset (clusterFamily z.2)) ↔ _
    constructor
    · rintro ⟨r, hr, he, rules⟩
      rw [he] at rules
      obtain ⟨h, hs⟩ := rules
      exact ⟨cluster_mem.mpr ⟨r, hr, he⟩, fun C hc => ⟨(h C hc).1, (h C hc).2.1⟩, hs,
        fun C hc => (h C hc).2.2.1, fun C hc => (h C hc).2.2.2⟩
    · rintro ⟨hr, hsub, hsing, hlam, hsplit⟩
      obtain ⟨r, hr, he⟩ := cluster_mem.mp hr
      refine ⟨r, hr, he, ?_⟩
      rw [he]
      exact ⟨fun C hc => ⟨(hsub C hc).1, (hsub C hc).2, hlam C hc, hsplit C hc⟩, hsing⟩

private abbrev Instance := GeneDuplicationSpeciesTreeInstance
private abbrev Charges := List (ℕ × Cluster)
private abbrev Certificate := Family × Cluster × Charges
private abbrev Input := Instance × Certificate

private def geneTest : Test (fun z : ℕ × GeneTree =>
    (∀ s ∈ z.2.1, s < z.1) ∧ IsBinaryHierarchy (Finset.range z.2.1.length) (geneClusters z.2)) :=
  (Test.every Field.input.right.left (Test.ltNat Field.input.right Field.input.left.left)).both
    ((hierarchyTest (bound := List.length) (Test.ltLength Field.input.right Field.input.left)).on
      (Field.input.right.left.pair Field.input.right.right))

private def appearsTest : Test (fun z : List GeneTree × ℕ => ∃ G ∈ z.1, z.2 ∈ G.1) :=
  Test.existsIn Field.input.left
    (memberTest.on (Field.input.left.right.pair Field.input.right.left))

private def instanceTest : Test (fun z : Input =>
    WellFormed z.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1)) :=
  ((Test.ltNat (Field.literal 0) Field.input.left.left).both
    ((hierarchyTest (bound := id) (Test.ltNat Field.input.right Field.input.left)).on
      (Field.input.left.left.pair Field.input.right.left) |>.both
      ((Test.every Field.input.left.right.left
        (geneTest.on (Field.input.left.left.left.pair Field.input.right))).both
        (Test.every Field.input.right.left (Test.every Field.input.right
          (appearsTest.on
            (Field.input.left.left.left.right.left.pair Field.input.right))))))).restate
    fun z => by
      constructor
      · rintro ⟨hpos, hs, hg, hcover⟩
        refine ⟨⟨hpos, ?_, ?_⟩, hs⟩
        · intro s hlt
          obtain ⟨r, hr, he⟩ := cluster_mem.mp hs.1
          exact hcover r hr s (List.mem_toFinset.mp (he ▸ Finset.mem_range.mpr hlt))
        · intro G hG
          refine ⟨(hg G hG).1, ?_, (hg G hG).2⟩
          intro c hc x hx
          have hC : c.toFinset ∈ geneClusters G := cluster_mem.mpr ⟨c, hc, rfl⟩
          exact Finset.mem_range.mp ((hg G hG).2.2.1 _ hC |>.2 (List.mem_toFinset.mpr hx))
      · rintro ⟨⟨hpos, hcover, hg⟩, hs⟩
        refine ⟨hpos, hs, fun G hG => ⟨(hg G hG).1, (hg G hG).2.2⟩, ?_⟩
        intro r hr s hm
        exact hcover s (Finset.mem_range.mp ((hs.2.1 _ (cluster_mem.mpr ⟨r, hr, rfl⟩)).2
          (List.mem_toFinset.mpr hm)))

private def labelsInsideTest : Test (fun z : GeneTree × Cluster × Cluster =>
    species z.1 z.2.1.toFinset ⊆ z.2.2.toFinset) :=
  (Test.every Field.input.right.left
    (memberTest.on ((Field.input.left.left.left.entry Field.input.right 0).pair
      Field.input.left.right.right))).restate fun _ => by
    simp [species, Finset.subset_iff]

private def childTest : Test (fun z : GeneTree × Cluster × Cluster =>
    z.2.2.toFinset ⊂ z.2.1.toFinset ∧
      ∀ E ∈ geneClusters z.1, z.2.2.toFinset ⊂ E → ¬ E ⊂ z.2.1.toFinset) :=
  ((properTest.on (Field.input.right.right.pair Field.input.right.left)).both
    (Test.every Field.input.left.right
      ((properTest.on (Field.input.left.right.right.pair Field.input.right)).implies
        (properTest.on (Field.input.right.pair Field.input.left.right.left)).neg))).restate
    fun _ => by simp [geneClusters]

private def duplicationTest : Test (fun z : Family × GeneTree × Cluster =>
    IsDuplication (clusterFamily z.1) z.2.1 z.2.2.toFinset) :=
  (Test.existsIn Field.input.right.left.right
    ((childTest.on (Field.input.left.right.left.pair
      (Field.input.left.right.right.pair Field.input.right))).both
      (Test.every Field.input.left.left
        ((labelsInsideTest.on (Field.input.left.left.right.left.pair
          (Field.input.left.right.pair Field.input.right))).implies
          (labelsInsideTest.on (Field.input.left.left.right.left.pair
            (Field.input.left.left.right.right.pair Field.input.right))))))).restate
    fun _ => by simp [IsDuplication, geneClusters, clusterFamily, and_assoc]

private def chargeTest : Test (fun z : (Charges × ℕ) × Cluster =>
    ∃ row ∈ z.1.1, row.1 = z.1.2 ∧ row.2.toFinset = z.2.toFinset) :=
  Test.existsIn Field.input.left.left
    ((Test.eqNat Field.input.right.left Field.input.left.left.right).both
      (equalityTest.on (Field.input.right.right.pair Field.input.left.right)))

private def geneAt (gs : List GeneTree) (j : ℕ) : GeneTree :=
  gs.getD j ([], [])

private def coverageTest : Test (fun z : Input =>
    ∀ j ∈ z.2.2.1, ∀ C ∈ geneClusters (geneAt z.1.2.1 j),
      IsDuplication (clusterFamily z.2.1) (geneAt z.1.2.1 j) C →
        ∃ row ∈ z.2.2.2, row.1 = j ∧ row.2.toFinset = C) := by
  let g : Field (fun a : Input × ℕ => geneAt a.1.1.2.1 a.2) :=
    Field.input.left.left.right.left.entry Field.input.right ([], [])
  let t : Test (fun z : (Input × ℕ) × GeneTree =>
      ∀ C ∈ geneClusters z.2, IsDuplication (clusterFamily z.1.1.2.1) z.2 C →
        ∃ row ∈ z.1.1.2.2.2, row.1 = z.1.2 ∧ row.2.toFinset = C) :=
    (Test.every Field.input.right.right
      ((duplicationTest.on (Field.input.left.left.left.right.left.pair
        (Field.input.left.right.pair Field.input.right))).implies
        (chargeTest.on ((Field.input.left.left.left.right.right.right.pair
          Field.input.left.left.right).pair Field.input.right)))).restate
      fun _ => by simp [geneClusters]
  exact Test.every Field.input.right.right.left (t.on (Field.input.pair g))

private def certifies (z : Input) : Prop :=
  (WellFormed z.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1)) ∧
    z.2.2.1.toFinset = Finset.range z.1.2.1.length ∧ z.2.2.2.length ≤ z.1.2.2 ∧
    ∀ j ∈ z.2.2.1, ∀ C ∈ geneClusters (geneAt z.1.2.1 j),
      IsDuplication (clusterFamily z.2.1) (geneAt z.1.2.1 j) C →
        ∃ row ∈ z.2.2.2, row.1 = j ∧ row.2.toFinset = C

private def certificateTest : Test certifies :=
  instanceTest.both
    (((rangeTest (bound := List.length) (Test.ltLength Field.input.right Field.input.left)).on
      (Field.input.left.right.left.pair Field.input.right.right.left)).both
      (((Test.ltLength Field.input.left.right.right Field.input.right.right.right).neg.restate
        fun _ => not_lt).both coverageTest))

open Classical in
/-- Each duplication is keyed by its gene-tree occurrence and its cluster. -/
private noncomputable def duplicationKeys (S : Finset (Finset ℕ)) (gs : List GeneTree) :
    Finset (ℕ × Finset ℕ) :=
  (Finset.range gs.length).biUnion fun j =>
    ((geneClusters (geneAt gs j)).filter (IsDuplication S (geneAt gs j))).image (j, ·)

private theorem geneAt_get (gs : List GeneTree) (j : Fin gs.length) :
    geneAt gs j = gs[j.val] :=
  List.getD_eq_getElem _ _ j.isLt

private theorem mem_keys {S : Finset (Finset ℕ)} {gs : List GeneTree} {j : ℕ} {C : Finset ℕ} :
    (j, C) ∈ duplicationKeys S gs ↔
      j < gs.length ∧ C ∈ geneClusters (geneAt gs j) ∧ IsDuplication S (geneAt gs j) C := by
  classical
  simp only [duplicationKeys, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, D, ⟨hD, hd⟩, rfl, rfl⟩
    exact ⟨hk, hD, hd⟩
  · rintro ⟨hj, hC, hd⟩
    exact ⟨j, hj, C, ⟨hC, hd⟩, rfl, rfl⟩

private theorem card_keys (S : Finset (Finset ℕ)) (gs : List GeneTree) :
    (duplicationKeys S gs).card = (gs.map (duplications S)).sum := by
  classical
  unfold duplicationKeys
  rw [Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.sum_range]
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    simp [geneAt_get, duplications]
  · intro j _ k _ hjk
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨C, _, rfl⟩ ⟨D, _, he⟩
    exact hjk (Prod.mk.inj he).1.symm

private theorem certifies_sound {z : Input} (h : certifies z) :
    WellFormed z.1 ∧ GeneDuplicationSpeciesTreeFeasible z.1 := by
  obtain ⟨⟨hw, hs⟩, hi, hb, hc⟩ := h
  refine ⟨hw, clusterFamily z.2.1, hs, ?_⟩
  rw [← card_keys]
  let key : ℕ × Cluster → ℕ × Finset ℕ := fun row => (row.1, row.2.toFinset)
  refine (Finset.card_le_card (t := (z.2.2.2.map key).toFinset) ?_).trans
    ((List.toFinset_card_le _).trans (by simpa using hb))
  rintro ⟨j, C⟩ hmem
  obtain ⟨hj, hC, hd⟩ := mem_keys.mp hmem
  have hm : j ∈ z.2.2.1 := List.mem_toFinset.mp (hi ▸ Finset.mem_range.mpr hj)
  obtain ⟨row, hr, hj', hC'⟩ := hc j hm C hC hd
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hr, Prod.ext hj' hC'⟩)

private theorem encodedList_bound {α : Type} [BitstringEncoding α] (xs : List α) (b : ℕ)
    (hb : ∀ a ∈ xs, (bitEncode a).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  change (((xs.map bitEncode).map delimit).flatten).length ≤ _
  rw [List.length_flatten]
  simp only [List.map_map, Function.comp_def, length_delimit]
  calc
    _ ≤ (xs.map fun _ => 2 * b + 1).sum :=
      List.sum_le_sum fun a ha => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb a ha)) 1
    _ = _ := by simp

private theorem family_toList (S : Finset (Finset ℕ)) :
    clusterFamily (S.toList.map Finset.toList) = S := by
  simp [clusterFamily, List.map_map, Function.comp_def]

open Classical in
private noncomputable def makeCertificate (i : Instance) (S : Finset (Finset ℕ)) : Certificate :=
  (S.toList.map Finset.toList, List.range i.2.1.length,
    (duplicationKeys S i.2.1).toList.map fun row => (row.1, row.2.toList))

private theorem makeCertificate_certifies {i : Instance} {S : Finset (Finset ℕ)}
    (hw : WellFormed i) (hs : IsBinaryHierarchy (Finset.range i.1) S)
    (hc : (i.2.1.map (duplications S)).sum ≤ i.2.2) : certifies (i, makeCertificate i S) := by
  refine ⟨⟨hw, by simpa [makeCertificate, family_toList] using hs⟩, ?_, ?_, ?_⟩
  · ext x
    simp [makeCertificate]
  · simpa [makeCertificate, card_keys] using hc
  · intro j hj C hC hd
    have hj' : j < i.2.1.length := List.mem_range.mp hj
    have hd' : IsDuplication S (geneAt i.2.1 j) C := by
      simpa [makeCertificate, family_toList] using hd
    have hm := mem_keys.mpr ⟨hj', hC, hd'⟩
    refine ⟨(j, C.toList), List.mem_map.mpr ⟨(j, C), Finset.mem_toList.mpr hm, rfl⟩, rfl, ?_⟩
    simp

private theorem gene_lengths {G : GeneTree} {b : Bits} (hb : bitDecode b = some G) :
    G.1.length ≤ b.length ∧ G.2.length ≤ b.length :=
  ⟨decoded_fst_list_length_le hb, decoded_snd_list_length_le hb⟩

private theorem certificate_length {x : Bits} {i : Instance} {S : Finset (Finset ℕ)}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hs : IsBinaryHierarchy (Finset.range i.1) S) :
    (bitEncode (makeCertificate i S)).length ≤ 60 * (x.length + 1) ^ 3 := by
  classical
  let n := x.length + 1
  have hxn : x.length < n := by omega
  have hn : 1 ≤ n := by omega
  have hpow : n ^ 2 ≤ n ^ 3 := by
    rw [pow_succ _ 2]
    exact Nat.le_mul_of_pos_right _ hn
  have hn₂ : n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hn
  have hn₃ : n ≤ n ^ 3 := hn₂.trans hpow
  have h1 : 1 ≤ n ^ 3 := hn.trans hn₃
  have xt : bitDecode (α := List GeneTree) (firstFrame (afterFrame x)) = some i.2.1 :=
    (decode_pair_fields (decode_pair_fields hx).2).1
  have ht : (firstFrame (afterFrame x)).length ≤ x.length :=
    (Nat.le_trans (by have := length_frames (afterFrame x); omega) (length_afterFrame_le x))
  have hgs := (decoded_list_length_le xt).trans ht
  have hleaves := (sum_le_of_decode (fun G : GeneTree => G.1.length)
    (fun _ _ h => (gene_lengths h).1) xt).trans ht
  have hclusters := (sum_le_of_decode (fun G : GeneTree => G.2.length)
    (fun _ _ h => (gene_lengths h).2) xt).trans ht
  have hk : i.1 ≤ x.length := by
    let labels := (i.2.1.map Prod.fst).flatten
    have hsub : Finset.range i.1 ⊆ labels.toFinset := by
      intro s hm
      obtain ⟨G, hG, hmem⟩ := hw.2.1 s (Finset.mem_range.mp hm)
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨G.1, List.mem_map.mpr ⟨G, hG, rfl⟩, hmem⟩)
    have hb := (Finset.card_le_card hsub).trans (List.toFinset_card_le labels)
    have hl : labels.length ≤ x.length := by
      simpa [labels, List.length_flatten, List.map_map, Function.comp_def] using hleaves
    simpa using hb.trans hl
  have hfam : S.card ≤ 2 * n := by
    have hcard := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hs
    rw [Finset.card_range] at hcard
    omega
  have listBound (C : Finset ℕ) (hC : C ⊆ Finset.range n) :
      (bitEncode C.toList).length ≤ 3 * n ^ 2 := by
    have hlen : C.toList.length ≤ n := by simpa using Finset.card_le_card hC
    have hl := bounded_nat_list_encode_length_le C.toList n hlen
      (fun _ h => Finset.mem_range.mp (hC (Finset.mem_toList.mp h)))
    exact hl.trans (by nlinarith)
  have famBits : (bitEncode (S.toList.map Finset.toList)).length ≤ 14 * n ^ 3 := by
    have hc := encodedList_bound (S.toList.map Finset.toList) (3 * n ^ 2) (by
      rintro _ hm
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hm
      refine listBound C fun a ha => Finset.mem_range.mpr ?_
      exact (Finset.mem_range.mp ((hs.2.1 C (Finset.mem_toList.mp hC)).2 ha)).trans
        (hk.trans_lt hxn))
    rw [List.length_map, Finset.length_toList] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ hfam).trans (by nlinarith))
  have indexBits : (bitEncode (List.range i.2.1.length)).length ≤ 3 * n ^ 2 := by
    have hl := bounded_nat_list_encode_length_le (List.range i.2.1.length) n
      (by simpa using hgs.trans hxn.le) (fun _ h => (List.mem_range.mp h).trans (hgs.trans_lt hxn))
    exact hl.trans (by nlinarith)
  have keyCount : (duplicationKeys S i.2.1).card ≤ x.length := by
    rw [card_keys]
    refine (List.sum_le_sum ?_).trans hclusters
    intro G _
    unfold duplications geneClusters
    exact (Finset.card_filter_le _ _).trans (by
      simpa using List.toFinset_card_le (G.2.map List.toFinset))
  have chargeBits : (bitEncode ((duplicationKeys S i.2.1).toList.map
      fun row => (row.1, row.2.toList))).length ≤ 13 * n ^ 3 := by
    have hc := encodedList_bound ((duplicationKeys S i.2.1).toList.map
      fun row => (row.1, row.2.toList)) (6 * n ^ 2) (by
        rintro _ hm
        obtain ⟨⟨j, C⟩, hkey, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hj, hC, -⟩ := mem_keys.mp (Finset.mem_toList.mp hkey)
        have hjn : j < n := hj.trans (hgs.trans_lt hxn)
        have hg : geneAt i.2.1 j ∈ i.2.1 := by
          rw [geneAt, List.getD_eq_getElem _ _ hj]
          exact List.getElem_mem hj
        have hl : (geneAt i.2.1 j).1.length ≤ x.length :=
          (List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem hg)).trans hleaves
        have hcb := listBound C (fun a ha => Finset.mem_range.mpr
          ((Finset.mem_range.mp (((hw.2.2 _ hg).2.2.2.1 C hC).2 ha)).trans (hl.trans_lt hxn)))
        have hsize : j.size ≤ n := Nat.size_le.mpr (hjn.trans Nat.lt_two_pow_self)
        change (delimit (bitEncode j) ++ bitEncode C.toList).length ≤ _
        rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
        nlinarith)
    rw [List.length_map, Finset.length_toList] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ (keyCount.trans hxn.le)).trans (by nlinarith))
  change (delimit (bitEncode (S.toList.map Finset.toList)) ++
    (delimit (bitEncode (List.range i.2.1.length)) ++
      bitEncode ((duplicationKeys S i.2.1).toList.map fun row => (row.1, row.2.toList)))).length ≤ _
  simp only [List.length_append, length_delimit]
  change _ ≤ 60 * n ^ 3
  omega

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome &&
    certificateTest.run (delimit q.1 ++ q.2)

private theorem verify_poly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  let f := fun s : Bits => delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s)
  have hf : IsPolyTime f := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have hn := polyDecodable_list polyDecodable_nat
  have hF := polyDecodable_list hn
  have hg := polyDecodable_list (polyDecodable_prod hn hF)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hg polyDecodable_nat)
  have hc := polyDecodable_prod hF (polyDecodable_prod hn
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hn)))
  refine polyFromRaw (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    (polyDecodable_prod hi hc f hf) (hf.comp certificateTest.poly)) ?_
  rintro ⟨x, w⟩
  change ((bitDecode (α := Input) (f (delimit (bitEncode x) ++ bitEncode w))).isSome &&
    certificateTest.run (f (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  simp [f, verify, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private theorem verify_spec (x w : Bits) :
    verify (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ certifies (i, c) := by
  have decodePair : ∀ i c, bitDecode (delimit x ++ w) = some (i, c) ↔
      bitDecode x = some (i : Instance) ∧ bitDecode w = some (c : Certificate) := by
    intro i c
    constructor
    · intro h
      simpa only [firstFrame_delimit, afterFrame_delimit] using decode_pair_fields h
    · rintro ⟨hx, hw⟩
      exact decodePacket hx hw
  unfold verify
  cases h : bitDecode (α := Input) (delimit x ++ w) with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨i, c, hi, hc, -⟩
    rw [(decodePair i c).mpr ⟨hi, hc⟩] at h
    contradiction
  | some z =>
    obtain ⟨i, c⟩ := z
    simp only [Option.isSome_some, Bool.true_and, certificateTest.spec h]
    constructor
    · intro hcert
      obtain ⟨hi, hc⟩ := (decodePair i c).mp h
      exact ⟨i, c, hi, hc, hcert⟩
    · rintro ⟨j, d, hj, hd, hcert⟩
      have he := Option.some.inj (h.symm.trans ((decodePair j d).mpr ⟨hj, hd⟩))
      exact he ▸ hcert

/-- **GENE DUPLICATION (species tree inference) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem geneDuplicationSpeciesTree_mem_NP :
    geneDuplicationSpeciesTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp [geneDuplicationSpeciesTreeDec, hx, verify_spec]
  | some i =>
    simp only [geneDuplicationSpeciesTreeDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    constructor
    · rintro ⟨hw, S, hs, hcost⟩
      exact ⟨bitEncode (makeCertificate i S), certificate_length hx hw hs,
        (verify_spec _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _,
          makeCertificate_certifies hw hs hcost⟩⟩
    · rintro ⟨w, -, hpass⟩
      obtain ⟨j, c, hj, -, hc⟩ := (verify_spec _ _).mp hpass
      rw [hx] at hj
      cases Option.some.inj hj
      exact certifies_sound hc

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
