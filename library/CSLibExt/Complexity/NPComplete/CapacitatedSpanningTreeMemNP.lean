/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# CAPACITATED SPANNING TREE belongs to NP

For each selected edge the certificate lists the vertices separated from the root by that
edge. Checking that precisely this edge crosses the cut proves it is a bridge; the edge count
then proves the selected graph is a tree. A path to the root crosses the cut exactly when
it starts inside. The certificate also lists the corresponding requirements and edge lengths,
checked pointwise before summing with the PARTITION reduction. Two GRAPH COLORING checks
with as many colours as vertices certify well-formedness of the two endpoint lists.

The verifier is assembled from polynomial-time operations on raw frames. `FieldMap` and `Test`
record their behaviour on all decodable strings, not just canonical encodings. The outer test
rejects malformed strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ × ℕ × ℕ
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := Edge × List ℕ × List ℕ
private abbrev Cert := Pairs × Pairs × Pairs × Pairs × List Row × List ℕ
private abbrev Inst := CapacitatedSpanningTreeInstance

private def ends (e : Edge) := (e.1, e.2.1)

/-- Each row gives the original edge, a cut not containing the root, and the demands on it. -/
private def RowOk (i : Inst) (t : Pairs) (r : Row) : Prop :=
  r.1 ∈ i.2.1 ∧ i.2.2.1 ∉ r.2.1 ∧
    r.2.1.map (fun v => i.2.2.2.1.getD v 0) = r.2.2 ∧ r.2.2.sum ≤ r.1.2.2.1 ∧
    ∀ p ∈ t, ((p.1 ∈ r.2.1 ↔ p.2 ∈ r.2.1) ↔ ¬p = ends r.1)

/-- The two endpoint lists and their colouring witnesses, edge rows and lengths. -/
private def Check (i : Inst) (c : Cert) : Prop :=
  endpoints i = c.1 ∧ GraphColoring.Verification.ok i.1 i.1 c.1 c.2.1 = true ∧
    i.2.2.1 < i.1 ∧ i.2.2.2.1.length = i.1 ∧
    c.2.2.2.2.1.map (fun r => ends r.1) = c.2.2.1 ∧
    GraphColoring.Verification.ok i.1 i.1 c.2.2.1 c.2.2.2.1 = true ∧
    c.2.2.1.length + 1 = i.1 ∧ c.2.2.2.2.1.map (fun r => r.1.2.2.2) = c.2.2.2.2.2 ∧
    c.2.2.2.2.2.sum ≤ i.2.2.2.2 ∧ ∀ r ∈ c.2.2.2.2.1, RowOk i c.2.2.1 r

/-! ### Polynomial-time tests on decoded fields -/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def FieldMap (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem pack_decode {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hy]

private theorem whole (A : Type) [BitstringEncoding A] : FieldMap (fun a : A => a) :=
  ⟨fun s => s, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem FieldMap.fst {f : A → B × C} (hf : FieldMap f) : FieldMap fun a => (f a).1 := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (h x a ha)).1⟩

private theorem FieldMap.snd {f : A → B × C} (hf : FieldMap f) : FieldMap fun a => (f a).2 := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (h x a ha)).2⟩

private theorem FieldMap.pair {f : A → B} {g : A → C} (hf : FieldMap f) (hg : FieldMap g) :
    FieldMap fun a => (f a, g a) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  exact ⟨_, polyPack hu hv, fun x a ha => pack_decode (h x a ha) (k x a ha)⟩

private theorem FieldMap.sum {f : A → List ℕ} (hf : FieldMap f) : FieldMap fun a => (f a).sum := by
  obtain ⟨u, hu, h⟩ := hf
  refine ⟨_, (hu.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun x a ha => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, h x a ha,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem FieldMap.get {f : A → List ℕ} {j : A → ℕ} (hf : FieldMap f) (hj : FieldMap j) :
    FieldMap fun a => (f a).getD (j a) 0 := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst []), fun x a ha => ?_⟩
  dsimp only
  rw [frameLt_decode (h x a ha), ← Option.some.inj (k x a ha)]
  by_cases hl : decodeNat (v x) < (f a).length
  · simpa [hl, List.getD_eq_getElem _ _ hl] using frameAt_decode (h x a ha) hl
  · simp [hl]
    rfl

private theorem Test.conj {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test fun a => P a ∧ Q a := by
  obtain ⟨u, hu, h⟩ := hp
  obtain ⟨v, hv, k⟩ := hq
  exact ⟨_, combine Bool.and hu hv, fun x a ha => by rw [Bool.and_eq_true, h x a ha, k x a ha]⟩

private theorem Test.neg {P : A → Prop} (hp : Test P) : Test fun a => ¬P a := by
  obtain ⟨u, hu, h⟩ := hp
  exact ⟨_, polyNotB hu, fun x a ha => by simp [← h x a ha]⟩

private theorem Test.iff {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test fun a => (P a ↔ Q a) := by
  obtain ⟨u, hu, h⟩ := hp
  obtain ⟨v, hv, k⟩ := hq
  refine ⟨_, combine (fun b c => b == c) hu hv, fun x a ha => ?_⟩
  dsimp only
  rw [← h x a ha, ← k x a ha, beq_iff_eq, Bool.eq_iff_iff]

private theorem FieldMap.eqN {f g : A → ℕ} (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => f a = g a := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun x a ha => by
    rw [decide_eq_true_eq, Option.some.inj (h x a ha), Option.some.inj (k x a ha)]⟩

private theorem FieldMap.lt {f g : A → ℕ} (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => f a < g a := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun x a ha => by
    rw [decide_eq_true_eq, Option.some.inj (h x a ha), Option.some.inj (k x a ha)]⟩

private theorem FieldMap.le {f g : A → ℕ} (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => f a ≤ g a := by simpa only [not_lt] using (hg.lt hf).neg

private theorem FieldMap.eqPair {f g : A → ℕ × ℕ} (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => f a = g a := by
  simp only [Prod.ext_iff]
  exact (hf.fst.eqN hg.fst).conj (hf.snd.eqN hg.snd)

private theorem FieldMap.count {f : A → List B} {g : A → ℕ} (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => (f a).length = g a := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  exact ⟨_, polyFrameCountEq hv hu, fun x a ha => by
    rw [frameCountEq_decode (h x a ha), decide_eq_true_eq, Option.some.inj (k x a ha)]⟩

private theorem FieldMap.countSucc {f : A → List B} {g : A → ℕ} (hf : FieldMap f)
    (hg : FieldMap g) (b : B) : Test fun a => (f a).length + 1 = g a := by
  obtain ⟨u, hu, h⟩ := hf
  have hcons : FieldMap fun a => b :: f a := by
    refine ⟨_, polyPack (polyConst (bitEncode b)) hu, fun x a ha => ?_⟩
    rw [decode_list_delimit, bitDecode_bitEncode, h x a ha]
    rfl
  exact hcons.count hg

private theorem FieldMap.gc {f : A → GraphColoring.GraphColoringInstance} {g : A → Pairs}
    (hf : FieldMap f) (hg : FieldMap g) :
    Test fun a => GraphColoring.Verification.ok (f a).1 (f a).2.2 (f a).2.1 (g a) = true := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  refine ⟨_, (polyPair hu hv).comp GraphColoring.Verification.isPolyTime_gcCheck, fun x a ha => ?_⟩
  simp [Function.comp_apply, GraphColoring.Verification.gcCheck, h x a ha, k x a ha]

private theorem FieldMap.all {f : A → List B} (hf : FieldMap f) (P : A × B → Prop)
    (hp : Test P) : Test fun a => ∀ b ∈ f a, P (a, b) := by
  classical
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hp
  let p := fun x y => v (delimit x ++ y)
  have hp' : IsPolyTime fun s => p (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  refine ⟨_, polyAllF (P := p) hp' ⟨Turing.idComputableInPolyTime bitEncode⟩ hu, fun x a ha => ?_⟩
  rw [allF_decode (h x a ha) (Q := fun b => decide (P (a, b))) (fun y b hb =>
    Bool.eq_iff_iff.mpr ((k _ _ (pack_decode ha hb)).trans (iff_of_eq decide_eq_true_eq.symm)))]
  simp

private theorem FieldMap.mem {f : A → B} {g : A → List B} (hf : FieldMap f) (hg : FieldMap g)
    (he : Test fun z : B × B => z.1 = z.2) : Test fun a => f a ∈ g a := by
  classical
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  obtain ⟨w, hw, l⟩ := he
  let p := fun x y => w (delimit x ++ y)
  have hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hw
  refine ⟨_, polyAnyF (P := p) hp hu hv, fun x a ha => ?_⟩
  rw [anyF_decode (k x a ha) (Q := fun b => decide (f a = b)) (fun y b hb =>
    Bool.eq_iff_iff.mpr ((l _ _ (pack_decode (h x a ha) hb)).trans
      (iff_of_eq decide_eq_true_eq.symm)))]
  simp

private theorem FieldMap.mapEq {f : A → List B} {g : A → List C} (hf : FieldMap f)
    (hg : FieldMap g) (F : A → B → C) (hp : Test fun z : A × B × C => F z.1 z.2.1 = z.2.2) :
    Test fun a => (f a).map (F a) = g a := by
  classical
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  obtain ⟨w, hw, l⟩ := hp
  let p := fun x y z => w (delimit x ++ (delimit y ++ z))
  have hp' : IsPolyTime fun s => p (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp hw
  refine ⟨_, polyAll2 (P := p) hp' ⟨Turing.idComputableInPolyTime bitEncode⟩ hu hv,
    fun x a ha => ?_⟩
  rw [all2_decode (h x a ha) (k x a ha) (Q := fun b c => decide (F a b = c))
    (fun y z b c hb hc => Bool.eq_iff_iff.mpr
      ((l _ _ (pack_decode ha (pack_decode hb hc))).trans (iff_of_eq decide_eq_true_eq.symm)))]
  dsimp only
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

end

private theorem testEdge : Test fun z : Edge × Edge => z.1 = z.2 := by
  have e := whole (Edge × Edge)
  simp only [Prod.ext_iff]
  exact (e.fst.fst.eqN e.snd.fst).conj ((e.fst.snd.fst.eqN e.snd.snd.fst).conj
    ((e.fst.snd.snd.fst.eqN e.snd.snd.snd.fst).conj (e.fst.snd.snd.snd.eqN e.snd.snd.snd.snd)))

private abbrev Input := Inst × Cert

private theorem testRow : Test fun z : Input × Row => RowOk z.1.1 z.1.2.2.2.1 z.2 := by
  have z := whole (Input × Row)
  have i := z.fst.fst
  have r := z.snd
  have t := z.fst.snd.snd.snd.fst
  have n := whole (ℕ × ℕ)
  have w := whole ((Input × Row) × ℕ × ℕ)
  have s := w.fst.snd.snd.fst
  have e := w.fst.snd.fst
  exact (r.fst.mem i.snd.fst testEdge).conj <|
    (i.snd.snd.fst.mem r.snd.fst (n.fst.eqN n.snd)).neg.conj <|
    (r.snd.fst.mapEq r.snd.snd (fun a j => a.1.1.2.2.2.1.getD j 0)
      ((w.fst.fst.fst.snd.snd.snd.fst.get w.snd.fst).eqN w.snd.snd)).conj <|
    (r.snd.snd.sum.le r.fst.snd.snd.fst).conj <|
    t.all (fun a => ((a.2.1 ∈ a.1.2.2.1 ↔ a.2.2 ∈ a.1.2.2.1) ↔ ¬a.2 = ends a.1.2.1))
      (((w.snd.fst.mem s (n.fst.eqN n.snd)).iff (w.snd.snd.mem s (n.fst.eqN n.snd))).iff
        (w.snd.eqPair (e.fst.pair e.snd.fst)).neg)

private theorem testCheck : Test fun z : Input => Check z.1 z.2 := by
  have z := whole Input
  have i := z.fst
  have c := z.snd
  have n := i.fst
  have t := c.snd.snd.fst
  have rows := c.snd.snd.snd.snd.fst
  have ls := c.snd.snd.snd.snd.snd
  have a := (whole (Input × Edge × ℕ × ℕ)).snd
  have b := (whole (Input × Row × ℕ × ℕ)).snd
  have d := (whole (Input × Row × ℕ)).snd
  have ha := (a.fst.fst.pair a.fst.snd.fst).eqPair a.snd
  have hb := (b.fst.fst.fst.pair b.fst.fst.snd.fst).eqPair b.snd
  exact (i.snd.fst.mapEq c.fst (fun _ => ends) ha).conj <|
    ((n.pair (c.fst.pair n)).gc c.snd.fst).conj <|
    (i.snd.snd.fst.lt n).conj <| (i.snd.snd.snd.fst.count n).conj <|
    (rows.mapEq t (fun _ r => ends r.1) hb).conj <|
    ((n.pair (t.pair n)).gc c.snd.snd.snd.fst).conj <| (t.countSucc n (0, 0)).conj <|
    (rows.mapEq ls (fun _ r => r.1.2.2.2) (d.fst.fst.snd.snd.snd.eqN d.snd)).conj <|
    (ls.sum.le i.snd.snd.snd.snd).conj <|
    rows.all (fun a => RowOk a.1.1 a.1.2.2.2.1 a.2) testRow

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    (v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c) := by
  obtain ⟨f, hf, h⟩ := testCheck
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_prod hn (polyDecodable_prod hn hp)
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list hp
  have hi : PolyDecodable Inst := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list he) (polyDecodable_prod hn (polyDecodable_prod hl hn)))
  have hc : PolyDecodable Cert := polyDecodable_prod ht (polyDecodable_prod ht
    (polyDecodable_prod ht (polyDecodable_prod ht (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod he (polyDecodable_prod hl hl))) hl))))
  let v := fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && f (delimit q.1 ++ q.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hf)) ?_
    rintro ⟨x, w⟩
    have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [v, heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, h _ _ (pack_decode hx hw)]

/-! ### An edge is the only crossing of its cut -/

open SimpleGraph

section

variable {V : Type} {G : SimpleGraph V} {e : Sym2 V} {S : V → Prop}

private def Cut (G : SimpleGraph V) (e : Sym2 V) (S : V → Prop) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ((S u ↔ S v) ↔ s(u, v) ≠ e)

private theorem Cut.bridge (h : Cut G e S) (he : e ∈ G.edgeSet) : G.IsBridge e := by
  induction e using Sym2.ind with
  | _ x y =>
    have same {u v : V} (p : G.Walk u v) (hp : s(x, y) ∉ p.edges) : S u ↔ S v := by
      induction p with
      | nil => rfl
      | cons a p ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at hp
        exact ((h a).2 (Ne.symm hp.1)).trans (ih hp.2)
    refine isBridge_iff_forall_walk_mem_edges.2 fun p => by_contra fun hp => ?_
    exact (h (G.mem_edgeSet.1 he)).1 (same p hp) rfl

private theorem Cut.onTrail (h : Cut G e S) {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    (S u ↔ S v) ↔ e ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    obtain ⟨ht, hn⟩ := (Walk.isTrail_cons _ _).1 hp
    have h₁ := h hab
    have h₂ := ih ht
    rw [Walk.edges_cons, List.mem_cons]
    by_cases he : s(a, b) = e
    · subst e
      tauto
    · have : e ≠ s(a, b) := Ne.symm he
      tauto

private theorem Cut.path (h : Cut G e S) (ht : G.IsTree) {v : V} (hv : ¬S v) (u : V) :
    (∃ p : G.Walk u v, p.IsPath ∧ e ∈ p.edges) ↔ S u := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact by_contra fun hu => (h.onTrail p hp.isTrail).1 (iff_of_false hu hv) he
  · intro hu
    obtain ⟨p, hp, -⟩ := ht.existsUnique_path u v
    exact ⟨p, hp, by_contra fun hn => hv (((h.onTrail p hp.isTrail).2 hn).1 hu)⟩

/-- Take the component of one endpoint after deletion, complementing it if it contains the root. -/
private theorem existsCut (ht : G.IsTree) (he : e ∈ G.edgeSet) (v : V) :
    ∃ S : V → Prop, ¬S v ∧ Cut G e S := by
  induction e using Sym2.ind with
  | _ x y =>
    let H := G.deleteEdges {s(x, y)}
    have hxy : ¬H.Reachable x y :=
      isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 ht.isAcyclic he)
    refine ⟨fun u => ¬(H.Reachable x u ↔ H.Reachable x v), by simp, ?_⟩
    intro a b hab
    by_cases h : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy, Sym2.eq_swap]
    · have hr : H.Reachable a b := (deleteEdges_adj.2 ⟨hab, h⟩).reachable
      have hi : H.Reachable x a ↔ H.Reachable x b :=
        ⟨fun ha => ha.trans hr, fun hb => hb.trans hr.symm⟩
      simp [hi, h]

end

/-! ### Matching an undirected edge to its unique input record -/

private def key (p : ℕ × ℕ) := s(p.1, p.2)

private theorem key_inj {i : Inst} (hw : WellFormed i) {p q : ℕ × ℕ}
    (hp : p ∈ endpoints i) (hq : q ∈ endpoints i) (h : key p = key q) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · exact False.elim ((hw.1.2 p hp).2.2.2 (by rw [h₁, h₂]; exact hq))

private theorem mem_ends {i : Inst} {a : Edge} (ha : a ∈ i.2.1) : ends a ∈ endpoints i :=
  List.mem_map.2 ⟨a, ha, rfl⟩

private theorem lookup {i : Inst} (hw : WellFormed i) {e : Sym2 (Fin i.1)} {a : Edge}
    (ha : a ∈ i.2.1) (he : e.map Fin.val = key (ends a)) : entry i e = some a := by
  unfold entry
  generalize hf : List.find? _ i.2.1 = o
  cases o with
  | none => exact False.elim (List.find?_eq_none.1 hf a ha (decide_eq_true he))
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have hfind := List.find?_some hf
    have hh : e.map Fin.val = key (ends b) := of_decide_eq_true hfind
    exact congrArg some (List.inj_on_of_nodup_map hw.1.1 hb ha
      (key_inj hw (mem_ends hb) (mem_ends ha) (hh.symm.trans he)))

private theorem graph_entry {i : Inst} {e : Sym2 (Fin i.1)} (he : e ∈ (Graph i).edgeSet) :
    ∃ a ∈ i.2.1, e.map Fin.val = key (ends a) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at he
    rcases he.2 with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_map.1 h
      exact ⟨a, ha, congrArg key h.symm⟩
    · obtain ⟨a, ha, h⟩ := List.mem_map.1 h
      exact ⟨a, ha, Sym2.eq_swap.trans (congrArg key h.symm)⟩

/-! ### Soundness -/

private def liftPair {n : ℕ} (v : Fin n) (p : ℕ × ℕ) : Sym2 (Fin n) :=
  s(if h : p.1 < n then ⟨p.1, h⟩ else v, if h : p.2 < n then ⟨p.2, h⟩ else v)

private theorem liftPair_spec {i : Inst} (hw : WellFormed i) (v : Fin i.1) {p : ℕ × ℕ}
    (hp : p ∈ endpoints i) :
    (liftPair v p).map Fin.val = key p ∧ liftPair v p ∈ (Graph i).edgeSet := by
  obtain ⟨hx, hy, hne, -⟩ := hw.1.2 p hp
  simp only [liftPair, hx, hy, ↓reduceDIte]
  refine ⟨rfl, ?_⟩
  rw [mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  exact ⟨fun h => hne (congrArg Fin.val h), Or.inl hp⟩

private theorem sameSide {n : ℕ} {u v : Fin n} {p : ℕ × ℕ} (h : s(u.val, v.val) = key p)
    (U : List ℕ) : (u.val ∈ U ↔ v.val ∈ U) ↔ (p.1 ∈ U ↔ p.2 ∈ U) := by
  rcases Sym2.eq_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  · rw [hx, hy]
    exact iff_comm

private theorem demands_le {n : ℕ} (D : Finset (Fin n)) (U : List ℕ) (w : ℕ → ℕ)
    (h : ∀ u ∈ D, u.val ∈ U) : ∑ u ∈ D, w u.val ≤ (U.map w).sum := by
  have hsub : D.map Fin.valEmbedding ⊆ U.dedup.toFinset := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 ha
    exact List.mem_toFinset.2 (List.mem_dedup.2 (h u hu))
  calc
    _ = ∑ a ∈ D.map Fin.valEmbedding, w a := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ a ∈ U.dedup.toFinset, w a := Finset.sum_le_sum_of_subset hsub
    _ = (U.dedup.map w).sum := List.sum_toFinset w (List.nodup_dedup U)
    _ ≤ _ := ((List.dedup_sublist U).map w).sum_le_sum fun _ _ => Nat.zero_le _

private theorem sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ CapacitatedSpanningTreeFeasible i := by
  classical
  obtain ⟨es, ce, t, ct, rows, ls⟩ := c
  dsimp only [Check] at h
  obtain ⟨rfl, hce, hv, hw, ht, hct, hn, rfl, hb, hr⟩ := h
  have hi : WellFormed i := ⟨(GraphColoring.Verification.sound hce).1, hv, hw⟩
  have hnd : t.Nodup := (GraphColoring.Verification.sound hct).1.1
  let v : Fin i.1 := ⟨i.2.2.1, hv⟩
  have hsub : t ⊆ endpoints i := by
    intro p hp
    rw [← ht] at hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hp
    exact mem_ends (hr r hr').1
  let l := t.map (liftPair v)
  have hspec := fun p (hp : p ∈ t) => liftPair_spec hi v (hsub hp)
  have hnd' : l.Nodup := hnd.map_on fun p hp q hq he => key_inj hi (hsub hp) (hsub hq)
    ((hspec p hp).1.symm.trans ((congrArg (Sym2.map Fin.val) he).trans (hspec q hq).1))
  let T := fromEdgeSet (↑l.toFinset : Set (Sym2 (Fin i.1)))
  have hg : ∀ e ∈ l, e ∈ (Graph i).edgeSet := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact (hspec p hp).2
  have hmem : ∀ e, e ∈ T.edgeSet ↔ e ∈ l := by
    intro e
    simp only [T, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset]
    exact ⟨And.left, fun he => ⟨he, (Graph i).not_isDiag_of_mem_edgeSet (hg e he)⟩⟩
  have hfin (F : Fintype T.edgeSet) : @SimpleGraph.edgeFinset _ T F = l.toFinset := by
    ext e
    rw [mem_edgeFinset, hmem, List.mem_toFinset]
  have hcut (r : Row) (hm : r ∈ rows) :
      Cut T (liftPair v (ends r.1)) (fun u => u.val ∈ r.2.1) := by
    intro x y hxy
    obtain ⟨p, hp, he⟩ := List.mem_map.1 ((hmem _).1 (T.mem_edgeSet.2 hxy))
    have heq : s(x.val, y.val) = key p := by rw [← (hspec p hp).1, he]; rfl
    have hp' : ends r.1 ∈ t := ht ▸ List.mem_map.2 ⟨r, hm, rfl⟩
    rw [sameSide heq, (hr r hm).2.2.2.2 p hp, ← he]
    exact not_congr ⟨fun h => h ▸ rfl, fun h => List.inj_on_of_nodup_map hnd' hp hp' h⟩
  have hrow (e : Sym2 (Fin i.1)) (he : e ∈ T.edgeSet) :
      ∃ r ∈ rows, liftPair v (ends r.1) = e := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hmem e).1 he)
    rw [← ht] at hp
    obtain ⟨r, hm, rfl⟩ := List.mem_map.1 hp
    exact ⟨r, hm, rfl⟩
  have htree : T.IsTree := by
    refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.2 ⟨?_, ?_⟩
    · refine isAcyclic_iff_forall_isBridge.2 fun e he => ?_
      obtain ⟨r, hm, rfl⟩ := hrow e he
      exact (hcut r hm).bridge he
    · rw [Set.ncard_eq_toFinset_card', ← show T.edgeFinset = T.edgeSet.toFinset from rfl,
        hfin, List.toFinset_card_of_nodup hnd', List.length_map, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      exact hn
  have hlookup (r : Row) (hm : r ∈ rows) : entry i (liftPair v (ends r.1)) = some r.1 :=
    lookup hi (hr r hm).1 (liftPair_spec hi v (mem_ends (hr r hm).1)).1
  refine ⟨hi, hv, T, ?_, htree, ?_, ?_⟩
  · intro x y hxy
    exact (Graph i).mem_edgeSet.1 (hg _ ((hmem _).1 (T.mem_edgeSet.2 hxy)))
  · rw [hfin, List.sum_toFinset _ hnd']
    have hmap : l.map (edgeLength i) = rows.map (fun r => r.1.2.2.2) := by
      simp only [l, ← ht, List.map_map]
      exact List.map_congr_left fun r hm => by simp [edgeLength, hlookup r hm]
    rwa [hmap]
  · intro e he
    obtain ⟨r, hm, rfl⟩ := hrow e he
    obtain ⟨-, hroot, hvals, hcap, -⟩ := hr r hm
    simp only [capacity, hlookup r hm, Option.map_some, Option.getD_some]
    refine le_trans (demands_le _ r.2.1 (fun j => i.2.2.2.1.getD j 0) ?_) (hvals.symm ▸ hcap)
    exact fun u hu => ((hcut r hm).path htree (v := v) hroot u).1 (Finset.mem_filter.1 hu).2

/-! ### Building a certificate from a tree -/

private def Inside (i : Inst) (T : SimpleGraph (Fin i.1)) (p : ℕ × ℕ) : Prop :=
  p ∈ endpoints i ∧ ∃ e ∈ T.edgeSet, e.map Fin.val = key p

private def SmallCut (n : ℕ) (r : Row) : Prop := r.2.1.length ≤ n ∧ ∀ u ∈ r.2.1, u < n

open Classical in
private theorem makeRow {i : Inst} (hw : WellFormed i) (hv : i.2.2.1 < i.1)
    {T : SimpleGraph (Fin i.1)} (hle : T ≤ Graph i) (ht : T.IsTree)
    (e : Sym2 (Fin i.1)) (he : e ∈ T.edgeSet)
    (hcap : ∑ u ∈ Finset.univ.filter (fun u => ∃ p : T.Walk u ⟨i.2.2.1, hv⟩,
      p.IsPath ∧ e ∈ p.edges), i.2.2.2.1.getD u 0 ≤ capacity i e) :
    ∃ r : Row, r.1 ∈ i.2.1 ∧ e.map Fin.val = key (ends r.1) ∧ SmallCut i.1 r ∧
      ∀ t : Pairs, (∀ p ∈ t, Inside i T p) → RowOk i t r := by
  obtain ⟨a, ha, heq⟩ := graph_entry (edgeSet_mono hle he)
  let v : Fin i.1 := ⟨i.2.2.1, hv⟩
  obtain ⟨S, hvS, hc⟩ := existsCut ht he v
  let D := Finset.univ.filter S
  let U := D.toList.map Fin.val
  have hu (u : Fin i.1) : u.val ∈ U ↔ S u := by simp [U, D, Fin.val_inj]
  let w := fun j => i.2.2.2.1.getD j 0
  refine ⟨(a, U, U.map w), ha, heq, ⟨?_, ?_⟩, fun t ht' =>
    ⟨ha, fun h => hvS ((hu v).1 h), rfl, ?_, ?_⟩⟩
  · simpa [U] using D.card_le_univ
  · intro j hj
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hj
    exact u.isLt
  · have hd : Finset.univ.filter (fun u => ∃ p : T.Walk u ⟨i.2.2.1, hv⟩,
        p.IsPath ∧ e ∈ p.edges) = D := by
      ext u
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc.path ht hvS u
    rw [hd, capacity, lookup hw ha heq] at hcap
    change (U.map w).sum ≤ a.2.2.1
    rw [show U = D.toList.map Fin.val from rfl, List.map_map, ← List.sum_toFinset _ D.nodup_toList,
      Finset.toList_toFinset]
    exact hcap
  · intro p hp
    obtain ⟨hp', f, hf, hk⟩ := ht' p hp
    induction f using Sym2.ind with
    | _ x y =>
      change (p.1 ∈ U ↔ p.2 ∈ U) ↔ p ≠ ends a
      rw [← sameSide (u := x) (v := y) hk U, hu, hu, hc (T.mem_edgeSet.1 hf)]
      apply not_congr
      constructor
      · intro h
        exact key_inj hw hp' (mem_ends ha) (hk.symm.trans (h ▸ heq :
          Sym2.map Fin.val s(x, y) = key (ends a)))
      · intro h
        exact Sym2.map.injective Fin.val_injective (hk.trans ((congrArg key h).trans heq.symm))

private theorem colors {n : ℕ} {es : Pairs} (h : GraphColoring.WellFormed (n, es, n)) :
    ∃ c : Pairs, GraphColoring.Verification.ok n n es c = true ∧
      (bitEncode c).length ≤ es.length * (12 * es.length + 3) := by
  have hf : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨c, hc, hl, hb⟩ := GraphColoring.Verification.complete h hf
  refine ⟨c, hc, ?_⟩
  have := GraphColoring.Verification.witness_length_le c _ hb
  rwa [hl, ← Nat.mul_assoc] at this

private theorem complete {i : Inst} (hw : WellFormed i) (hf : CapacitatedSpanningTreeFeasible i) :
    ∃ c, Check i c ∧ (∀ r ∈ c.2.2.2.2.1, SmallCut i.1 r) ∧
      (bitEncode c.2.1).length ≤ c.1.length * (12 * c.1.length + 3) ∧
      (bitEncode c.2.2.2.1).length ≤ c.2.2.1.length * (12 * c.2.2.1.length + 3) := by
  classical
  obtain ⟨hv, T, hle, ht, hb, hcap⟩ := hf
  have hex := fun e (he : e ∈ T.edgeSet) => makeRow hw hv hle ht e he (hcap e he)
  choose! row hrow using hex
  let edges := T.edgeFinset.toList
  have hm : ∀ e, e ∈ edges ↔ e ∈ T.edgeSet := by simp [edges]
  let rows := edges.map row
  let t := rows.map (fun r => ends r.1)
  have hin (p : ℕ × ℕ) (hp : p ∈ t) : Inside i T p := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    have h := hrow e ((hm e).1 he)
    exact ⟨mem_ends h.1, e, (hm e).1 he, h.2.1⟩
  have hnd : t.Nodup := by
    unfold t rows
    rw [List.map_map]
    refine (Finset.nodup_toList _).map_on fun e he f hf hef => ?_
    apply Sym2.map.injective Fin.val_injective
    rw [(hrow e ((hm e).1 he)).2.1, (hrow f ((hm f).1 hf)).2.1]
    exact congrArg key hef
  have hwt : GraphColoring.WellFormed (i.1, t, i.1) := by
    refine ⟨hnd, fun p hp => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.1.2 p (hin p hp).1
    exact ⟨h₁, h₂, h₃, fun h => h₄ (hin _ h).1⟩
  obtain ⟨ce, hc, hce⟩ := colors (n := i.1) (es := endpoints i) hw.1
  obtain ⟨ct, hct, hct'⟩ := colors hwt
  refine ⟨(endpoints i, ce, t, ct, rows, rows.map fun r => r.1.2.2.2),
    ⟨rfl, hc, hv, hw.2.2, rfl, hct, ?_, rfl, ?_, ?_⟩, ?_, hce, hct'⟩
  · simpa [t, rows, edges] using ht.card_edgeFinset
  · have heq : rows.map (fun r => r.1.2.2.2) = edges.map (edgeLength i) := by
      unfold rows
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      have h := hrow e ((hm e).1 he)
      simp [edgeLength, lookup hw h.1 h.2.1]
    change (rows.map (fun r => r.1.2.2.2)).sum ≤ _
    rw [heq, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    exact hb
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    exact (hrow _ ((hm e).1 he)).2.2.2 t hin
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    exact (hrow _ ((hm e).1 he)).2.2.1

/-! ### Polynomial certificate bound -/

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B] {m : ℕ}

/-- The value occurs as a decoded payload of at most `m` bits. -/
private def Fits (m : ℕ) (a : A) : Prop := ∃ x : Bits, x.length ≤ m ∧ bitDecode x = some a

private theorem Fits.fst {p : A × B} (hp : Fits m p) : Fits m p.1 := by
  obtain ⟨x, hl, hx⟩ := hp
  have := length_frames x
  exact ⟨_, by omega, (decode_pair_fields hx).1⟩

private theorem Fits.snd {p : A × B} (hp : Fits m p) : Fits m p.2 := by
  obtain ⟨x, hl, hx⟩ := hp
  exact ⟨_, (length_afterFrame_le x).trans hl, (decode_pair_fields hx).2⟩

private theorem Fits.length {l : List A} (hl : Fits m l) : l.length ≤ m := by
  obtain ⟨_, hb, hx⟩ := hl
  exact (decoded_list_length_le hx).trans hb

private theorem Fits.mem {l : List A} (hl : Fits m l) {a : A} (ha : a ∈ l) : Fits m a := by
  obtain ⟨x, hb, hx⟩ := hl
  induction l generalizing x with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨bs, hs, hm⟩ := Option.bind_eq_some_iff.mp hx
    have he := blocks_decode_sound hs
    cases List.mapM_eq_some_iff_forall₂.mp hm with
    | cons h₁ h₂ =>
      rename_i y ys
      subst x
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, by omega, h₁⟩
      · refine ih ha (x := (ys.map delimit).flatten) (by omega) ?_
        change (undelimitBlocks _).bind (List.mapM bitDecode) = _
        rw [undelimitBlocks_flatten_delimit, Option.bind_some]
        exact List.mapM_eq_some_iff_forall₂.mpr h₂

private theorem Fits.size {n : ℕ} (hn : Fits m n) : n.size ≤ m + 1 := by
  obtain ⟨x, hl, hx⟩ := hn
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hx,
    BinaryNatEncoding.length_encodeNat] at h
  exact h.trans (Nat.succ_le_succ hl)

private theorem pairLength (p : A × B) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

end

private theorem rowBound {m : ℕ} {i : Inst} (hi : Fits m i) (hw : WellFormed i)
    {t : Pairs} {r : Row} (hr : RowOk i t r) (hs : SmallCut i.1 r) :
    (bitEncode r).length ≤ 32 * (m + 1) ^ 2 := by
  have he := hi.snd.fst.mem hr.1
  have hd := hi.snd.snd.snd.fst
  have hn : i.1 ≤ m := hw.2.2 ▸ hd.length
  have hu := bounded_nat_list_encode_length_le _ _ hs.1 hs.2
  have hl : r.2.2.length ≤ m := by rw [← hr.2.2.1, List.length_map]; exact hs.1.trans hn
  have hv := list_nat_encode_length_le r.2.2 (m + 1) fun a ha => by
    rw [← hr.2.2.1] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have hlt : j < i.2.2.2.1.length := hw.2.2.symm ▸ hs.2 _ hj
    rw [List.getD_eq_getElem _ _ hlt]
    exact (hd.mem (List.getElem_mem hlt)).size
  have hedge : (bitEncode r.1).length ≤ 7 * (m + 1) + 3 := by
    simp only [pairLength, BinaryNatEncoding.length_bitEncode]
    have := he.fst.size
    have := he.snd.fst.size
    have := he.snd.snd.fst.size
    have := he.snd.snd.snd.size
    omega
  rw [pairLength, pairLength r.2]
  have h₁ : i.1 * (2 * i.1 + 1) ≤ m * (2 * m + 1) := by gcongr
  have h₂ := Nat.mul_le_mul_right (2 * (m + 1) + 1) hl
  nlinarith

private theorem short {m : ℕ} {i : Inst} (hi : Fits m i) (hw : WellFormed i)
    {c : Cert} (hc : Check i c) (hs : ∀ r ∈ c.2.2.2.2.1, SmallCut i.1 r)
    (hce : (bitEncode c.2.1).length ≤ c.1.length * (12 * c.1.length + 3))
    (hct : (bitEncode c.2.2.2.1).length ≤ c.2.2.1.length * (12 * c.2.2.1.length + 3)) :
    (bitEncode c).length ≤ 300 * (m + 1) ^ 3 := by
  obtain ⟨es, ce, t, ct, rows, ls⟩ := c
  dsimp only [Check] at hc hs hce hct
  obtain ⟨rfl, -, -, -, ht, -, hn, rfl, -, hr⟩ := hc
  have hm : i.1 ≤ m := hw.2.2 ▸ hi.snd.snd.snd.fst.length
  have he : (endpoints i).length ≤ m := by simpa [endpoints] using hi.snd.fst.length
  have htl : t.length ≤ m := by omega
  have hrl : rows.length ≤ m := by simpa [← ht] using htl
  have he' := GraphColoring.Verification.witness_length_le (endpoints i) i.1 fun p hp =>
    ⟨(hw.1.2 p hp).1, (hw.1.2 p hp).2.1⟩
  have hwt (p : ℕ × ℕ) (hp : p ∈ t) : p ∈ endpoints i := by
    rw [← ht] at hp
    obtain ⟨r, h, rfl⟩ := List.mem_map.1 hp
    exact mem_ends (i := i) (hr r h).1
  have ht' := GraphColoring.Verification.witness_length_le t i.1 fun p hp =>
    ⟨(hw.1.2 p (hwt p hp)).1, (hw.1.2 p (hwt p hp)).2.1⟩
  have hrows := MaximumLeafSpanningTree.length_encode_list_le rows fun r h =>
    rowBound hi hw (hr r h) (hs r h)
  have hls := list_nat_encode_length_le (rows.map fun r => r.1.2.2.2) (m + 1) fun a ha => by
    obtain ⟨r, h, rfl⟩ := List.mem_map.1 ha
    exact (hi.snd.fst.mem (hr r h).1).snd.snd.snd.size
  rw [List.length_map] at hls
  have h₁ := hce.trans (show _ ≤ m * (12 * m + 3) by gcongr)
  have h₂ := hct.trans (show _ ≤ m * (12 * m + 3) by gcongr)
  have h₃ := he'.trans (show _ ≤ m * (6 * m + 3) by gcongr)
  have h₄ := ht'.trans (show _ ≤ m * (6 * m + 3) by gcongr)
  have h₅ := hrows.trans (Nat.mul_le_mul_right _ hrl)
  have h₆ := hls.trans (Nat.mul_le_mul_right _ hrl)
  simp only [pairLength]
  nlinarith [Nat.zero_le (m ^ 3)]

/-- **CAPACITATED SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacitatedSpanningTree_mem_NP :
    capacitatedSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, hv'⟩ := verifier
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [capacitatedSpanningTreeDec, hx, hv']
  | some i =>
    simp only [capacitatedSpanningTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs, he, ht⟩ := complete hw hf
      refine ⟨bitEncode c, ?_, (hv' _ _).2 ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
      simpa using short (m := x.length) ⟨x, le_rfl, hx⟩ hw hc hs he ht
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv' x w).1 h
      rw [hx, Option.some.injEq] at hj
      exact hj.symm ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree
