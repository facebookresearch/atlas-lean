/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeMinorContainmentDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# TREE MINOR CONTAINMENT belongs to NP

Use the same ranked vertex lists for the two trees and for the branch sets of a minor
model. A local descent check certifies connectivity. On the two full graphs we also
check coverage and the edge count: connectedness leaves no room for duplicate edges.

The checks below quantify only over lists supplied in the input and certificate, never
up to a binary vertex count. We interpret these bounded predicates by polynomial-time
scans of the original frames, without assuming that the input encoding is canonical.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open GraphMinorTesting (GraphMinorTestingInstance GraphMinorTestingFeasible hostGraph patternGraph)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Reading fields and testing bounded predicates on raw encodings -/

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

/-- A projection or construction on the current context, realised on any successful decode. -/
private def Reads (f : X → A) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

/-- A test on a decoded context. Decodability itself is checked at the outer boundary. -/
private def Tests (p : X → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧
    ∀ s x, bitDecode s = some x → (g s = true ↔ p x)

private theorem Reads.self : Reads fun x : X => x :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.fst {f : X → A × B} (h : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hs => (decode_pair_fields (he s x hs)).1⟩

private theorem Reads.snd {f : X → A × B} (h : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hs => (decode_pair_fields (he s x hs)).2⟩

private theorem Reads.const (a : A) : Reads fun _ : X => a :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.prepend (a : A) {f : X → List A} (h : Reads f) :
    Reads fun x => a :: f x := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, polyPack (polyConst (bitEncode a)) hg, fun s x hs => ?_⟩
  rw [decode_list_delimit, bitDecode_bitEncode, he s x hs]
  rfl

private theorem Tests.eq {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun x => f x = g x := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun s x h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u s) = f x from Option.some.inj (eu s x h),
    show decodeNat (v s) = g x from Option.some.inj (ev s x h)]

private theorem Tests.lt {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun x => f x < g x := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun s x h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u s) = f x from Option.some.inj (eu s x h),
    show decodeNat (v s) = g x from Option.some.inj (ev s x h)]

private theorem Tests.count {f : X → List A} {g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun x => (f x).length = g x := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, fun s x h => ?_⟩
  rw [frameCountEq_decode (eu s x h), decide_eq_true_eq,
    show decodeNat (v s) = g x from Option.some.inj (ev s x h)]

private theorem Tests.neg {p : X → Prop} (hp : Tests p) : Tests fun x => ¬ p x := by
  obtain ⟨u, hu, eu⟩ := hp
  refine ⟨_, polyNotB hu, fun s x h => ?_⟩
  simp only [← eu s x h, Bool.not_eq_true', Bool.not_eq_true]

private theorem Tests.conj {p q : X → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun x => p x ∧ q x := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and hu hv, fun s x h => ?_⟩
  simp only [Bool.and_eq_true, eu s x h, ev s x h]

private theorem Tests.disj {p q : X → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun x => p x ∨ q x := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.or hu hv, fun s x h => ?_⟩
  simp only [Bool.or_eq_true, eu s x h, ev s x h]

private theorem Tests.imp {p q : X → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun x => p x → q x := by
  simpa only [imp_iff_not_or] using hp.neg.disj hq

-- Reuse the two field projections also in the reverse direction. This imposes no
-- canonicality requirement on either half of the pair.
private theorem decode_context {s b : List Bool} {x : X} {a : A} :
    bitDecode (delimit s ++ b) = some (x, a) ↔ bitDecode s = some x ∧ bitDecode b = some a := by
  constructor
  · intro h
    simpa only [firstFrame_delimit, afterFrame_delimit] using decode_pair_fields h
  · rintro ⟨h, hb⟩
    have hh : (bitDecode (α := X × A) (delimit s ++ b)).isSome = true := by
      simp [decode_pair_isSome, h, hb]
    obtain ⟨⟨y, a'⟩, hy⟩ := Option.isSome_iff_exists.mp hh
    have hfields := decode_pair_fields hy
    simp only [firstFrame_delimit, afterFrame_delimit, h, hb, Option.some.injEq] at hfields
    rwa [hfields.1, hfields.2]

-- Inside a quantifier the context is extended by one decoded element. The context's
-- actual bit string, rather than a re-encoding, is passed on to the inner scan.
private theorem Tests.any {f : X → List A} {p : X → A → Prop} (hf : Reads f)
    (hp : Tests fun z : X × A => p z.1 z.2) : Tests fun x => ∃ a ∈ f x, p x a := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hp
  let inner := fun s b => v (delimit s ++ b)
  refine ⟨fun s => anyF inner s (u s), polyAnyF (P := inner)
    ((polyPack polyFirstFrame polyAfterFrame).comp hv)
    (c := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ hu, ?_⟩
  intro s x h
  have hinner : ∀ b a, bitDecode b = some a → inner s b = decide (p x a) := by
    intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ev _ (x, a) (decode_context.mpr ⟨h, hb⟩)
  simp only [anyF_decode (Q := fun a => decide (p x a)) (eu s x h) hinner,
    List.any_eq_true, decide_eq_true_eq]

private theorem Tests.all {f : X → List A} {p : X → A → Prop} (hf : Reads f)
    (hp : Tests fun z : X × A => p z.1 z.2) : Tests fun x => ∀ a ∈ f x, p x a := by
  simpa only [not_exists, not_and, not_not] using
    (Tests.any (p := fun x a => ¬ p x a) hf hp.neg).neg

end

/-! ### The certificate -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × ℕ × List Bool)
private abbrev Certificate := Rows × Rows × List (ℕ × Rows)

private def Joined (E : Edges) (u v : ℕ) : Prop :=
  ¬ u = v ∧ ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- A nonempty table of vertices with a descending step towards one root. -/
private def Ranked (n : ℕ) (E : Edges) (R : Rows) : Prop :=
  ∃ r ∈ R, ∀ a ∈ R, a.1 < n ∧ (a.1 = r.1 ∨
    ∃ b ∈ R, b.2.1 < a.2.1 ∧ Joined E a.1 b.1)

/-- Unary copies of vertex indices let us verify successor by counting frames. -/
private def Precedes (R : Rows) (j : ℕ) : Prop :=
  ∃ a ∈ R, a.2.2.length = a.1 ∧ (false :: a.2.2).length = j

private def Spans (R : Rows) (n : ℕ) : Prop :=
  Precedes R n ∧ ∀ a ∈ R, a.1 = 0 ∨ Precedes R a.1

private def TreeCheck (n : ℕ) (E : Edges) (R : Rows) : Prop :=
  Ranked n E R ∧ Spans R n ∧ ((0, 0) :: E).length = n ∧
    ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ ¬ e.1 = e.2

/-- Require the compatibility conditions for every pair of listed branches. This way
any one table with the required label can be chosen, even when labels repeat. -/
private def Accepts (i : GraphMinorTestingInstance) (c : Certificate) : Prop :=
  TreeCheck i.1 i.2.1 c.1 ∧ TreeCheck i.2.2.1 i.2.2.2 c.2.1 ∧
  (∀ a ∈ c.2.1, ∃ b ∈ c.2.2, b.1 = a.1) ∧
  (∀ b ∈ c.2.2, Ranked i.1 i.2.1 b.2) ∧
  ∀ b ∈ c.2.2, ∀ d ∈ c.2.2,
    (∀ u ∈ b.2, ∀ v ∈ d.2, u.1 = v.1 → b.1 = d.1) ∧
    (Joined i.2.2.2 b.1 d.1 → ∃ u ∈ b.2, ∃ v ∈ d.2, Joined i.2.1 u.1 v.1)

section

variable {X : Type} [BitstringEncoding X] {n u v : X → ℕ} {E : X → Edges} {R : X → Rows}

private theorem Reads.weaken {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : X → A} (h : Reads f) : Reads fun z : X × B => f z.1 := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hs => e _ _ (decode_pair_fields hs).1⟩

private theorem Tests.joined (hE : Reads E) (hu : Reads u) (hv : Reads v) :
    Tests fun x => Joined (E x) (u x) (v x) := by
  unfold Joined
  refine (Tests.eq hu hv).neg.conj (Tests.any hE ?_)
  exact ((Tests.eq Reads.self.snd.fst hu.weaken).conj (Tests.eq Reads.self.snd.snd hv.weaken)).disj
    ((Tests.eq Reads.self.snd.fst hv.weaken).conj (Tests.eq Reads.self.snd.snd hu.weaken))

private theorem Tests.ranked (hn : Reads n) (hE : Reads E) (hR : Reads R) :
    Tests fun x => Ranked (n x) (E x) (R x) := by
  unfold Ranked
  apply Tests.any hR
  apply Tests.all hR.weaken
  apply Tests.conj
  · exact Tests.lt Reads.self.snd.fst hn.weaken.weaken
  apply Tests.disj
  · exact Tests.eq Reads.self.snd.fst Reads.self.fst.snd.fst
  apply Tests.any hR.weaken.weaken
  exact (Tests.lt Reads.self.snd.snd.fst Reads.self.fst.snd.snd.fst).conj
    (Tests.joined hE.weaken.weaken.weaken Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem Tests.precedes (hR : Reads R) (hn : Reads n) :
    Tests fun x => Precedes (R x) (n x) := by
  unfold Precedes
  apply Tests.any hR
  exact (Tests.count Reads.self.snd.snd.snd Reads.self.snd.fst).conj
    (Tests.count (Reads.prepend false Reads.self.snd.snd.snd) hn.weaken)

private theorem Tests.tree (hn : Reads n) (hE : Reads E) (hR : Reads R) :
    Tests fun x => TreeCheck (n x) (E x) (R x) := by
  unfold TreeCheck Spans
  refine (Tests.ranked hn hE hR).conj <| Tests.conj ((Tests.precedes hR hn).conj ?_) <|
    (Tests.count (Reads.prepend (0, 0) hE) hn).conj ?_
  · apply Tests.all hR
    exact (Tests.eq Reads.self.snd.fst (Reads.const 0)).disj
      (Tests.precedes hR.weaken Reads.self.snd.fst)
  · apply Tests.all hE
    exact (Tests.lt Reads.self.snd.fst hn.weaken).conj <|
      (Tests.lt Reads.self.snd.snd hn.weaken).conj
        (Tests.eq Reads.self.snd.fst Reads.self.snd.snd).neg

private theorem test_accepts : Tests fun z : GraphMinorTestingInstance × Certificate =>
    Accepts z.1 z.2 := by
  unfold Accepts
  repeat' first
    | apply Tests.tree | apply Tests.ranked | apply Tests.joined
    | apply Tests.conj | apply Tests.all | apply Tests.any | apply Tests.eq | apply Tests.imp
    | exact Reads.self | apply Reads.fst | apply Reads.snd

end

/-! ### What the edge and rank checks certify -/

variable {n k : ℕ} {E F : Edges} {R S : Rows}

private theorem joined_iff {u v : Fin n} :
    Joined E u.val v.val ↔ (edgeGraph n E).Adj u v := by
  simp only [Joined, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj, ne_eq,
    ← Prod.ext_iff (x := _) (y := (_, _)), exists_or, and_or_left]
  aesop

private def vertices (n : ℕ) (R : Rows) : Set (Fin n) := {v | ∃ a ∈ R, a.1 = v.val}

private theorem Ranked.connected (h : Ranked n E R) :
    ((edgeGraph n E).induce (vertices n R)).Connected := by
  obtain ⟨r, hr, step⟩ := h
  let root : vertices n R := ⟨⟨r.1, (step r hr).1⟩, r, hr, rfl⟩
  let G := (edgeGraph n E).induce (vertices n R)
  have path (a : ℕ × ℕ × List Bool) (ha : a ∈ R) (v : vertices n R)
      (hv : a.1 = v.val.val) : G.Reachable v root := by
    induction a using WellFounded.induction (measure (fun x : ℕ × ℕ × List Bool => x.2.1)).wf
        generalizing v with
    | h a ih =>
      rcases (step a ha).2 with he | ⟨b, hb, hlt, hj⟩
      · have : v = root := Subtype.ext (Fin.ext (hv.symm.trans he))
        rw [this]
      · let w : vertices n R := ⟨⟨b.1, (step b hb).1⟩, b, hb, rfl⟩
        have hadj : G.Adj v w := SimpleGraph.induce_adj.mpr (joined_iff.mp (hv ▸ hj))
        exact hadj.reachable.trans (ih b hlt hb w rfl)
  have reach (v : vertices n R) : G.Reachable v root := by
    obtain ⟨a, ha, hv⟩ := v.property
    exact path a ha v hv
  let _ : Nonempty (vertices n R) := ⟨root⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

private theorem Spans.covers (h : Spans R n) (v : Fin n) : ∃ a ∈ R, a.1 = v.val := by
  have aux (j : ℕ) (hj : Precedes R j) (hv : v.val < j) : ∃ a ∈ R, a.1 = v.val := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨a, ha, hlen, hs⟩ := hj
      have he : a.1 = j := hlen.symm.trans (Nat.succ.inj hs)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with he' | hlt
      · exact ⟨a, ha, he.trans he'.symm⟩
      · rcases h.2 a ha with hz | hp
        · omega
        exact ih (he ▸ hp) hlt
  exact aux n h.1 v.isLt

private def Valid (n : ℕ) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ ¬ e.1 = e.2

private def Simple (n : ℕ) (E : Edges) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private def unordered (e : ℕ × ℕ) := s(e.1, e.2)

private theorem edge_count (h : Valid n E) :
    Nat.card (edgeGraph n E).edgeSet = (E.map unordered).toFinset.card := by
  have image : Sym2.map Fin.val '' (edgeGraph n E).edgeSet =
      (↑(E.map unordered).toFinset : Set (Sym2 ℕ)) := by
    ext e
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Sym2.ind with
      | _ u v =>
        have hj := (joined_iff (E := E) (u := u) (v := v)).mpr hp
        obtain ⟨a, ha, he⟩ := hj.2
        exact ⟨a, ha, Sym2.eq_iff.mpr he⟩
    · rintro ⟨⟨a, b⟩, he, rfl⟩
      obtain ⟨ha, hb, hab⟩ := h _ he
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      change (edgeGraph n E).Adj ⟨a, ha⟩ ⟨b, hb⟩
      exact joined_iff.mp ⟨hab, (a, b), he, Or.inl ⟨rfl, rfl⟩⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ (Sym2.map.injective
    (Fin.val_injective (n := n))), image, Set.ncard_coe_finset]

private theorem Simple.count (h : Simple n E) : Nat.card (edgeGraph n E).edgeSet = E.length := by
  have hv : Valid n E := fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1, (h.2 e he).2.2.1⟩
  have hd : (E.map unordered).Nodup := by
    apply h.1.map_on
    rintro ⟨a, b⟩ he ⟨u, v⟩ hf heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hf (h.2 _ he).2.2.2
  rw [edge_count hv, List.toFinset_card_of_nodup hd, List.length_map]

-- A simple edge list (no repeated pair, endpoints below `n`, no loop, no pair listed in both
-- orientations) has as many entries as its graph has edges.
public theorem card_edgeSet_edgeGraph {n : ℕ} {E : List (ℕ × ℕ)} (hd : E.Nodup)
    (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    Nat.card (edgeGraph n E).edgeSet = E.length :=
  Simple.count ⟨hd, he⟩

private theorem TreeCheck.sound (h : TreeCheck n E R) : Simple n E ∧ (edgeGraph n E).IsTree := by
  obtain ⟨hr, hs, hlen, hv⟩ := h
  have hc := hr.connected
  rw [show vertices n R = Set.univ from Set.eq_univ_of_forall hs.covers,
    SimpleGraph.Iso.connected_iff (SimpleGraph.induceUnivIso _)] at hc
  have hl := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, edge_count hv] at hl
  have hm := (E.map unordered).toFinset_card_le
  simp only [List.length_cons, List.length_map] at hlen hm
  have heq : (E.map unordered).toFinset.card = E.length := by omega
  have hd : (E.map unordered).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦E.map unordered⟧)).mp
    change (E.map unordered).toFinset.card = (E.map unordered).length
    rwa [List.length_map]
  have he := List.Nodup.of_map unordered hd
  refine ⟨⟨he, fun e hmem => ?_⟩, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩⟩
  · obtain ⟨ha, hb, hab⟩ := hv _ hmem
    refine ⟨ha, hb, hab, fun hrev => hab ?_⟩
    exact congrArg Prod.fst ((List.nodup_map_iff_inj_on he).mp hd _ hmem _ hrev (Sym2.eq_swap ..))
  · rw [Nat.card_fin, edge_count hv, heq, hlen]

private theorem sound {L : List (ℕ × Rows)} (h : Accepts (n, E, k, F) (R, S, L)) :
    WellFormed (n, E, k, F) ∧ GraphMinorTestingFeasible (n, E, k, F) := by
  obtain ⟨hG, hH, hlabels, hbranches, hpairs⟩ := h
  obtain ⟨he, ht⟩ := hG.sound
  obtain ⟨hf, hu⟩ := hH.sound
  refine ⟨⟨⟨he, hf⟩, ht, hu⟩, (isMinor_iff_exists_branchSetModel _ _).mpr ?_⟩
  have hex (i : Fin k) : ∃ b ∈ L, b.1 = i.val := by
    obtain ⟨a, ha, e⟩ := hH.2.1.covers i
    rw [← e]
    exact hlabels a ha
  choose B hm hb using hex
  refine ⟨fun i : Fin k => vertices n (B i).2, fun i => (hbranches _ (hm i)).connected, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨u, hu, eu⟩ ⟨w, hw, ew⟩
    have eq := (hpairs _ (hm i) _ (hm j)).1 u hu w hw (eu.trans ew.symm)
    exact hij (Fin.ext ((hb i).symm.trans (eq.trans (hb j))))
  · intro (i : Fin k) (j : Fin k) hadj
    have hj : Joined F (B i).1 (B j).1 := by
      rw [hb, hb]
      exact joined_iff.mpr hadj
    obtain ⟨u, hu, v, hv, huv⟩ := (hpairs _ (hm i) _ (hm j)).2 hj
    have hbound (a : Fin k) : ∀ r ∈ (B a).2, r.1 < n := by
      obtain ⟨_, _, step⟩ := hbranches _ (hm a)
      exact fun r hr => (step r hr).1
    refine ⟨⟨u.1, hbound i u hu⟩, ⟨u, hu, rfl⟩, ⟨v.1, hbound j v hv⟩, ⟨v, hv, rfl⟩, ?_⟩
    exact joined_iff.mp huv

/-! ### Constructing bounded certificates -/

/-- Bound the encoded enumeration of a finite type by the number and size of its rows. -/
private theorem enumeration_bound {A B : Type} [Fintype A] [BitstringEncoding B] (f : A → B)
    {m d : ℕ} (hc : Fintype.card A ≤ m) (hf : ∀ a, (bitEncode (f a)).length ≤ d) :
    (bitEncode (Finset.univ.toList.map f)).length ≤ m * (2 * d + 1) := by
  let l := ((Finset.univ.toList.map f).map bitEncode).map delimit
  change l.flatten.length ≤ _
  rw [List.length_flatten]
  have hl : (l.map List.length).length ≤ m := by
    simpa only [l, List.length_map, Finset.length_toList, Finset.card_univ] using hc
  refine le_trans ((l.map List.length).sum_le_length_nsmul (2 * d + 1) ?_) ?_
  · simp only [l, List.forall_mem_map, length_delimit]
    intro a _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hf a)) 1
  · simpa only [smul_eq_mul] using Nat.mul_le_mul_right (2 * d + 1) hl

private def rowLimit (m : ℕ) := m * (2 * (7 * m + 2) + 1)

/-- Distances measured inside the set give a rank table for the induced graph. -/
private theorem make_rows {U : Set (Fin n)} {m : ℕ} (hn : n ≤ m)
    (hc : ((edgeGraph n E).induce U).Connected) :
    ∃ R : Rows, Ranked n E R ∧ vertices n R = U ∧ (∀ a ∈ R, a.2.2.length = a.1) ∧
      (bitEncode R).length ≤ rowLimit m := by
  classical
  let G := (edgeGraph n E).induce U
  obtain ⟨r⟩ := hc.nonempty
  let row (v : U) := (v.val.val, G.dist r v, List.replicate v.val.val false)
  let R := Finset.univ.toList.map row
  have mem (v : U) : row v ∈ R := List.mem_map.mpr ⟨v, by simp, rfl⟩
  refine ⟨R, ⟨row r, mem r, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨v.val.isLt, ?_⟩
    by_cases h : v = r
    · exact Or.inl (by rw [h])
    obtain ⟨w, hw, hd⟩ := SimpleGraph.exists_parent hc h
    exact Or.inr ⟨row w, mem w, Nat.lt_of_succ_le hd.le,
      joined_iff.mpr (SimpleGraph.induce_adj.mp hw)⟩
  · ext v
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      exact (show w.val = v from Fin.ext he) ▸ w.property
    · exact fun h => ⟨_, mem ⟨v, h⟩, rfl⟩
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact List.length_replicate
  · have hcard : Fintype.card U ≤ m := by
      exact (Fintype.card_subtype_le (fun x => x ∈ U)).trans ((Fintype.card_fin n).le.trans hn)
    apply enumeration_bound row hcard
    intro v
    obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist r v
    have hd : G.dist r v < m := he ▸ hp.length_lt.trans_le hcard
    have hv := v.val.isLt.trans_le hn
    have hv' := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
    have hd' := Nat.size_le.mpr (hd.trans Nat.lt_two_pow_self)
    change (delimit (bitEncode v.val.val) ++ (delimit (bitEncode (G.dist r v)) ++
      bitEncode (List.replicate v.val.val false))).length ≤ 7 * m + 2
    rw [List.length_append, List.length_append, length_delimit, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, List.length_replicate]
    omega

private theorem make_tree {m : ℕ} (hn : n ≤ m) (he : Simple n E) (ht : (edgeGraph n E).IsTree) :
    ∃ R, TreeCheck n E R ∧ (bitEncode R).length ≤ rowLimit m := by
  obtain ⟨R, hr, hu, hlen, hb⟩ := make_rows hn
    ((SimpleGraph.induceUnivIso _).connected_iff.mpr ht.connected)
  have hsize := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [he.count, Nat.card_fin] at hsize
  have pred (j : ℕ) (hj : j < n) : Precedes R (j + 1) := by
    have hmem : (⟨j, hj⟩ : Fin n) ∈ vertices n R := hu.symm ▸ Set.mem_univ _
    obtain ⟨a, ha, eq⟩ := hmem
    exact ⟨a, ha, hlen a ha, congrArg Nat.succ ((hlen a ha).trans eq)⟩
  refine ⟨R, ⟨hr, ⟨?_, ?_⟩, hsize, ?_⟩, hb⟩
  · exact hsize ▸ pred E.length (by omega)
  · obtain ⟨_, _, hstep⟩ := hr
    intro a ha
    have hlt := (hstep a ha).1
    cases h : a.1 with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (pred j (by omega))
  · intro e h
    obtain ⟨ha, hb, hab, _⟩ := he.2 e h
    exact ⟨ha, hb, hab⟩

private def certLimit (m : ℕ) :=
  2 * rowLimit m + 1 + (2 * rowLimit m + 1 + m * (2 * (2 * m + 1 + rowLimit m) + 1))

private theorem complete {x : List Bool} (hx : bitDecode x = some (n, E, k, F))
    (hw : WellFormed (n, E, k, F)) (h : GraphMinorTestingFeasible (n, E, k, F)) :
    ∃ c, Accepts (n, E, k, F) c ∧ (bitEncode c).length ≤ certLimit (x.length + 1) := by
  classical
  let m := x.length + 1
  have he : Simple n E := hw.1.1
  have hf : Simple k F := hw.1.2
  have ht : (edgeGraph n E).IsTree := hw.2.1
  have hu : (edgeGraph k F).IsTree := hw.2.2
  have hn : n ≤ m := by
    have hsize := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    rw [he.count, Nat.card_fin] at hsize
    exact hsize ▸ Nat.succ_le_succ (decoded_middle_list_length_le hx)
  have hk : k ≤ m := by
    have hsize := (SimpleGraph.isTree_iff_connected_and_card.mp hu).2
    rw [hf.count, Nat.card_fin] at hsize
    have hlen := decoded_snd_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
    have h₁ := length_afterFrame_le x
    have h₂ := length_afterFrame_le (afterFrame x)
    exact hsize ▸ Nat.succ_le_succ (hlen.trans (h₂.trans h₁))
  obtain ⟨R, hr, hrlen⟩ := make_tree hn he ht
  obtain ⟨S, hs, hslen⟩ := make_tree hk hf hu
  obtain ⟨B, hB⟩ := (isMinor_iff_exists_branchSetModel _ _).mp h
  have supply (i : Fin k) := make_rows (E := E) (U := B i) hn (hB.connected i)
  choose T hT hverts hpad hlen using supply
  let branch (i : Fin k) := (i.val, T i)
  let L := Finset.univ.toList.map branch
  have hmem (i : Fin k) : branch i ∈ L := List.mem_map.mpr ⟨i, by simp, rfl⟩
  have belongs (i : Fin k) (a : ℕ × ℕ × List Bool) (ha : a ∈ T i) :
      ∃ u ∈ B i, (u : Fin n).val = a.1 := by
    obtain ⟨r, _, step⟩ := hT i
    refine ⟨⟨a.1, (step _ ha).1⟩, ?_, rfl⟩
    rw [← hverts]
    exact ⟨a, ha, rfl⟩
  refine ⟨(R, S, L), ⟨hr, hs, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨_, _, step⟩ := hs.1
    exact ⟨_, hmem ⟨a.1, (step _ ha).1⟩, rfl⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact hT i
  · intro b hb d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    constructor
    · intro a ha c hc eq
      obtain ⟨u, hu, eu⟩ := belongs i a ha
      obtain ⟨v, hv, ev⟩ := belongs j c hc
      have huv : u = v := Fin.ext (eu.trans (eq.trans ev.symm))
      by_cases hij : i = j
      · rw [hij]
      exact absurd (huv ▸ hu) (Set.disjoint_left.mp (hB.disjoint hij) · hv)
    · intro hj
      have hadj : (edgeGraph k F).Adj i j := joined_iff.mp hj
      obtain ⟨u, hu, v, hv, huv⟩ := hB.edge hadj
      have hu' : (u : Fin n) ∈ vertices n (T i) := (hverts i).symm ▸ hu
      have hv' : (v : Fin n) ∈ vertices n (T j) := (hverts j).symm ▸ hv
      obtain ⟨a, ha, ea⟩ := hu'
      obtain ⟨c, hc, ec⟩ := hv'
      refine ⟨a, ha, c, hc, ?_⟩
      rw [ea, ec]
      exact joined_iff.mpr huv
  · have hL : (bitEncode L).length ≤ m * (2 * (2 * m + 1 + rowLimit m) + 1) := by
      apply enumeration_bound branch ((Fintype.card_fin k).le.trans hk)
      intro i
      change (delimit (bitEncode i.val) ++ bitEncode (T i)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have hi := Nat.size_le.mpr ((i.isLt.trans_le hk).trans Nat.lt_two_pow_self)
      have := hlen i
      omega
    change (delimit (bitEncode R) ++ (delimit (bitEncode S) ++ bitEncode L)).length ≤ certLimit m
    rw [List.length_append, List.length_append, length_delimit, length_delimit, certLimit]
    omega

/-! ### The verifier on bit strings -/

private theorem exists_verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts i c := by
  have hE := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hG := polyDecodable_prod polyDecodable_nat hE
  have hI : PolyDecodable GraphMinorTestingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hE hG)
  have hR : PolyDecodable Rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool)))
  have hC : PolyDecodable Certificate := polyDecodable_prod hR (polyDecodable_prod hR
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hR)))
  obtain ⟨g, hg, eg⟩ := test_accepts
  let raw (s : List Bool) := (bitDecode (α := GraphMinorTestingInstance × Certificate) s).isSome &&
    g s
  have hp : IsPolyTime raw := IsPolyTime.combine Bool.and
    (polyDecodable_prod hI hC id ⟨Turing.idComputableInPolyTime bitEncode⟩) hg
  refine ⟨fun q => raw (delimit q.1 ++ q.2), ?_, fun x w => ?_⟩
  · have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
    apply polyFromRaw ((polyPack (polyFirstFrame.comp readBits)
      (polyAfterFrame.comp readBits)).comp hp)
    rintro ⟨x, w⟩
    change raw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = raw (delimit x ++ w)
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · simp only [raw, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, h⟩, hg'⟩
      exact ⟨i, c, (decode_context.mp h).1, (decode_context.mp h).2, (eg _ _ h).mp hg'⟩
    · rintro ⟨i, c, hi, hc, ha⟩
      have h := decode_context.mpr ⟨hi, hc⟩
      exact ⟨⟨_, h⟩, (eg _ _ h).mpr ha⟩

/-- **TREE MINOR CONTAINMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treeMinorContainment_mem_NP :
    treeMinorContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hp, hv⟩ := exists_verifier
  let m : Polynomial ℕ := Polynomial.X + 1
  let r := m * (2 * (7 * m + 2) + 1)
  let p := 2 * r + 1 + (2 * r + 1 + m * (2 * (2 * m + 1 + r) + 1))
  refine ⟨p, V, hp, fun x => ?_⟩
  have bound : p.eval x.length = certLimit (x.length + 1) := by
    simp [p, m, r, rowLimit, certLimit]
  simp only [treeMinorContainmentDec, hv, bound]
  cases hx : bitDecode (α := GraphMinorTestingInstance) x with
  | none => simp
  | some i =>
    obtain ⟨n, E, k, F⟩ := i
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw h
      exact ⟨bitEncode c, hl, _, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨_, _, i, ⟨R, S, L⟩, rfl, _, ha⟩
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment
