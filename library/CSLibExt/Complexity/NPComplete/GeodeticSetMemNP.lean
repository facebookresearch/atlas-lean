/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeodeticSetDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# GEODETIC SET belongs to NP

The certificate supplies the proposed set, a vertex enumeration and BFS levels from every root.
A decreasing neighbour gives a walk to the root; conversely, levels start at zero and increase
by at most one across an edge. Thus every supplied level is the true distance, even if several
records name the same ordered pair. Coverage then needs only one addition per candidate triple.

The verifier loops over supplied lists, never up to a binary input number. A connected graph has
at most twice the edge count plus one vertices, so the full table has polynomial encoding length.
The GRAPH COLORING verifier with as many colours as vertices checks the edge-list conventions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeodeticSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Table := List (ℕ × ℕ × ℕ)
private abbrev Cert := Edges × List ℕ × List ℕ × Table

private def Enumerates (n : ℕ) (V : List ℕ) : Prop :=
  0 ∈ V ∧ ∀ v ∈ V, v < n ∧ (v + 1 = n ∨ ∃ w ∈ V, v + 1 = w)

private def JoinedByEdge (E : Edges) (v w : ℕ) : Prop :=
  ¬ v = w ∧ ((v, w) ∈ E ∨ (w, v) ∈ E)

/-- Each record `(r, v, d)` claims `v` is at level `d` from `r`. Check totality, a descent
from each non-root and a one-sided bound on the level increase for every ordered adjacent pair. -/
private def Levels (n : ℕ) (E : Edges) (V : List ℕ) (T : Table) : Prop :=
  (∀ r ∈ V, ∀ v ∈ V, ∃ a ∈ T, a.1 = r ∧ a.2.1 = v) ∧
  (∀ a ∈ T, a.1 < n ∧ a.2.1 < n ∧
    ((a.1 = a.2.1 ∧ a.2.2 = 0) ∨ (¬ a.1 = a.2.1 ∧
      ∃ b ∈ T, b.1 = a.1 ∧ JoinedByEdge E a.2.1 b.2.1 ∧ b.2.2 < a.2.2))) ∧
  (∀ a ∈ T, ∀ b ∈ T, a.1 = b.1 → JoinedByEdge E a.2.1 b.2.1 →
    (¬ b.2.2 < a.2.2) ∨ b.2.2 + 1 = a.2.2)

/-- Use records for `(u, x)`, `(x, v)` and `(u, v)` with both endpoints in the proposed set. -/
private def Covers (S V : List ℕ) (T : Table) : Prop :=
  ∀ x ∈ V, ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
    a.1 ∈ S ∧ b.2.1 ∈ S ∧ a.2.1 = x ∧ b.1 = x ∧ c.1 = a.1 ∧ c.2.1 = b.2.1 ∧
      a.2.2 + b.2.2 = c.2.2

private def Accept (i : GeodeticSetInstance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧ 0 < i.2.2 ∧
  c.2.1.length ≤ i.2.2 ∧ Enumerates i.1 c.2.2.1 ∧ Levels i.1 i.2.1 c.2.2.1 c.2.2.2 ∧
  Covers c.2.1 c.2.2.1 c.2.2.2

/-! ### Polynomial tests on decoded fields

A reader preserves successful decoding, not necessarily the spelling of a binary number.
Each bounded quantifier pairs the current context with one frame from a supplied list.
-/

section Tests

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

/-- `Reads f`: some polynomial-time map on bit strings sends every bit string that decodes to `x`
to one that decodes to `f x`. -/
@[expose] public def Reads (f : X → A) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ ⦃s x⦄, bitDecode s = some x → bitDecode (g s) = some (f x)

/-- `Tests P`: some polynomial-time Boolean function on bit strings is `true` on a bit string that
decodes to `x` exactly when `P x` holds. -/
@[expose] public def Tests (P : X → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧
    ∀ ⦃s x⦄, bitDecode s = some x → (g s = true ↔ P x)

/-- The identity is read in polynomial time. -/
public theorem Reads.input : Reads (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

/-- A constant map is read in polynomial time. -/
public theorem Reads.const (a : A) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

/-- The first component of a map read in polynomial time is read in polynomial time. -/
public theorem Reads.fst {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨_, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun _ _ hx => (decode_pair_fields (h hx)).1⟩

/-- The second component of a map read in polynomial time is read in polynomial time. -/
public theorem Reads.snd {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨_, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun _ _ hx => (decode_pair_fields (h hx)).2⟩

private theorem Reads.pair {f : X → A} {g : X → B} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨_, ha, h⟩ := hf
  obtain ⟨_, hb, k⟩ := hg
  refine ⟨_, polyPack ha hb, fun s x hx => ?_⟩
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, h hx, k hx, Option.map_some]

variable {P Q : X → Prop} {a b c : X → ℕ} {L : X → List A}

/-- The conjunction of two properties tested in polynomial time is tested in polynomial time. -/
public theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, ha, h⟩ := hp
  obtain ⟨_, hb, k⟩ := hq
  refine ⟨_, combine Bool.and ha hb, fun _ _ hx => ?_⟩
  simp only [Bool.and_eq_true, h hx, k hx]

/-- The disjunction of two properties tested in polynomial time is tested in polynomial time. -/
public theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∨ Q x) := by
  obtain ⟨_, ha, h⟩ := hp
  obtain ⟨_, hb, k⟩ := hq
  refine ⟨_, combine Bool.or ha hb, fun _ _ hx => ?_⟩
  simp only [Bool.or_eq_true, h hx, k hx]

/-- The negation of a property tested in polynomial time is tested in polynomial time. -/
public theorem Tests.not (hp : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨_, ha, h⟩ := hp
  refine ⟨_, polyNotB ha, fun _ _ hx => ?_⟩
  simp [← h hx]

/-- An implication between two properties tested in polynomial time is tested in polynomial
time. -/
public theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) := by
  simpa only [imp_iff_not_or] using hp.not.or hq

/-- Equality of two natural numbers read in polynomial time is tested in polynomial time. -/
public theorem Tests.eq (ha : Reads a) (hb : Reads b) : Tests (fun x => a x = b x) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  refine ⟨_, polyNatEq hf hg, fun _ _ hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h hx), Option.some.inj (k hx)]

/-- The strict order of two natural numbers read in polynomial time is tested in polynomial
time. -/
public theorem Tests.lt (ha : Reads a) (hb : Reads b) : Tests (fun x => a x < b x) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  refine ⟨_, polyNatLt hf hg, fun _ _ hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h hx), Option.some.inj (k hx)]

private theorem Tests.add (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => a x + b x = c x) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  obtain ⟨_, hj, l⟩ := hc
  refine ⟨_, ResourceConstrainedScheduling.polyAddEq hf hg hj, fun _ _ hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h hx), Option.some.inj (k hx), Option.some.inj (l hx)]

private theorem Tests.length (hl : Reads L) (ha : Reads a) :
    Tests (fun x => (L x).length ≤ a x) := by
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨_, hg, k⟩ := ha
  refine ⟨_, polyNotB (polyFrameLt hg hf), fun _ _ hx => ?_⟩
  simp [frameLt_decode (h hx), Option.some.inj (k hx)]

/-- If the list `L x` is read and `R x y` is tested in polynomial time, then so is whether some
`y ∈ L x` has `R x y`. -/
public theorem Tests.any {R : X → A → Prop} (hl : Reads L)
    (hr : Tests (fun p : X × A => R p.1 p.2)) : Tests (fun x => ∃ y ∈ L x, R x y) := by
  classical
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨g, hg, k⟩ := hr
  let F := fun s t => g (delimit s ++ t)
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := F) ((polyPack polyFirstFrame polyAfterFrame).comp hg) hid hf,
    fun s x hx => ?_⟩
  rw [anyF_decode (Q := fun y => decide (R x y)) (h hx) (fun t y hy => ?_)]
  · simp
  · have hxy : bitDecode (delimit s ++ t) = some (x, y) := by
      simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]
    exact Bool.eq_iff_iff.mpr ((k hxy).trans decide_eq_true_iff.symm)

/-- If the list `L x` is read and `R x y` is tested in polynomial time, then so is whether every
`y ∈ L x` has `R x y`. -/
public theorem Tests.all {R : X → A → Prop} (hl : Reads L)
    (hr : Tests (fun p : X × A => R p.1 p.2)) : Tests (fun x => ∀ y ∈ L x, R x y) := by
  simpa only [not_exists, not_and, not_not] using
    (Tests.any (R := fun x y => ¬ R x y) hl hr.not).not

/-- The original context is still available inside a loop over `B`. -/
private theorem Reads.weaken {f : X → A} (hf : Reads f) : Reads (fun p : X × B => f p.1) := by
  obtain ⟨_, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => h (decode_pair_fields hx).1⟩

/-- Membership of a natural number read in polynomial time in a list read in polynomial time is
tested in polynomial time. -/
public theorem Tests.mem {l : X → List ℕ} (ha : Reads a) (hl : Reads l) :
    Tests (fun x => a x ∈ l x) := by
  simpa using Tests.any (R := fun x y => a x = y) hl (Tests.eq ha.weaken Reads.input.snd)

private theorem Tests.edge {E : X → Edges} (ha : Reads a) (hb : Reads b) (he : Reads E) :
    Tests (fun x => (a x, b x) ∈ E x) := by
  simpa [← Prod.mk.injEq] using
    Tests.any (R := fun x y => a x = y.1 ∧ b x = y.2) he
      ((Tests.eq ha.weaken Reads.input.snd.fst).and (Tests.eq hb.weaken Reads.input.snd.snd))

private theorem Tests.joined {E : X → Edges} (he : Reads E) (ha : Reads a) (hb : Reads b) :
    Tests (fun x => JoinedByEdge (E x) (a x) (b x)) :=
  (Tests.eq ha hb).not.and ((Tests.edge ha hb he).or (Tests.edge hb ha he))

private theorem Tests.colours {E C : X → Edges} (hn : Reads a) (he : Reads E) (hc : Reads C) :
    Tests (fun x => GraphColoring.Verification.ok (a x) (a x) (E x) (C x) = true) := by
  obtain ⟨_, hf, h⟩ := hn.pair (he.pair hn)
  obtain ⟨_, hg, k⟩ := hc
  refine ⟨_, (polyPair hf hg).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun _ _ hx => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, h hx, k hx]

end Tests

-- Each rule removes one connective, bounded quantifier or field projection from the check.
private theorem tests_accept : Tests (fun p : GeodeticSetInstance × Cert => Accept p.1 p.2) := by
  unfold Accept Enumerates Levels Covers
  repeat' first
    | apply Tests.joined
    | apply Tests.and
    | apply Tests.or
    | apply Tests.all
    | apply Tests.any
    | apply Tests.mem
    | apply Tests.add
    | apply Tests.eq
    | apply Tests.lt
    | apply Tests.length
    | apply Tests.colours
    | apply Tests.not
    | apply Tests.imp
    | exact Reads.input
    | apply Reads.fst
    | apply Reads.snd
    | exact Reads.const _

private theorem verifier : ∃ f : List Bool × List Bool → Bool, IsPolyTime f ∧
    ∀ x w, f (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨g, hg, hk⟩ := tests_accept
  let f := fun q : List Bool × List Bool =>
    (bitDecode (α := GeodeticSetInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      g (delimit q.1 ++ q.2)
  refine ⟨f, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have he := polyDecodable_list (polyDecodable_prod hn hn)
    have hl := polyDecodable_list hn
    have ht := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))
    have hi : PolyDecodable GeodeticSetInstance := polyDecodable_prod hn (polyDecodable_prod he hn)
    have hc : PolyDecodable Cert :=
      polyDecodable_prod he (polyDecodable_prod hl (polyDecodable_prod hl ht))
    have hp := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hg)
    refine polyFromRaw hp fun ⟨x, w⟩ => ?_
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [f, h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hi : bitDecode (α := GeodeticSetInstance) x with
    | none => simp [f, hi]
    | some i =>
      cases hc : bitDecode (α := Cert) w with
      | none => simp [f, hc]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
          simp only [Option.bind_some, hi, hc, Option.map_some]
        simpa [f, hi, hc] using hk h

/-! ### Soundness of the distance table -/

variable {n : ℕ} {E : Edges} {V : List ℕ} {T : Table}

private theorem joined_iff {u v : Fin n} : JoinedByEdge E u v ↔ (edgeGraph n E).Adj u v := by
  simp only [JoinedByEdge, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj, ne_eq]

private theorem Enumerates.mem (h : Enumerates n V) (v : Fin n) : v.val ∈ V := by
  suffices ∀ k, k < n → k ∈ V from this _ v.isLt
  intro k
  induction k with
  | zero => exact fun _ => h.1
  | succ k ih =>
    intro hk
    rcases (h.2 k (ih (by omega))).2 with he | ⟨w, hw, he⟩
    · omega
    · exact he.symm ▸ hw

private theorem Levels.record (h : Levels n E V T) (hv : Enumerates n V) (r v : Fin n) :
    ∃ d, (r.val, v.val, d) ∈ T := by
  obtain ⟨⟨s, w, d⟩, ht, hr, he⟩ := h.1 _ (hv.mem r) _ (hv.mem v)
  exact ⟨d, by simpa only [← hr, ← he] using ht⟩

-- Following decreasing labels both proves reachability and bounds the distance from above.
private theorem Levels.reach (h : Levels n E V T) (r v : Fin n) {d : ℕ}
    (ha : (r.val, v.val, d) ∈ T) :
    (edgeGraph n E).Reachable r v ∧ (edgeGraph n E).dist r v ≤ d := by
  induction d using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    rcases (h.2.1 _ ha).2.2 with ⟨he, -⟩ | ⟨-, ⟨s, w, e⟩, hb, hs, hj, hl⟩
    · obtain rfl : r = v := Fin.ext he
      exact ⟨SimpleGraph.Reachable.rfl, by simp⟩
    · dsimp only at hs hj hl
      subst s
      let u : Fin n := ⟨w, (h.2.1 _ hb).2.1⟩
      have hadj : (edgeGraph n E).Adj u v :=
        ((joined_iff (u := v) (v := u)).mp hj).symm
      obtain ⟨hr, hd⟩ := ih e hl u hb
      have ht := hadj.reachable.dist_triangle_right r
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
      exact ⟨hr.trans hadj.reachable, by omega⟩

-- Along a shortest walk, no label can exceed the number of steps from the root.
private theorem Levels.exact_dist (h : Levels n E V T) (hv : Enumerates n V)
    (hc : (edgeGraph n E).Connected) (r v : Fin n) {d : ℕ} (ha : (r.val, v.val, d) ∈ T) :
    d = (edgeGraph n E).dist r v := by
  refine le_antisymm ?_ (h.reach r v ha).2
  generalize he : (edgeGraph n E).dist r v = k
  induction k using Nat.strong_induction_on generalizing v d with
  | _ k ih =>
    by_cases hr : v = r
    · subst v
      rcases (h.2.1 _ ha).2.2 with ⟨-, hd⟩ | ⟨hne, -⟩
      · exact (show d = 0 from hd).le.trans (Nat.zero_le _)
      · exact (hne rfl).elim
    obtain ⟨u, hu, hp⟩ := SimpleGraph.exists_parent hc hr
    obtain ⟨e, hb⟩ := h.record hv r u
    have hl := ih _ (by omega : (edgeGraph n E).dist r u < k) u hb rfl
    have hbnd := h.2.2 _ ha _ hb rfl (joined_iff.mpr hu)
    dsimp only at hbnd
    omega

private theorem on_shortest_iff {G : SimpleGraph (Fin n)} (hc : G.Connected) (u x v : Fin n) :
    (∃ p : G.Walk u v, p.length = G.dist u v ∧ x ∈ p.support) ↔
      G.dist u x + G.dist x v = G.dist u v := by
  constructor
  · rintro ⟨p, hp, hx⟩
    refine le_antisymm ?_ hc.dist_triangle
    have h := Nat.add_le_add (SimpleGraph.dist_le (p.takeUntil x hx))
      (SimpleGraph.dist_le (p.dropUntil x hx))
    rwa [← SimpleGraph.Walk.length_append, p.take_spec hx, hp] at h
  · intro h
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u x
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x v
    exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append, hp, hq, h],
      (SimpleGraph.Walk.mem_support_append_iff p q).mpr (Or.inl p.end_mem_support)⟩

private theorem sound {i : GeodeticSetInstance} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ GeodeticSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, S, V, T⟩ := c
  obtain ⟨hg, hk, hs, hv, ht, hx⟩ := h
  dsimp only at hg hk hs hv ht hx
  have hn := (hv.2 0 hv.1).1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : (edgeGraph n E).Connected := by
    refine ⟨fun r v => ?_⟩
    obtain ⟨_, ha⟩ := ht.record hv r v
    exact (ht.reach r v ha).1
  let F := Finset.univ.filter fun v : Fin n => v.val ∈ S
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, hc, hk⟩, F, ?_, fun x => ?_⟩
  · have hsub : F.map Fin.valEmbedding ⊆ S.toFinset := by
      intro a ha
      obtain ⟨v, hmem, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hmem).2
    rw [← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le S).trans hs)
  · obtain ⟨⟨r, y, d⟩, ha, ⟨z, v, e⟩, hb, ⟨s, w, f⟩, hsum, hr, hv', hy, hz, h₁, h₂, hd⟩ :=
      hx _ (hv.mem x)
    dsimp only at hy hz h₁ h₂ hd hr hv'
    subst y z s w
    let u : Fin n := ⟨r, (ht.2.1 _ ha).1⟩
    let t : Fin n := ⟨v, (ht.2.1 _ hb).2.1⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, (on_shortest_iff hc u x t).mpr ?_⟩
    rwa [← ht.exact_dist hv hc u x ha, ← ht.exact_dist hv hc x t hb,
      ← ht.exact_dist hv hc u t hsum]

/-! ### Constructing a short certificate -/

private noncomputable def distances (n : ℕ) (E : Edges) : Table :=
  (Finset.univ : Finset (Fin n × Fin n)).toList.map fun p =>
    (p.1.val, p.2.val, (edgeGraph n E).dist p.1 p.2)

private theorem mem_distances (r v : Fin n) :
    (r.val, v.val, (edgeGraph n E).dist r v) ∈ distances n E :=
  List.mem_map.mpr ⟨(r, v), by simp, rfl⟩

private theorem distances_levels (hc : (edgeGraph n E).Connected) :
    Levels n E (List.range n) (distances n E) := by
  refine ⟨fun r hr v hv => ?_, fun a ha => ?_, fun a ha b hb => ?_⟩
  · exact ⟨_, mem_distances ⟨r, List.mem_range.mp hr⟩ ⟨v, List.mem_range.mp hv⟩, rfl, rfl⟩
  · obtain ⟨⟨r, v⟩, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨r.isLt, v.isLt, ?_⟩
    by_cases he : v = r
    · subst v
      exact Or.inl ⟨rfl, SimpleGraph.dist_self⟩
    obtain ⟨u, hu, hp⟩ := SimpleGraph.exists_parent hc he
    exact Or.inr ⟨fun h => he (Fin.ext h.symm), _, mem_distances r u, rfl,
      joined_iff.mpr hu, Nat.lt_of_succ_le hp.le⟩
  · obtain ⟨⟨r, v⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨s, u⟩, _, rfl⟩ := List.mem_map.mp hb
    dsimp only
    intro he hj
    obtain rfl : r = s := Fin.ext he
    have hadj := (joined_iff.mp hj).symm
    have h := hadj.reachable.dist_triangle_right r
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h
    omega

-- Every vertex other than a fixed root occurs in the edge list.
private theorem vertex_bound (hc : (edgeGraph n E).Connected) : n ≤ 2 * E.length + 1 := by
  obtain ⟨r⟩ := hc.nonempty
  let L := r.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have hsub : Finset.range n ⊆ L.toFinset := by
    intro x hx
    let v : Fin n := ⟨x, Finset.mem_range.mp hx⟩
    apply List.mem_toFinset.mpr
    by_cases he : v = r
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val he))
    obtain ⟨u, hu, -⟩ := SimpleGraph.exists_parent hc he
    apply List.mem_cons.mpr
    right
    apply List.mem_append.mpr
    rcases (joined_iff.mpr hu).2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa [L, two_mul] using (Finset.card_le_card hsub).trans (List.toFinset_card_le L)

private theorem distances_length (hc : (edgeGraph n E).Connected) :
    (bitEncode (distances n E)).length ≤ n * n * (2 * (5 * n + 2) + 1) := by
  have hl : (distances n E).length = n * n := by simp [distances]
  rw [← hl]
  refine MaximumLeafSpanningTree.length_encode_list_le _ fun a ha => ?_
  obtain ⟨⟨u, v⟩, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist u v
  have hd := hp.length_lt
  rw [he, Fintype.card_fin] at hd
  have hs : ∀ k : ℕ, k < n → k.size ≤ n := fun _ h => Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
  change (delimit (bitEncode u.val) ++ (delimit (bitEncode v.val) ++
    bitEncode ((edgeGraph n E).dist u v))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs _ u.isLt
  have := hs _ v.isLt
  have := hs _ hd
  omega

private noncomputable def budget : Polynomial ℕ :=
  let m := 2 * Polynomial.X + 1
  2 * (Polynomial.X * (6 * (2 * Polynomial.X) + 3)) + 1 +
    (2 * (m * (2 * m + 1)) + 1 + (2 * (m * (2 * m + 1)) + 1 +
      m * m * (2 * (5 * m + 2) + 1)))

private theorem complete {x : List Bool} {K : ℕ} (hx : bitDecode x = some (n, E, K))
    (hw : WellFormed (n, E, K)) (hf : GeodeticSetFeasible (n, E, K)) :
    ∃ c, Accept (n, E, K) c ∧ (bitEncode c).length ≤ budget.eval x.length := by
  obtain ⟨hg, hc, hk⟩ := hw
  change (edgeGraph n E).Connected at hc
  obtain ⟨F, hf, hcov⟩ := hf
  change Finset (Fin n) at F
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hC, hl, hb⟩ := GraphColoring.Verification.complete (K := n) hg hcol
  let S := F.toList.map Fin.val
  have hS : S.length = F.card := by simp [S]
  have hmem : ∀ v ∈ F, v.val ∈ S := fun v hv => List.mem_map.mpr ⟨v, by simpa, rfl⟩
  refine ⟨(C, S, List.range n, distances n E), ?_, ?_⟩
  · refine ⟨hC, hk, hS.le.trans hf, ?_, distances_levels hc, fun x hx => ?_⟩
    · obtain ⟨u⟩ := hc.nonempty
      refine ⟨List.mem_range.mpr (Nat.zero_le u.val |>.trans_lt u.isLt), fun v hv => ?_⟩
      have hvn := List.mem_range.mp hv
      refine ⟨hvn, or_iff_not_imp_left.mpr fun h => ⟨v + 1, List.mem_range.mpr ?_, rfl⟩⟩
      omega
    · let z : Fin n := ⟨x, List.mem_range.mp hx⟩
      obtain ⟨u, hu, v, hv, hp⟩ := hcov z
      exact ⟨_, mem_distances u z, _, mem_distances z v, _, mem_distances u v,
        hmem _ hu, hmem _ hv, rfl, rfl, rfl, rfl, (on_shortest_iff hc u z v).mp hp⟩
  · have hm := decoded_middle_list_length_le hx
    have hn : n ≤ 2 * x.length + 1 := (vertex_bound hc).trans (by omega)
    have h₁ := GraphColoring.Verification.witness_length_le C _ hb
    rw [hl] at h₁
    have h₂ := bounded_nat_list_encode_length_le S n (by rw [hS]; simpa using F.card_le_univ)
      (by intro a ha; obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha; exact v.isLt)
    have h₃ := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      (fun _ h => List.mem_range.mp h)
    have h₄ := distances_length hc
    change (delimit (bitEncode C) ++ (delimit (bitEncode S) ++
      (delimit (bitEncode (List.range n)) ++ bitEncode (distances n E)))).length ≤ _
    simp only [List.length_append, length_delimit, budget, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    grw [h₁, h₂, h₃, h₄]
    gcongr

/-- **GEODETIC SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem geodeticSet_mem_NP :
    geodeticSetDec ∈ Cslib.Complexity.NP := by
  obtain ⟨f, hf, he⟩ := verifier
  refine ⟨budget, f, hf, fun x => ?_⟩
  cases hx : bitDecode (α := GeodeticSetInstance) x with
  | none => simp [geodeticSetDec, hx, he]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [geodeticSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw h
      exact ⟨bitEncode c, hl, (he _ _).mpr ⟨_, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i, c, hi, -, h⟩ := (he x w).mp hv
      rw [hx, Option.some.injEq] at hi
      subst i
      exact sound h

end MetaMathlibExt.Complexity.NPComplete.GeodeticSet
