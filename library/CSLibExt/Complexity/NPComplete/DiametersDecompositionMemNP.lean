/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Diam
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DIAMETERS DECOMPOSITION belongs to NP

The certificate gives a distance table for each factor. Entries of value one specify the edges.
A step to a smaller label proves an upper bound on distance; the requirement that labels change
by at most one along an edge proves the reverse bound. Both tables must attain the same maximum.
The verifier loops over supplied lists, not the binary vertex count. In a yes-instance every
vertex except possibly vertex zero is an endpoint of an input edge, so the tables are small.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Well-formedness of an instance: well-formed for GRAPH COLORING (the edge list describes a
simple graph on `Fin n`), `n ≥ 1`, and `0 < K`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.1 ∧ 0 < i.2.2

/-- The graph decomposes into two edge-disjoint factors `F₁`, `F₂` with equal diameters, the
diameter of `F₁` being at most `K`. -/
def DiametersDecompositionFeasible (i : GraphColoringInstance) : Prop :=
  ∃ F₁ F₂ : SimpleGraph (Fin i.1), F₁ ⊔ F₂ = Graph i ∧ Disjoint F₁ F₂ ∧
    F₁.ediam = F₂.ediam ∧ F₁.ediam ≤ (i.2.2 : ℕ∞)

open Classical in
/-- DIAMETERS DECOMPOSITION as a decision problem over bitstrings. -/
noncomputable def diametersDecompositionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ DiametersDecompositionFeasible i)
  | none => false

/-! ### Local checks -/

private abbrev Table := List (ℕ × ℕ × ℕ)
private abbrev Edges := List (ℕ × ℕ)

/-- A GRAPH COLORING witness for well-formedness (using `n` colors), a vertex list, the
common diameter and two lists of triples `(source, target, distance)`. -/
private abbrev Certificate := Edges × List ℕ × ℕ × Table × Table

private def unitEntry (T : Table) (x y : ℕ) : Prop :=
  ∃ r ∈ T, r.1 = x ∧ r.2.1 = y ∧ r.2.2 = 1

private def link (T : Table) (x y : ℕ) : Prop :=
  ¬ x = y ∧ (unitEntry T x y ∨ unitEntry T y x)

private def inputEdge (E : Edges) (x y : ℕ) : Prop :=
  ¬ x = y ∧ ((∃ e ∈ E, e.1 = x ∧ e.2 = y) ∨ (∃ e ∈ E, e.1 = y ∧ e.2 = x))

private def covers (n : ℕ) (V : List ℕ) : Prop :=
  (∃ v ∈ V, v = 0) ∧ ∀ v ∈ V, v < n ∧ (v + 1 = n ∨ ∃ w ∈ V, v + 1 = w)

/-- Every pair has a record and the maximum is `d`. Diagonal labels vanish, other labels
admit a descent, and each strict decrease along an edge has size one. These conditions force
all records of a pair to agree, so the verifier need not separately test uniqueness. -/
private def valid (n d : ℕ) (V : List ℕ) (T : Table) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, ∃ r ∈ T, r.1 = x ∧ r.2.1 = y) ∧
  (∃ r ∈ T, r.2.2 = d) ∧
  ∀ r ∈ T, r.1 < n ∧ r.2.1 < n ∧ r.2.2 ≤ d ∧
    (r.1 = r.2.1 → r.2.2 = 0) ∧
    (r.1 = r.2.1 ∨ ∃ s ∈ T, s.1 = r.1 ∧ link T r.2.1 s.2.1 ∧ s.2.2 < r.2.2) ∧
    ∀ s ∈ T, s.1 = r.1 → link T r.2.1 s.2.1 → s.2.2 < r.2.2 → s.2.2 + 1 = r.2.2

private def splits (E : Edges) (V : List ℕ) (A B : Table) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ((link A x y ∨ link B x y) ↔ inputEdge E x y) ∧
    ¬ (link A x y ∧ link B x y)

private def check (i : GraphColoringInstance) (c : Certificate) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧ 0 < i.1 ∧ 0 < i.2.2 ∧
  c.2.2.1 ≤ i.2.2 ∧ covers i.1 c.2.1 ∧ splits i.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2 ∧
  valid i.1 c.2.2.1 c.2.1 c.2.2.2.1 ∧ valid i.1 c.2.2.1 c.2.1 c.2.2.2.2

/-! ### Polynomial-time tests on decoded data

A field reader need only produce *some* encoding of its result, even on noncanonical inputs.
A bounded quantifier extends the input by one list element, using `allF` or `anyF`.
-/

private abbrev Bits := List Bool

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Field (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem pack_decode {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hx, hy, Option.map_some]

private theorem bitsId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem whole : Field (fun x : α => x) := ⟨_, bitsId, fun _ _ h => h⟩

private theorem Field.left {f : α → β × γ} (h : Field f) : Field fun a => (f a).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Field.right {f : α → β × γ} (h : Field f) : Field fun a => (f a).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem Field.up {f : α → β} (h : Field f) : Field fun a : α × γ => f a.1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => he _ _ (decode_pair_fields hx).1⟩

private theorem Field.pair {f : α → β} {g : α → γ} (h : Field f) (k : Field g) :
    Field fun a => (f a, g a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, polyPack hu hv, fun x a hx => pack_decode (eu x a hx) (ev x a hx)⟩

private theorem numeral (n : ℕ) : Field fun _ : α => n :=
  ⟨_, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode n),
    fun _ _ _ => bitDecode_bitEncode _⟩

variable {f g : α → ℕ} {P Q : α → Prop}

private theorem eqT (h : Field f) (k : Field g) : Test fun a => f a = g a := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, polyNatEq hu hv, fun x a hx => by
    simp only [Option.some.inj (eu x a hx), Option.some.inj (ev x a hx), decide_eq_true_eq]⟩

private theorem ltT (h : Field f) (k : Field g) : Test fun a => f a < g a := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, polyNatLt hu hv, fun x a hx => by
    simp only [Option.some.inj (eu x a hx), Option.some.inj (ev x a hx), decide_eq_true_eq]⟩

private theorem succT (h : Field f) (k : Field g) : Test fun a => f a + 1 = g a := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hu hc hv, fun x a hx => ?_⟩
  simp only [Option.some.inj (eu x a hx), Option.some.inj (ev x a hx), decide_eq_true_eq]
  rfl

private theorem andT (h : Test P) (k : Test Q) : Test fun a => P a ∧ Q a := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun x a hx => by simp [eu x a hx, ev x a hx]⟩

private theorem orT (h : Test P) (k : Test Q) : Test fun a => P a ∨ Q a := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.or hu hv, fun x a hx => by simp [eu x a hx, ev x a hx]⟩

private theorem notT (h : Test P) : Test fun a => ¬ P a := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, polyNotB hu, fun x a hx => by simp [← eu x a hx]⟩

private theorem leT (h : Field f) (k : Field g) : Test fun a => f a ≤ g a := by
  simpa using notT (ltT k h)

private theorem impT (h : Test P) (k : Test Q) : Test fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using orT (notT h) k

private theorem iffT (h : Test P) (k : Test Q) : Test fun a => P a ↔ Q a := by
  simpa only [iff_iff_implies_and_implies] using andT (impT h k) (impT k h)

variable {l : α → List β} {R : α → β → Prop}

private theorem allT (h : Field l) (k : Test fun z : α × β => R z.1 z.2) :
    Test fun a => ∀ b ∈ l a, R a b := by
  classical
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  let F := fun x y => v (delimit x ++ y)
  have hp : IsPolyTime fun s => F (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  refine ⟨_, polyAllF hp bitsId hu, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (R a b)) (eu x a hx) fun y b hy =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact ev _ _ (pack_decode hx hy))]
  simp

private theorem exT (h : Field l) (k : Test fun z : α × β => R z.1 z.2) :
    Test fun a => ∃ b ∈ l a, R a b := by
  classical
  simpa using notT (allT (R := fun a b => ¬ R a b) h (notT k))

end

section
variable {α : Type} [BitstringEncoding α] {x y n d : α → ℕ} {T A B : α → List (ℕ × ℕ × ℕ)}
    {V : α → List ℕ} {E C : α → List (ℕ × ℕ)}

private theorem unitT (ht : Field T) (hx : Field x) (hy : Field y) :
    Test fun a => unitEntry (T a) (x a) (y a) := by
  unfold unitEntry
  refine exT ht ?_
  have r := (whole (α := α × (ℕ × ℕ × ℕ))).right
  exact andT (eqT r.left hx.up) (andT (eqT r.right.left hy.up) (eqT r.right.right (numeral 1)))

private theorem linkT (ht : Field T) (hx : Field x) (hy : Field y) :
    Test fun a => link (T a) (x a) (y a) :=
  andT (notT (eqT hx hy)) (orT (unitT ht hx hy) (unitT ht hy hx))

private theorem edgeT (he : Field E) (hx : Field x) (hy : Field y) :
    Test fun a => inputEdge (E a) (x a) (y a) := by
  unfold inputEdge
  have e := (whole (α := α × (ℕ × ℕ))).right
  refine andT (notT (eqT hx hy)) (orT (exT he ?_) (exT he ?_))
  · exact andT (eqT e.left hx.up) (eqT e.right hy.up)
  · exact andT (eqT e.left hy.up) (eqT e.right hx.up)

private theorem coversT (hn : Field n) (hv : Field V) : Test fun a => covers (n a) (V a) := by
  unfold covers
  have v := (whole (α := α × ℕ)).right
  refine andT (exT hv ?_) (allT hv ?_)
  · exact eqT v (numeral 0)
  · refine andT (ltT v hn.up) (orT (succT v hn.up) (exT hv.up ?_))
    exact succT v.up whole.right

private theorem splitsT (he : Field E) (hv : Field V) (ha : Field A) (hb : Field B) :
    Test fun a => splits (E a) (V a) (A a) (B a) := by
  unfold splits
  refine allT hv ?_
  refine allT hv.up ?_
  have z := whole (α := (α × ℕ) × ℕ)
  have p := linkT ha.up.up z.left.right z.right
  have q := linkT hb.up.up z.left.right z.right
  exact andT (iffT (orT p q) (edgeT he.up.up z.left.right z.right)) (notT (andT p q))

private theorem validT (hn : Field n) (hd : Field d) (hv : Field V) (ht : Field T) :
    Test fun a => valid (n a) (d a) (V a) (T a) := by
  unfold valid
  have r := (whole (α := α × (ℕ × ℕ × ℕ))).right
  refine andT (allT hv ?_) (andT (exT ht ?_) (allT ht ?_))
  · refine allT hv.up ?_
    refine exT ht.up.up ?_
    have z := whole (α := ((α × ℕ) × ℕ) × (ℕ × ℕ × ℕ))
    exact andT (eqT z.right.left z.left.left.right) (eqT z.right.right.left z.left.right)
  · exact eqT r.right.right hd.up
  · have same := eqT r.left r.right.left
    have s := (whole (α := (α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ))).right
    have root := eqT s.left r.left.up
    have edge := linkT ht.up.up r.right.left.up s.right.left
    have lower := ltT s.right.right r.right.right.up
    refine andT (ltT r.left hn.up) (andT (ltT r.right.left hn.up) (andT
      (leT r.right.right hd.up) (andT (impT same (eqT r.right.right (numeral 0)))
        (andT (orT same (exT ht.up ?_)) (allT ht.up ?_)))))
    · exact andT root (andT edge lower)
    · exact impT root (impT edge (impT lower (succT s.right.right r.right.right.up)))

private theorem graphT (hn : Field n) (he : Field E) (hc : Field C) :
    Test fun a => GraphColoring.Verification.ok (n a) (n a) (E a) (C a) = true := by
  obtain ⟨u, hu, eu⟩ := hn.pair (he.pair hn)
  obtain ⟨v, hv, ev⟩ := hc
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hu hv).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, h, fun x a hx => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, eu x a hx, ev x a hx]

end

private theorem checkT : Test fun a : GraphColoringInstance × Certificate => check a.1 a.2 := by
  have i := (whole (α := GraphColoringInstance × Certificate)).left
  have c := (whole (α := GraphColoringInstance × Certificate)).right
  have n := i.left
  have k := i.right.right
  have v := c.right.left
  have d := c.right.right.left
  have a := c.right.right.right.left
  have b := c.right.right.right.right
  exact andT (graphT n i.right.left c.left) (andT (ltT (numeral 0) n)
    (andT (ltT (numeral 0) k) (andT (leT d k) (andT (coversT n v)
      (andT (splitsT i.right.left v a b) (andT (validT n d v a) (validT n d v b)))))))

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨g, hg, eg⟩ := checkT
  let v := fun q : Bits × Bits => (bitDecode (α := GraphColoringInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have nat := polyDecodable_nat
    have es := polyDecodable_list (polyDecodable_prod nat nat)
    have t := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat))
    have hi := polyDecodable_prod nat (polyDecodable_prod es nat)
    have hc := polyDecodable_prod es (polyDecodable_prod (polyDecodable_list nat)
      (polyDecodable_prod nat (polyDecodable_prod t t)))
    have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hg)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [v, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := GraphColoringInstance) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, eg _ _ (pack_decode hx hw)]

/-! ### Soundness -/

private theorem mem_vertices {n : ℕ} {V : List ℕ} (h : covers n V) (x : Fin n) : x.val ∈ V := by
  obtain ⟨x, hx⟩ := x
  induction x with
  | zero => obtain ⟨v, hv, rfl⟩ := h.1; exact hv
  | succ x ih =>
    rcases (h.2 x (ih (by omega))).2 with e | ⟨w, hw, e⟩
    · omega
    · exact e.symm ▸ hw

private def factor (n : ℕ) (T : Table) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => unitEntry T x.val y.val

private theorem adj_factor {n : ℕ} {T : Table} {x y : Fin n} :
    (factor n T).Adj x y ↔ link T x.val y.val := by
  simp only [factor, SimpleGraph.fromRel_adj, link, Fin.val_inj, ne_eq]

private theorem adj_input {i : GraphColoringInstance} {x y : Fin i.1} :
    (Graph i).Adj x y ↔ inputEdge i.2.1 x.val y.val := by
  simp [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    inputEdge, Prod.exists, Fin.val_inj]

private theorem valid_diameter {n d : ℕ} {V : List ℕ} {T : Table} (hv : covers n V)
    (ht : valid n d V T) : (factor n T).ediam = d := by
  let G := factor n T
  obtain ⟨hc, hmax, h⟩ := ht
  have row (x y : Fin n) : ∃ k, (x.val, y.val, k) ∈ T := by
    obtain ⟨⟨a, b, k⟩, hr, ha, hb⟩ := hc _ (mem_vertices hv x) _ (mem_vertices hv y)
    change a = x.val at ha
    change b = y.val at hb
    exact ⟨k, ha ▸ hb ▸ hr⟩
  have upper (x y : Fin n) (k : ℕ) (hr : (x.val, y.val, k) ∈ T) : G.edist y x ≤ k := by
    induction k using Nat.strong_induction_on generalizing y with
    | ind k ih =>
      obtain ⟨-, -, -, -, hp, -⟩ := h _ hr
      rcases hp with he | ⟨⟨a, b, j⟩, hs, ha, he, hj⟩
      · rw [Fin.ext he, SimpleGraph.edist_self]; exact zero_le
      · change a = x.val at ha
        subst a
        let z : Fin n := ⟨b, (h _ hs).2.1⟩
        have hadj : G.Adj y z := adj_factor.mpr he
        have step := ih j hj z hs
        calc
          G.edist y x ≤ G.edist y z + G.edist z x := G.edist_triangle
          _ ≤ 1 + (j : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le step
          _ ≤ k := by exact_mod_cast (show 1 + j ≤ k from by change j < k at hj; omega)
  have lower (x y : Fin n) (w : G.Walk y x) (k : ℕ) (hr : (x.val, y.val, k) ∈ T) :
      k ≤ w.length := by
    induction w generalizing k with
    | nil => exact le_of_eq ((h _ hr).2.2.2.1 rfl)
    | @cons u v x huv w ih =>
      obtain ⟨j, hj⟩ := row x v
      have step := ih j hj
      have lips : j < k → j + 1 = k := (h _ hr).2.2.2.2.2 _ hj rfl (adj_factor.mp huv)
      rw [SimpleGraph.Walk.length_cons]
      omega
  apply le_antisymm
  · apply SimpleGraph.ediam_le_of_edist_le
    intro y x
    obtain ⟨k, hk⟩ := row x y
    exact (upper x y k hk).trans (Nat.cast_le.mpr (h _ hk).2.2.1)
  · obtain ⟨⟨a, b, k⟩, hr, e⟩ := hmax
    change k = d at e
    subst k
    let x : Fin n := ⟨a, (h _ hr).1⟩
    let y : Fin n := ⟨b, (h _ hr).2.1⟩
    exact le_trans (show (d : ℕ∞) ≤ G.edist y x from
      le_iInf fun w => Nat.cast_le.mpr (lower x y w d hr)) SimpleGraph.edist_le_ediam

private theorem sound {i : GraphColoringInstance} {c : Certificate} (hc : check i c) :
    WellFormed i ∧ DiametersDecompositionFeasible i := by
  obtain ⟨C, V, d, A, B⟩ := c
  obtain ⟨hg, hn, hk, hd, hv, hs, ha, hb⟩ := hc
  have h₁ := valid_diameter hv ha
  have h₂ := valid_diameter hv hb
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, hn, hk⟩, factor i.1 A, factor i.1 B,
    ?_, ?_, h₁.trans h₂.symm, h₁.le.trans (Nat.cast_le.mpr hd)⟩
  · ext x y
    rw [SimpleGraph.sup_adj, adj_factor, adj_factor, adj_input]
    exact (hs _ (mem_vertices hv x) _ (mem_vertices hv y)).1
  · exact SimpleGraph.disjoint_left.mpr fun x y hx hy =>
      (hs _ (mem_vertices hv x) _ (mem_vertices hv y)).2 ⟨adj_factor.mp hx, adj_factor.mp hy⟩

/-! ### Completeness and the size of the witness -/

private noncomputable def table {n : ℕ} (G : SimpleGraph (Fin n)) : Table :=
  (Finset.univ : Finset (Fin n × Fin n)).toList.map fun p => (p.1.val, p.2.val, G.dist p.1 p.2)

private theorem mem_table {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ × ℕ × ℕ} :
    r ∈ table G ↔ ∃ x y : Fin n, (x.val, y.val, G.dist x y) = r := by
  simp [table, Prod.exists]

private theorem row_mem {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (x.val, y.val, G.dist x y) ∈ table G := mem_table.mpr ⟨x, y, rfl⟩

private theorem link_table {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} :
    link (table G) x.val y.val ↔ G.Adj x y := by
  have unit (a b : Fin n) : unitEntry (table G) a.val b.val ↔ G.Adj a b := by
    constructor
    · rintro ⟨r, hr, ha, hb, hd⟩
      obtain ⟨u, v, rfl⟩ := mem_table.mp hr
      rw [← show u = a from Fin.ext ha, ← show v = b from Fin.ext hb]
      exact SimpleGraph.dist_eq_one_iff_adj.mp hd
    · exact fun h => ⟨_, row_mem G a b, rfl, rfl, SimpleGraph.dist_eq_one_iff_adj.mpr h⟩
  rw [link, unit, unit]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,
    fun h => ⟨fun e => h.ne (Fin.ext e), .inl h⟩⟩

private theorem table_valid {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (hf : G.ediam ≠ ⊤) : valid n G.diam (List.range n) (table G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    exact ⟨_, row_mem G ⟨x, List.mem_range.mp hx⟩ ⟨y, List.mem_range.mp hy⟩, rfl, rfl⟩
  · obtain ⟨x, y, he⟩ := G.exists_dist_eq_diam
    exact ⟨_, row_mem G x y, he⟩
  · intro r hr
    obtain ⟨x, y, rfl⟩ := mem_table.mp hr
    refine ⟨x.isLt, y.isLt, SimpleGraph.dist_le_diam hf, ?_, ?_, ?_⟩
    · intro he
      change G.dist x y = 0
      rw [show x = y from Fin.ext he, SimpleGraph.dist_self]
    · by_cases he : y = x
      · exact .inl (congrArg Fin.val he.symm)
      obtain ⟨z, hz, hs⟩ := SimpleGraph.exists_parent
        (SimpleGraph.connected_of_ediam_ne_top hf) he
      exact .inr ⟨_, row_mem G x z, rfl, link_table.mpr hz, Nat.lt_of_succ_le hs.le⟩
    · intro s hs
      obtain ⟨u, z, rfl⟩ := mem_table.mp hs
      intro he ha hl
      have e : u = x := Fin.ext he
      subst u
      have h : G.Adj y z := link_table.mp ha
      have := h.diff_dist_adj (u := x)
      change G.dist x z < G.dist x y at hl
      change G.dist x z + 1 = G.dist x y
      omega

private theorem vertices_bound {n : ℕ} {E : Edges} {G : SimpleGraph (Fin n)}
    (hn : 0 < n) (hg : G.Connected) (hsub : G ≤ Cslib.Complexity.Karp.edgeGraph n E) :
    n ≤ 2 * E.length + 1 := by
  let L := 0 :: (E.map Prod.fst ++ E.map Prod.snd)
  have h : Finset.range n ⊆ L.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_cons]
    by_cases he : v = 0
    · exact .inl he
    let x : Fin n := ⟨v, Finset.mem_range.mp hv⟩
    let y : Fin n := ⟨0, hn⟩
    obtain ⟨z, hz, -⟩ := SimpleGraph.exists_parent hg (show x ≠ y from
      fun e => he (congrArg Fin.val e))
    right
    rw [List.mem_append]
    rcases (hsub hz).2 with h | h
    · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  have hb := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  simp only [Finset.card_range, L, List.length_cons, List.length_append, List.length_map] at hb
  omega

private theorem table_length {n : ℕ} {G : SimpleGraph (Fin n)} (hf : G.ediam ≠ ⊤)
    (hd : G.diam < n) : (bitEncode (table G)).length ≤ n * n * (10 * n + 5) := by
  have hl : (table G).length = n * n := by simp [table]
  rw [← hl, show 10 * n + 5 = 2 * (5 * n + 2) + 1 by omega]
  apply MaximumLeafSpanningTree.length_encode_list_le
  · intro r hr
    obtain ⟨x, y, rfl⟩ := mem_table.mp hr
    have hs (a : ℕ) (ha : a < n) : a.size ≤ n := Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    have hx := hs x x.isLt
    have hy := hs y y.isLt
    have hz := hs (G.dist x y) ((SimpleGraph.dist_le_diam hf).trans_lt hd)
    change (delimit (bitEncode x.val) ++ (delimit (bitEncode y.val) ++
      bitEncode (G.dist x y))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

private theorem complete {x : Bits} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : DiametersDecompositionFeasible (n, E, K)) :
    ∃ c, check (n, E, K) c ∧ (bitEncode c).length ≤ 400 * (x.length + 1) ^ 3 := by
  obtain ⟨hwf, hn, hk⟩ := hw
  obtain ⟨G, H, he, hdis, heq, hle⟩ := hf
  dsimp only at hn hk G H he hdis heq hle
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hg : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle
  have hh : H.ediam ≠ ⊤ := heq ▸ hg
  have hc := SimpleGraph.connected_of_ediam_ne_top hg
  have hd : G.diam = H.diam := congrArg ENat.toNat heq
  have hdn : G.diam < n := by
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist u v
    simpa only [Fintype.card_fin, hlen, huv] using hp.length_lt
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hC, hl, hb⟩ := GraphColoring.Verification.complete (K := n) hwf hcol
  refine ⟨(C, List.range n, G.diam, table G, table H), ?_, ?_⟩
  · refine ⟨hC, hn, hk, ?_, ?_, ?_, table_valid hg, ?_⟩
    · apply (Nat.cast_le (α := ℕ∞)).mp
      exact (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hg).le.trans hle
    · refine ⟨⟨0, List.mem_range.mpr hn, rfl⟩, fun v hv => ?_⟩
      have hvn := List.mem_range.mp hv
      refine ⟨hvn, or_iff_not_imp_left.mpr fun h => ⟨v + 1, List.mem_range.mpr ?_, rfl⟩⟩
      omega
    · intro a ha b hb
      let u : Fin n := ⟨a, List.mem_range.mp ha⟩
      let v : Fin n := ⟨b, List.mem_range.mp hb⟩
      change ((link (table G) u.val v.val ∨ link (table H) u.val v.val) ↔
        inputEdge E u.val v.val) ∧ ¬ (link (table G) u.val v.val ∧ link (table H) u.val v.val)
      rw [link_table, link_table, ← adj_input (i := (n, E, K)) (x := u) (y := v)]
      exact ⟨by rw [← he, SimpleGraph.sup_adj],
        fun h => SimpleGraph.disjoint_left.mp hdis u v h.1 h.2⟩
    · exact hd.symm ▸ table_valid hh
  · have hE : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hv := vertices_bound (E := E) hn hc (le_sup_left.trans he.le)
    have hn' : n ≤ 2 * x.length + 1 := by omega
    have hC' := GraphColoring.Verification.witness_length_le C (2 * E.length) hb
    rw [hl] at hC'
    have hV := MaximumLeafSpanningTree.length_encode_list_le (List.range n) (B := n)
      fun v h => by
        rw [BinaryNatEncoding.length_bitEncode]
        exact Nat.size_le.mpr ((List.mem_range.mp h).trans Nat.lt_two_pow_self)
    rw [List.length_range] at hV
    have hD : G.diam.size ≤ n := Nat.size_le.mpr (hdn.trans Nat.lt_two_pow_self)
    have hG := table_length hg hdn
    have hH := table_length hh (hd ▸ hdn)
    change (delimit (bitEncode C) ++ (delimit (bitEncode (List.range n)) ++
      (delimit (bitEncode G.diam) ++ (delimit (bitEncode (table G)) ++
        bitEncode (table H))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    let cost (m v : ℕ) := 2 * (m * (6 * (2 * m) + 3)) + 1 +
      (2 * (v * (2 * v + 1)) + 1 + (2 * v + 1 +
        (2 * (v * v * (10 * v + 5)) + 1 + v * v * (10 * v + 5))))
    calc
      _ ≤ cost E.length n := by unfold cost; omega
      _ ≤ cost x.length (2 * x.length + 1) := by unfold cost; gcongr
      _ ≤ _ := by unfold cost; nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

/-- **DIAMETERS DECOMPOSITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem diametersDecomposition_mem_NP :
    diametersDecompositionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [diametersDecompositionDec, hx, spec]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [diametersDecompositionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen,
        (spec _ _).mpr ⟨_, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨i, c, hi, -, hc⟩ := (spec _ _).mp hw
      rw [hx, Option.some.injEq] at hi
      exact hi.symm ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
