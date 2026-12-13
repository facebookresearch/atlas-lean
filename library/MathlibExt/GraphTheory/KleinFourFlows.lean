/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.GroupFlowReorientation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Klein-four flows, even edge covers and Tait colourings

We retain the edge identities of a loopless multigraph, including parallel edges.
For a Klein-four flow, the supports of the three nonzero binary linear forms of the labels are
even edge sets. Each nonzero label belongs to two supports; conversely the first two incidence
bits of an ordered three-cover determine the flow. At a cubic vertex with three nonzero labels,
conservation is equivalent to the labels being pairwise distinct: these are Tait colours.

A circuit here has an actual closed indexed traversal with no repeated edge and no
repeated vertex except its ends. `circuit_double_cover` refines the three supports to
a circuit list. `buildCover` computes the layers by exhaustive search; it is verified
independently of the existential proof. Neither result assumes that every bridgeless
graph admits a Klein-four flow.
-/
namespace SimpleGraph.EdgeIndexedMultigraph.Klein
open Finset Function
variable {V E : Type*} (G : EdgeIndexedMultigraph V E)

/-- **Klein-four flow labels.** Two binary coordinates, with componentwise addition.
Each label equals its own negative, so conservation does not depend on edge directions.

Source: M. A. Fiol, G. Mazzuoccolo and E. Steffen, [*On measures of edge-uncolorability of cubic graphs*, §4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23). -/
public abbrev Label := ZMod 2 × ZMod 2
/-- **Three binary projections.** These are the first coordinate, the second, and
their sum, in that order. Every nonzero Klein-four label has exactly two nonzero projections.

Source: Hušek–Šámal, [§1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2); the choice of ordered projections is made here. -/
@[expose] public def bit (i : Fin 3) (a : Label) : ZMod 2 := ![a.1, a.2, a.1 + a.2] i
private def form (i : Fin 3) : Label →+ ZMod 2 where
  toFun := bit i
  map_zero' := by fin_cases i <;> rfl
  map_add' := by
    have h : ∀ i a b, bit i (a + b) = bit i a + bit i b := by decide +kernel
    exact h i
private lemma selfneg (a : Label) : -a = a := (by decide +kernel : ∀ x : Label, -x = x) a

/-- **Incident edges of a selected set.** The cardinality counts edge identities,
not distinct neighboring vertices. In particular two parallel edges count twice.

Source: R. Hušek and R. Šámal, [*Exponentially Many Circuit Double Covers*, §1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), even subgraphs. -/
@[expose] public def star [DecidableEq V] (s : Finset E) (v : V) :=
  s.filter fun e => decide (v ∈ G.ends e)
private lemma mem_star [DecidableEq V] {s : Finset E} {v : V} {e : E} :
    e ∈ star G s v ↔ e ∈ s ∧ G.Inc v e := by simp [star, Inc]

/-- **Even edge set.** Every vertex has even degree in the selected edges, including
zero for vertices off the support. Connectedness and degree two are not required.

Source: Hušek–Šámal, [§1, Definitions 1.2–1.3, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2). -/
@[expose] public def EvenSet [DecidableEq V] (s : Finset E) := ∀ v, Even (star G s v).card

/-- **Ordered three-cover by even edge sets.** Every labeled edge belongs to
exactly two of the three indexed even sets. Equal entries at different indices count
separately; the order is part of this correspondence.

Source: Hušek–Šámal, [§1, Definition 1.2, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), specialized to three entries. -/
@[expose] public def ThreeCover [DecidableEq V] [DecidableEq E] (C : Fin 3 → Finset E) :=
  (∀ i, EvenSet G (C i)) ∧ ∀ e, (univ.filter fun i => e ∈ C i).card = 2

/-- **Three supports of an edge labeling.** In the order `(first, second, sum)`, take
the edges on which the indicated binary coordinate has value one. Each nonzero label
appears in exactly two supports and the zero label in none.

Source: Hušek–Šámal, [§1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), binary cycle indicators; the three-coordinate construction is derived here. -/
@[expose] public def supports [Fintype E] (f : E → Label) (i : Fin 3) :=
  univ.filter fun e => bit i (f e) = 1

/-- **Reconstruct the labels from a triple.** Read the membership indicators of the
first two entries as the two coordinates. On a three-cover the remaining membership
indicator must equal their sum.

Source: Hušek–Šámal, [§1, Definition 1.2, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the inverse rule is derived here. -/
@[expose] public def labels [DecidableEq E] (C : Fin 3 → Finset E) (e : E) : Label :=
  (if e ∈ C 0 then 1 else 0, if e ∈ C 1 then 1 else 0)
private lemma in_support [Fintype E] (f : E → Label) (i) (e) :
    e ∈ supports f i ↔ bit i (f e) = 1 := by simp [supports]
private lemma forms_at (a : Label) : (univ.filter fun i => bit i a = 1).card = 2 ↔ a ≠ 0 :=
  (by decide +kernel : ∀ a : Label, (univ.filter fun i => bit i a = 1).card = 2 ↔ a ≠ 0) a
private lemma read_back [Fintype E] [DecidableEq E] (f : E → Label) : labels (supports f) = f := by
  funext e; simp only [labels, in_support]; exact (by decide +kernel : ∀ a : Label,
    (if bit 0 a = 1 then 1 else 0, if bit 1 a = 1 then 1 else 0) = a) (f e)
private lemma cover_back [Fintype E] [DecidableEq E] (C : Fin 3 → Finset E)
    (two : ∀ e, (univ.filter fun i => e ∈ C i).card = 2) : supports (labels C) = C := by
  have rule : ∀ b : Fin 3 → Bool, (univ.filter fun i => b i).card = 2 → ∀ i,
      (bit i ((if b 0 then 1 else 0), (if b 1 then 1 else 0)) = 1 ↔ b i) := by decide +kernel
  funext i; ext e; rw [in_support]; let b (j : Fin 3) := decide (e ∈ C j)
  have h : (univ.filter fun j => b j).card = 2 := by simpa [b] using two e
  simpa only [b, decide_eq_true_eq, labels] using rule b h i

variable [Fintype E] [DecidableEq V] {G} (o : EdgeOrientation G)
omit [Fintype E] [DecidableEq V] in
private lemma inc_ends (v : V) (e : E) : G.Inc v e ↔ o.tail e = v ∨ o.head e = v := by
  rw [Inc, o.ends_eq, Sym2.mem_iff]; simp only [eq_comm]
omit [Fintype E] [DecidableEq V] in
private lemma ends_ne (e : E) : o.tail e ≠ o.head e :=
  fun h => G.loopless e _ (by rw [o.ends_eq, h])
private lemma incident_sum (f : E → Label) (v : V) :
    ∑ e ∈ star G univ v, f e = (∑ e ∈ univ.filter (fun e => o.tail e = v), f e) +
      ∑ e ∈ univ.filter (fun e => o.head e = v), f e := by
  classical
  have eq : star G univ v = univ.filter (fun e => o.tail e = v) ∪
      univ.filter (fun e => o.head e = v) := by
    ext e; simp only [mem_star, mem_union, mem_filter, mem_univ, true_and, inc_ends o]
  rw [eq, sum_union]; apply Finset.disjoint_left.mpr; intro e m n
  exact ends_ne o e ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
private lemma balance (f : E → Label) : o.IsGroupFlow f ↔ ∀ v, ∑ e ∈ star G univ v, f e = 0 := by
  unfold EdgeOrientation.IsGroupFlow; simp_rw [incident_sum o, add_eq_zero_iff_eq_neg, selfneg]
private lemma parity_sum {I : Type*} (s : Finset I) (b : I → ZMod 2) :
    (∑ e ∈ s, b e) = ((s.filter fun e => b e = 1).card : ZMod 2) := by
  rw [← sum_boole]; apply sum_congr rfl; intro e _
  exact (by decide +kernel : ∀ x : ZMod 2, x = if x = 1 then 1 else 0) _
private lemma band_balance (f : E → Label) (i : Fin 3) (v : V) :
    bit i (∑ e ∈ star G univ v, f e) = (star G (supports f i) v).card := by
  change form i (∑ e ∈ star G univ v, f e) = _; rw [map_sum]
  change (∑ e ∈ star G univ v, bit i (f e)) = _
  rw [parity_sum]; congr 2; ext e
  simp only [mem_filter, mem_star, mem_univ, true_and, in_support]; exact and_comm

/-- **A flow is equivalent to the three parity conditions.** The first two
conditions recover coordinatewise conservation; the third follows by addition.
This holds in every orientation since each label is self-inverse.

Source: Fiol–Mazzuoccolo–Steffen, [§4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23); Hušek–Šámal, [§1, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2), the binary cycle space. -/
public theorem flow_iff (f : E → Label) : o.IsGroupFlow f ↔ ∀ i, EvenSet G (supports f i) := by
  rw [balance]; constructor
  · intro h i v; have eq := band_balance (G := G) f i v
    rw [h v, show bit i 0 = 0 from (form i).map_zero] at eq
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff ..).mp eq.symm)
  · intro h v; have zero (i : Fin 3) : bit i (∑ e ∈ star G univ v, f e) = 0 := by
      rw [band_balance, ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp (h i v)
    exact Prod.ext (zero 0) (zero 1)

/-- **Bijection between nowhere-zero Klein-four flows and ordered three-covers.**
Taking the three supports and reading back the first two are inverse on actual labeled
edge data. This is a bijection, not an equality of counts or a Tutte polynomial specialization.

Source: Hušek–Šámal, [§1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), definitions of flows and ordered even covers; the three-support bijection is derived here. -/
public def coverEquiv [DecidableEq E] : {f : E → Label // o.IsNowhereZeroFlow f} ≃
    {C : Fin 3 → Finset E // ThreeCover G C} where
  toFun f := ⟨supports f.val, (flow_iff o _).mp f.prop.1, fun e => by
    simp_rw [in_support]; exact (forms_at _).mpr (f.prop.2 e)⟩
  invFun C := ⟨labels C.val, (flow_iff o _).mpr (by rw [cover_back _ C.prop.2]; exact C.prop.1),
    fun e => by
    apply (forms_at _).mp; have h := C.prop.2 e; rw [← cover_back _ C.prop.2] at h
    simpa only [in_support] using h⟩
  left_inv f := Subtype.ext (read_back _)
  right_inv C := Subtype.ext (cover_back _ C.prop.2)

/-- **The three edge colours as nonzero Klein-four labels.** The colour order is
`(1,0), (0,1), (1,1)`; relabeling the colours does not affect properness.

Source: Fiol–Mazzuoccolo–Steffen, [§4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23), the three nonzero Klein labels as edge colours. -/
@[expose] public def paint : Fin 3 → Label := ![(1, 0), (0, 1), (1, 1)]
private def shade (a : Label) : Fin 3 := if a.1 = 0 then 1 else if a.2 = 0 then 0 else 2
private lemma paint_ne (i : Fin 3) : paint i ≠ 0 := (by decide +kernel : ∀ i, paint i ≠ 0) i
private lemma paint_shade (a : Label) (ne : a ≠ 0) : paint (shade a) = a :=
  (by decide +kernel : ∀ a : Label, a ≠ 0 → paint (shade a) = a) a ne
private lemma shade_paint (i : Fin 3) : shade (paint i) = i :=
  (by decide +kernel : ∀ i, shade (paint i) = i) i
private lemma three_sum (a b c : Fin 3) : paint a + paint b + paint c = 0 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  (by decide +kernel : ∀ a b c : Fin 3, paint a + paint b + paint c = 0
      ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c) a b c

/-- **Local cubic conservation is proper edge colouring.** On a cubic multigraph, a three-colour
assignment is proper on the actual line graph if and only if its nonzero Klein labels conserve
flow. At a cubic vertex three nonzero elements sum to zero exactly when all three are different.
This also tests parallel edges at both of their endpoints.

Source: Fiol–Mazzuoccolo–Steffen, [§1.4, p. 5 and §4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23); Hušek–Šámal, [§3.1, Theorem 3.1, p. 8](https://arxiv.org/pdf/2607.24724v1#page=8). -/
public theorem tait_iff (cub : ∀ v, G.degree v = 3) (c : E → Fin 3) :
    o.IsNowhereZeroFlow (paint ∘ c) ↔ ∀ e f, G.lineGraph.Adj e f → c e ≠ c f := by
  classical
  have tri (v : V) : ∃ e f g, e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ star G univ v = {e, f, g} := by
    apply card_eq_three.mp; rw [← cub v, ← G.filter_inc_card v]; congr 1; ext e; simp [mem_star]
  have iso (v : V) (e f g : E) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
      (s : star G univ v = {e, f, g}) :
      (∑ x ∈ star G univ v, (paint ∘ c) x) = paint (c e) + paint (c f) + paint (c g) := by
    rw [s]; simp [ef, eg, fg, add_assoc]
  rw [EdgeOrientation.IsNowhereZeroFlow, balance]; constructor
  · rintro ⟨fl, _⟩ x y ⟨ne, v, hx, hy⟩
    obtain ⟨e, f, g, ef, eg, fg, s⟩ := tri v; have val := fl v
    rw [iso v e f g ef eg fg s, three_sum] at val
    have mem (a) (ha : G.Inc v a) : a = e ∨ a = f ∨ a = g := by
      have m : a ∈ star G univ v := (mem_star G).mpr ⟨mem_univ _, ha⟩; simpa [s] using m
    rcases mem x hx with rfl | rfl | rfl <;> rcases mem y hy with rfl | rfl | rfl <;> grind only
  · intro proper; refine ⟨fun v => ?_, fun x => paint_ne _⟩
    obtain ⟨e, f, g, ef, eg, fg, s⟩ := tri v; rw [iso v e f g ef eg fg s, three_sum]
    have valid (x y : E) (xm : x ∈ ({e, f, g} : Finset E)) (ym : y ∈ ({e, f, g} : Finset E))
        (ne : x ≠ y) : c x ≠ c y :=
      proper x y ⟨ne, v, ((mem_star G).mp (s ▸ xm)).2, ((mem_star G).mp (s ▸ ym)).2⟩
    exact ⟨valid _ _ (by simp) (by simp) ef, valid _ _ (by simp) (by simp) eg,
      valid _ _ (by simp) (by simp) fg⟩

/-- **Tait colourings and nowhere-zero Klein flows on a cubic multigraph.** Suppose every
vertex is incident to exactly three edge identities. Proper colourings of the line graph
with three named colours then correspond bijectively to nowhere-zero Klein-four flows.
The maps preserve edge identities and do not identify permutations of the colours.

Source: Fiol–Mazzuoccolo–Steffen, [§4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23); Hušek–Šámal, [Theorem 3.1, p. 8](https://arxiv.org/pdf/2607.24724v1#page=8). -/
public def taitEquiv (cub : ∀ v, G.degree v = 3) :
    G.lineGraph.Coloring (Fin 3) ≃ {f : E → Label // o.IsNowhereZeroFlow f} where
  toFun c := ⟨paint ∘ c, (tait_iff o cub _).mpr (fun _ _ h => c.valid h)⟩
  invFun f := ⟨shade ∘ f.val, by
    have eq : paint ∘ (shade ∘ f.val) = f.val := funext fun e => paint_shade _ (f.prop.2 e)
    intro x y h; exact (tait_iff o cub _).mp (by rw [eq]; exact f.prop) x y h⟩
  left_inv c := by apply DFunLike.ext; intro e; exact shade_paint _
  right_inv f := Subtype.ext (funext fun e => paint_shade _ (f.prop.2 e))

/-- **Reorientation preserves flow validity for the same labels.** A given edge vector
is a nowhere-zero Klein-four flow in one orientation if and only if it is one in any
other orientation. Its coordinates need not change because each is its own negative.

Source: Fiol–Mazzuoccolo–Steffen, [§4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23). -/
public theorem orientation_iff (p : EdgeOrientation G) (f : E → Label) :
    o.IsNowhereZeroFlow f ↔ p.IsNowhereZeroFlow f := by
  rw [EdgeOrientation.IsNowhereZeroFlow, EdgeOrientation.IsNowhereZeroFlow, balance, balance]

/-- **Crossing edges of a selected cut.** Only selected labeled edges with exactly
one endpoint in `A` are counted. The definition is unchanged by reversing an edge.

Source: Fiol–Mazzuoccolo–Steffen, [§2.1, Lemma 2.1, p. 9](https://arxiv.org/pdf/1702.07156v1#page=9), boundary colour parity. -/
@[expose] public def crossing (s : Finset E) (A : Finset V) :=
  s.filter fun e => decide (o.tail e ∈ A) != decide (o.head e ∈ A)

omit [Fintype E] in
private lemma flag_sum (A : Finset V) (e : E) :
    (∑ v ∈ A, if v ∈ G.ends e then (1 : ZMod 2) else 0) =
      (if decide (o.tail e ∈ A) != decide (o.head e ∈ A) then 1 else 0) := by
  have each (v : V) : (if v ∈ G.ends e then (1 : ZMod 2) else 0) =
      (if o.tail e = v then 1 else 0) + (if o.head e = v then 1 else 0) := by
    simp only [show (v ∈ G.ends e) ↔ _ from inc_ends o v e]
    by_cases a : o.tail e = v
    · have b : o.head e ≠ v := fun h => ends_ne o e (a.trans h.symm); simp [a, b]
    · by_cases b : o.head e = v <;> simp [a, b]
  simp_rw [each]; rw [sum_add_distrib]
  by_cases a : o.tail e ∈ A <;> by_cases b : o.head e ∈ A <;>
    simp [a, b, show (1 : ZMod 2) + 1 = 0 by decide]

omit [Fintype E] in
/-- **An even edge set meets every cut evenly.** Summing its binary vertex degrees
over the cut side counts an internal edge twice and a crossing edge once. No edge of
an even set can therefore be alone in one of its cuts.

Source: Hušek–Šámal, [§1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), binary cycle indicators and conservation. -/
public theorem even_crossing (s : Finset E) (even :
    EvenSet G s) (A : Finset V) : Even (crossing o s A).card := by
  apply even_iff_two_dvd.mpr; apply (ZMod.natCast_eq_zero_iff ..).mp
  change ((s.filter _).card : ZMod 2) = 0; rw [← sum_boole]; simp_rw [← flag_sum o]; rw [sum_comm]
  apply sum_eq_zero; intro v _; rw [sum_boole]
  exact (ZMod.natCast_eq_zero_iff ..).mpr (even_iff_two_dvd.mp (even v))

/-- **Circuit carried by labeled edges.** A circuit is witnessed by a nonempty
closed indexed walk with no repeated edge and no repeated vertex except its two
ends. Two distinct parallel edges form a valid length-two circuit; going out and back
on the same edge does not.

Source: Hušek–Šámal, [§1, Definition 1.3, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2), a connected 2-regular subgraph; here a cyclic traversal explicitly retains the edge labels. -/
@[expose] public def Circuit (G : EdgeIndexedMultigraph V E) [DecidableEq E] (C : Finset E) :=
  ∃ (v : V) (p : G.IndexedWalk v v), p.edges ≠ [] ∧ p.edges.Nodup ∧ p.support.tail.Nodup ∧
    p.edges.toFinset = C

private def links (G : EdgeIndexedMultigraph V E) (s : Finset E) : SimpleGraph V :=
  .fromEdgeSet {a | ∃ e ∈ s, G.ends e = a}
omit [Fintype E] [DecidableEq V] in
private lemma links_adj {s : Finset E} {x y : V} :
    (links G s).Adj x y ↔ ∃ e ∈ s, G.ends e = s(x, y) := by
  rw [links, fromEdgeSet_adj]; refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro eq; obtain ⟨e, _, t⟩ := h; exact G.loopless e y (eq ▸ t)
omit [Fintype E] [DecidableEq V] in
private lemma lift_walk {s : Finset E} {u v : V} (p : (links G s).Walk u v) :
    ∃ q : G.IndexedWalk u v, q.support = p.support ∧ q.edges.map G.ends = p.edges ∧
      ∀ e ∈ q.edges, e ∈ s := by
  induction p with
  | nil => exact ⟨.nil _, rfl, rfl, by simp⟩
  | cons adj p ih =>
    obtain ⟨e, m, ed⟩ := links_adj.mp adj; obtain ⟨q, sup, es, sub⟩ := ih
    refine ⟨.cons e ed q, by simp [sup], by simp [ed, es], ?_⟩
    intro a h; rcases List.mem_cons.mp h with rfl | h; · exact m
    exact sub a h

omit [Fintype E] in
private lemma edge_return [Finite V] [DecidableEq E] {s : Finset E} (even : EvenSet G s)
    {k : E} (km : k ∈ s) :
    (links G (s.erase k)).Reachable (o.head k) (o.tail k) := by
  classical
  let _ := Fintype.ofFinite V
  let H := links G (s.erase k); let A := univ.filter (H.Reachable (o.head k))
  have mem (v : V) : v ∈ A ↔ H.Reachable (o.head k) v := by simp [A]
  by_contra no
  have hm : o.head k ∈ A := (mem _).mpr (.refl _)
  have tm : o.tail k ∉ A := fun m => no ((mem _).mp m)
  have cut : crossing o s A = {k} := by
    ext e; simp only [crossing, mem_filter, mem_singleton]; constructor
    · rintro ⟨m, h⟩; by_contra ne
      have adj : H.Adj (o.tail e) (o.head e) :=
        links_adj.mpr ⟨e, mem_erase.mpr ⟨ne, m⟩, o.ends_eq _⟩
      have iff : o.tail e ∈ A ↔ o.head e ∈ A := by
        rw [mem, mem]; exact ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.symm.reachable⟩
      simp [iff] at h
    · rintro rfl; simp [km, hm, tm]
  have parity := even_crossing o s even A; rw [cut, card_singleton] at parity
  exact (by decide : ¬Even 1) parity

private noncomputable def orient (M : EdgeIndexedMultigraph V E) : EdgeOrientation M := by
  have rep (e : E) : ∃ u v, M.ends e = s(u, v) := by
    generalize M.ends e = a; induction a using Sym2.inductionOn with | _ u v => exact ⟨u, v, rfl⟩
  choose u v eq using rep; exact ⟨u, v, eq⟩

omit [Fintype E] in
/-- **Every selected edge of an even set is on a circuit within the set.** Delete
that edge identity. Its endpoints remain joined, since otherwise the reachable side
would have precisely one crossing edge. Lifting a simple return path and adjoining
the deleted edge gives the required indexed circuit.

Source: Hušek–Šámal, [§1, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2), decomposition of even subgraphs into circuits; the edgewise witness is derived here. -/
public theorem circuit_through [Finite V] [DecidableEq E] {s : Finset E}
    (even : EvenSet G s) {e : E} (em : e ∈ s) :
    ∃ C ⊆ s, Circuit G C ∧ e ∈ C := by
  let o := orient G
  obtain ⟨p, hp⟩ := (edge_return o even em).exists_isPath
  obtain ⟨q, sup, es, sub⟩ := lift_walk p
  let c := IndexedWalk.cons e (o.ends_eq e) q
  have nd : q.edges.Nodup := List.Nodup.of_map G.ends (es ▸ hp.isTrail.edges_nodup)
  have without : e ∉ q.edges := fun m => (mem_erase.mp (sub e m)).1 rfl
  have simple : q.support.Nodup := sup.symm ▸ hp.support_nodup
  refine ⟨c.edges.toFinset, ?_, ⟨o.tail e, c, List.cons_ne_nil e q.edges,
    List.nodup_cons.mpr ⟨without, nd⟩, simple, rfl⟩, by simp [c]⟩
  intro a am; rcases List.mem_cons.mp (List.mem_toFinset.mp am) with rfl | m; · exact em
  exact mem_of_mem_erase (sub a m)

omit [Fintype E] in
private lemma walk_parity {u v : V} (p : G.IndexedWalk u v) (z : V) :
    (p.edges.map (fun e => if z ∈ G.ends e then (1 : ZMod 2) else 0)).sum =
      (if z = u then 1 else 0) + (if z = v then 1 else 0) := by
  induction p with
  | nil u => by_cases h : z = u <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
  | @cons u w v e ew p ih =>
    simp only [IndexedWalk.edges_cons, List.map_cons, List.sum_cons, ih, ew, Sym2.mem_iff]
    have ne : u ≠ w := fun eq => G.loopless e w (eq ▸ ew)
    by_cases h : z = u <;> by_cases k : z = w <;> by_cases j : z = v <;>
      simp_all [show (1 : ZMod 2) + 1 = 0 by decide]

omit [Fintype E] in
/-- **An indexed circuit is even.** Summing edge incidences of a walk modulo two
leaves only its ends. For a closed trail they cancel and no edge is counted twice.

Source: Hušek–Šámal, [§1, Definition 1.3, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2). -/
public theorem circuit_even [DecidableEq E] {s : Finset E} (h : Circuit G s) : EvenSet G s := by
  obtain ⟨u, p, _, nd, _, rfl⟩ := h; intro z
  apply even_iff_two_dvd.mpr; apply (ZMod.natCast_eq_zero_iff ..).mp
  simp only [star, decide_eq_true_eq]; rw [← sum_boole, List.sum_toFinset _ nd, walk_parity]
  by_cases eq : z = u <;> simp [eq, show (1 : ZMod 2) + 1 = 0 by decide]
omit [Fintype E] in
private lemma even_remove [DecidableEq E] {s t : Finset E} (sub : t ⊆ s)
    (a : EvenSet G s) (b : EvenSet G t) :
    EvenSet G (s \ t) := by
  intro v; have eq : star G (s \ t) v = star G s v \ star G t v := by
    ext; simp only [mem_star, mem_sdiff]; tauto
  rw [eq]; have incl : star G t v ⊆ star G s v := filter_subset_filter _ sub
  have count := card_sdiff_add_card_eq_card incl; obtain ⟨k, hk⟩ := a v; obtain ⟨j, hj⟩ := b v
  exact ⟨k - j, by omega⟩

omit [Fintype E] in
/-- **Circuit partition of an even edge set.** The circuit list covers each selected
edge exactly once and every other edge zero times. It may be empty when the original
set is empty. Connectivity is not assumed.

Source: Hušek–Šámal, [§1, p. 2, following Definition 1.3](https://arxiv.org/pdf/2607.24724v1#page=2), decomposition into circuits. -/
public theorem partition [Finite V] [DecidableEq E] (s : Finset E) (even : EvenSet G s) :
    ∃ L : List (Finset E), (∀ C ∈ L, Circuit G C) ∧
      ∀ e, L.countP (fun C => decide (e ∈ C)) = if e ∈ s then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨e, em⟩; · exact ⟨[], by simp, by simp⟩
    obtain ⟨C, sub, cyc, m⟩ := circuit_through even em
    have lt : s \ C ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset, fun eq => (mem_sdiff.mp (show e ∈ s \ C from eq.symm ▸ em)).2 m⟩
    obtain ⟨L, all, count⟩ := ih _ lt (even_remove sub even (circuit_even cyc))
    refine ⟨C :: L, ?_, ?_⟩
    · intro B bm; rcases List.mem_cons.mp bm with rfl | bm; · exact cyc
      exact all B bm
    · intro x; rw [List.countP_cons, count]; by_cases j : x ∈ C
      · simp [j, sub j]
      · simp [j]

/-- **Circuit double cover from a nowhere-zero Klein-four flow.** The three even
supports may have high degree or several components. Partition each separately and
concatenate the circuit lists. Every labeled edge occurs in exactly two list positions;
repeated circuit sets in different layers retain their multiplicity. This implication
assumes the specified flow and is not the general cycle-double-cover conjecture.

Source: Hušek–Šámal, [§1, Definitions 1.2–1.3, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2), even covers versus circuit covers. -/
public theorem circuit_double_cover [Finite V] [DecidableEq E] {f : E → Label}
    (flow : o.IsNowhereZeroFlow f) :
    ∃ L : List (Finset E), (∀ C ∈ L, Circuit G C) ∧
      ∀ e, L.countP (fun C => decide (e ∈ C)) = 2 := by
  let C := supports f; have cover := ((coverEquiv o) ⟨f, flow⟩).prop
  change ThreeCover G C at cover
  choose B cs counts using fun i => partition (C i) (cover.1 i)
  refine ⟨B 0 ++ B 1 ++ B 2, ?_, ?_⟩
  · intro D m; simp only [List.mem_append] at m; rcases m with (m | m) | m
    · exact cs 0 _ m
    · exact cs 1 _ m
    · exact cs 2 _ m
  · intro e; simp only [List.countP_append, counts]; have h := cover.2 e
    have rule : ∀ b : Fin 3 → Bool, (univ.filter fun i => b i).card = 2 →
        (if b 0 then 1 else 0) + (if b 1 then 1 else 0) + (if b 2 then 1 else 0) = 2 := by
      decide +kernel
    simpa only [decide_eq_true_eq] using rule (fun i => decide (e ∈ C i)) (by simpa using h)

/-- **Forward map on a flow.** The three entries of the corresponding even cover
are exactly the three binary supports of the original labeling.

Source: Hušek–Šámal, [§1, Definition 1.2, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2); the ordered specialization is derived here. -/
public theorem coverEquiv_apply [DecidableEq E] (f : {f : E → Label // o.IsNowhereZeroFlow f}) :
    (coverEquiv o f).val = supports f.val := by rw [coverEquiv]; rfl

/-- **Forward map on a Tait colouring.** The label on each edge is the specified
nonzero Klein value of its line-graph colour. No reordering of edges is involved.

Source: Hušek–Šámal, [§3.1, Theorem 3.1, p. 8](https://arxiv.org/pdf/2607.24724v1#page=8). -/
public theorem taitEquiv_apply (cub : ∀ v, G.degree v = 3) (c : G.lineGraph.Coloring (Fin 3)) :
    (taitEquiv o cub c).val = paint ∘ c := by rw [taitEquiv]; rfl

/-- **Parity lemma for the colours on a cut.** In a Tait-coloured cubic graph
the number of crossing edges of *each* colour has the same parity as the total cut
size. In particular a two-edge cut has equal colours and a three-edge cut has one of
each. The proof counts binary supports, not just edges incident to single vertices.

Source: Fiol–Mazzuoccolo–Steffen, [§2.1, Lemma 2.1, p. 9](https://arxiv.org/pdf/1702.07156v1#page=9), the parity lemma on the exposed ends of a multipole. -/
public theorem cut_colour_parity (cub : ∀ v, G.degree v = 3) (c : G.lineGraph.Coloring (Fin 3))
    (A : Finset V) (j : Fin 3) :
    ((crossing o univ A).filter (fun e => c e = j)).card % 2 = (crossing o univ A).card % 2 := by
  classical
  let d := crossing o univ A; let i : Fin 3 := ![1, 0, 2] j
  have detect (k : Fin 3) : bit i (paint k) = 1 ↔ k ≠ j :=
    (by decide +kernel : ∀ j k : Fin 3, bit (![1, 0, 2] j) (paint k) = 1 ↔ k ≠ j) j k
  have h := (tait_iff o cub c).mpr (fun _ _ e => c.valid e)
  have even := even_crossing o _ (((flow_iff o _).mp h.1) i) A
  have eq : crossing o (supports (paint ∘ c) i) A = d.filter fun e => c e ≠ j := by
    ext e; simp [crossing, d, mem_filter, in_support, detect, and_comm]
  rw [eq] at even; have tot := card_filter_add_card_filter_not (s := d) (fun e => c e = j)
  have wrap : (d.filter (fun e => ¬ c e = j)).card % 2 = 0 := Nat.even_iff.mp even
  change (d.filter (fun e => c e = j)).card % 2 = d.card % 2
  rw [← tot, Nat.add_mod, wrap, Nat.add_zero, Nat.mod_mod]

/-- **No cut of size one supports a nowhere-zero Klein flow.** Pick either support
containing the unique crossing edge. That even set would have a cut with just one
edge, which is impossible. Cubicity is not needed for the obstruction.

Source: Hušek–Šámal, [§1, p. 1, Definition 1.1](https://arxiv.org/pdf/2607.24724v1#page=1); the cut obstruction follows by conservation. -/
public theorem cut_ne_one {f : E → Label} (flow : o.IsNowhereZeroFlow f) (A : Finset V) :
    (crossing o univ A).card ≠ 1 := by
  classical
  intro one; obtain ⟨e, eq⟩ := card_eq_one.mp one
  have two : (univ.filter fun i => e ∈ supports f i).card = 2 := by
    simp_rw [in_support]; exact (forms_at _).mpr (flow.2 e)
  obtain ⟨i, m⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => e ∈ supports f i).card)
  have selected := (mem_filter.mp m).2; have sub : crossing o (supports f i) A = {e} := by
    ext a; have cr (x : E) : x ∈ crossing o univ A ↔ x = e := by rw [eq, mem_singleton]
    have h : a ∈ crossing o (supports f i) A ↔ a ∈ supports f i ∧ a ∈ crossing o univ A := by
      simp [crossing]
    rw [h, cr, mem_singleton]; exact ⟨And.right, fun k => ⟨k ▸ selected, k⟩⟩
  have ev := even_crossing o _ ((flow_iff o _).mp flow.1 i) A; rw [sub, card_singleton] at ev
  exact (by decide : ¬Even 1) ev

/-- **Finite test on the original labels.** Check unsigned conservation at every
vertex and nonzero values at every edge. The criterion below identifies the result
with the library's oriented flow predicate.

Source: Hušek–Šámal, [§1, Definition 1.1, p. 1](https://arxiv.org/pdf/2607.24724v1#page=1). -/
@[expose] public def checkFlow (G : EdgeIndexedMultigraph V E) [Fintype V] (f : E → Label) :=
  decide ((∀ v, ∑ e ∈ star G univ v, f e = 0) ∧ ∀ e, f e ≠ 0)

/-- **Exactness of the finite flow test.** Either orientation of every edge gives
the same answer, including when several edges have identical endpoints.

Source: Fiol–Mazzuoccolo–Steffen, [§4, p. 23](https://arxiv.org/pdf/1702.07156v1#page=23). -/
public theorem checkFlow_iff [Fintype V] (f : E → Label) :
    checkFlow G f = true ↔ o.IsNowhereZeroFlow f := by
  rw [checkFlow, decide_eq_true_eq, EdgeOrientation.IsNowhereZeroFlow, balance]

/-- **Recognize a nonempty minimal even set.** This exhaustive test inspects proper
subsets. Its soundness below produces an actual closed indexed trail with distinct
internal vertices, rather than taking minimality as the definition of a circuit.

Source: Hušek–Šámal, [§1, Definition 1.3 and the decomposition paragraph, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the minimal-subset verifier is derived here. -/
@[expose] public def atom (G : EdgeIndexedMultigraph V E) [Fintype V] [DecidableEq E]
    (C : Finset E) :=
  @decide (C.Nonempty ∧ EvenSet G C ∧ ∀ s ∈ C.powerset, s.Nonempty → EvenSet G s → C ⊆ s)
    (by unfold EvenSet; infer_instance)
private lemma atom_spec [Fintype V] [DecidableEq E] {C : Finset E} : atom G C = true ↔
    C.Nonempty ∧ EvenSet G C ∧ ∀ s ∈ C.powerset, s.Nonempty → EvenSet G s → C ⊆ s := by simp [atom]
private lemma atom_circuit [Fintype V] [DecidableEq E] {C : Finset E}
    (ok : atom G C = true) : Circuit G C := by
  obtain ⟨⟨a, am⟩, ev, minimal⟩ := atom_spec.mp ok
  obtain ⟨D, sub, cyc, m⟩ := circuit_through ev am
  have eq := Subset.antisymm sub (minimal D (mem_powerset.mpr sub) ⟨a, m⟩ (circuit_even cyc))
  exact eq ▸ cyc
private lemma has_atom [Fintype V] [DecidableEq E] {s : Finset E}
    (ev : EvenSet G s) (non : s.Nonempty) :
    ∃ C ⊆ s, atom G C = true := by
  classical
  let P := s.powerset.filter fun C => C.Nonempty ∧ EvenSet G C
  have start : s ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, non, ev⟩
  obtain ⟨C, m, minimal⟩ := P.exists_min_image Finset.card ⟨_, start⟩
  obtain ⟨sub, pop, even⟩ := mem_filter.mp m; have small := mem_powerset.mp sub
  refine ⟨C, small, atom_spec.mpr ⟨pop, even, ?_⟩⟩; intro t tm tn te
  have sub' := mem_powerset.mp tm
  have pm : t ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (sub'.trans small), tn, te⟩
  exact (eq_of_subset_of_card_le sub' (minimal _ pm)).ge

/-- **Greedy circuit splitting with supplied candidates.** Take the first nonempty
minimal even subset of the remaining edges and delete it. Return the selected circuit
sets in order, or `none` if the pool or depth is insufficient. No edge ordering is
used by the mathematical partition theorem.

Source: Hušek–Šámal, [§1, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the finite witness algorithm is derived here. -/
@[expose] public def splitEven (G : EdgeIndexedMultigraph V E) [Fintype V] [DecidableEq E]
    (pool : List (Finset E)) :
    ℕ → Finset E → Option (List (Finset E))
  | 0, s => if s = ∅ then some [] else none
  | n + 1, s => if s = ∅ then some [] else do
      let C ← pool.find? (fun C => decide (C ⊆ s) && atom G C)
      let L ← splitEven G pool n (s \ C)
      return C :: L
private lemma split_sound [Fintype V] [DecidableEq E] (pool) (n : ℕ) (s : Finset E) {L}
    (ok : splitEven G pool n s = some L) : (∀ C ∈ L, Circuit G C) ∧
      ∀ e, L.countP (fun C => decide (e ∈ C)) = if e ∈ s then 1 else 0 := by
  induction n generalizing s L with
  | zero => simp only [splitEven] at ok; split at ok <;> simp_all
  | succ n ih =>
    rw [splitEven] at ok; split at ok
    · simp_all
    · cases found : pool.find? (fun C => decide (C ⊆ s) && atom G C) with
      | none => simp [found] at ok
      | some C =>
        have pass := List.find?_some found
        simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
        cases tail : splitEven G pool n (s \ C) with
        | none => simp [found, tail] at ok
        | some ds =>
          have eq : C :: ds = L := by simpa [found, tail] using ok
          subst L; obtain ⟨cyc, cnt⟩ := ih _ tail
          refine ⟨?_, ?_⟩
          · intro D dm; rcases List.mem_cons.mp dm with rfl | dm
            · exact atom_circuit pass.2
            · exact cyc D dm
          · intro x; rw [List.countP_cons, cnt]; by_cases m : x ∈ C
            · simp [m, pass.1 m]
            · simp [m]
private lemma split_complete [Fintype V] [DecidableEq E] (pool)
    (complete : ∀ C : Finset E, C ∈ pool)
    (n : ℕ) (s : Finset E) (ev : EvenSet G s) (le : s.card ≤ n) :
    ∃ L, splitEven G pool n s = some L := by
  induction n generalizing s with
  | zero => have eq := card_eq_zero.mp (by omega : s.card = 0); simp [splitEven, eq]
  | succ n ih =>
    rw [splitEven]; split_ifs with empty; · exact ⟨[], rfl⟩
    obtain ⟨D, sub, ok⟩ := has_atom ev (nonempty_iff_ne_empty.mpr empty)
    cases found : pool.find? (fun C => decide (C ⊆ s) && atom G C) with
    | none => exact ((List.find?_eq_none.mp found) D (complete D) (by simp [sub, ok])).elim
    | some C =>
      have pass := List.find?_some found; simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨pop, even, _⟩ := atom_spec.mp pass.2; have eq := card_sdiff_add_card_eq_card pass.1
      have pos := card_pos.mpr pop
      obtain ⟨ds, h⟩ := ih _ (even_remove pass.1 ev even) (by omega)
      exact ⟨C :: ds, by simp [h]⟩

/-- **Search for an edge-disjoint circuit partition.** Enumerate sublists of the
supplied edge order. If the input set is even and the order contains every edge, the
search returns a partition into circuits. An odd input cannot have such a partition;
an incomplete order can miss one. Repeated edges in the order are allowed.

Source: Hušek–Šámal, [§1, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the executable decomposition is derived here. -/
@[expose] public def decompose (G : EdgeIndexedMultigraph V E) [Fintype V] [DecidableEq E]
    (order : List E) (s : Finset E) :=
  splitEven G (order.sublists.map List.toFinset) s.card s

/-- **Every computed piece is a genuine indexed circuit.** The list has exactly one
occurrence of each input edge and no occurrences of edges outside the input set. This
soundness assertion does not require a complete search order or promised evenness.

Source: Hušek–Šámal, [§1, Definition 1.3, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); correctness of the finite decomposition is derived here. -/
public theorem decompose_sound [Fintype V] [DecidableEq E] (order : List E) (s : Finset E) {L}
    (ok : decompose G order s = some L) : (∀ C ∈ L, Circuit G C) ∧
      ∀ e, L.countP (fun C => decide (e ∈ C)) = if e ∈ s then 1 else 0 := split_sound _ _ _ ok

/-- **Even input always decomposes with a complete order.** Choosing any first
minimal even subset is safe. Deleting it preserves evenness and decreases the edge
count, so the bounded algorithm cannot run out of depth.

Source: Hušek–Šámal, [§1, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); algorithmic completeness is derived here. -/
public theorem decompose_complete [Fintype V] [DecidableEq E] (order : List E)
    (all : ∀ e, e ∈ order)
    (s : Finset E) (ev : EvenSet G s) : ∃ L, decompose G order s = some L := by
  apply split_complete _ _ _ _ ev (le_refl _); intro C
  let l := order.filter fun e => decide (e ∈ C)
  exact List.mem_map.mpr ⟨l, List.mem_sublists.mpr (List.filter_sublist ..), by ext; simp [l, all]⟩

/-- **Construct three circuit layers from supplied labels and an edge order.** Reject
invalid labels. For a nowhere-zero Klein flow and an order containing every edge, return
a circuit partition of each of its three even supports. With an incomplete order even
a valid flow may return `none`. The same circuit in two layers counts twice.

Source: Hušek–Šámal, [§1, Definitions 1.2–1.3, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2); the checked finite implementation is derived here. -/
@[expose] public def buildCover (G : EdgeIndexedMultigraph V E) [Fintype V] [DecidableEq E]
    (order : List E) (f : E → Label) :
    Option (Fin 3 → List (Finset E)) := do
  if !(checkFlow G f) then none else
    let A ← decompose G order (supports f 0)
    let B ← decompose G order (supports f 1)
    let C ← decompose G order (supports f 2)
    return ![A, B, C]

/-- **Meaning of every successful construction.** Each layer is a circuit partition
of its prescribed support, and the concatenated list covers each edge exactly twice.
The underlying labeling is certified as a flow on the actual oriented multigraph.

Source: Hušek–Šámal, [§1, pp. 1–2](https://arxiv.org/pdf/2607.24724v1#page=2); correctness of the circuit-layer computation is derived here. -/
public theorem buildCover_sound [Fintype V] [DecidableEq E] (order : List E) (f : E → Label) {B}
    (ok : buildCover G order f = some B) : o.IsNowhereZeroFlow f ∧
    (∀ i, (∀ C ∈ B i, Circuit G C) ∧
      ∀ e, (B i).countP (fun C => decide (e ∈ C)) = if e ∈ supports f i then 1 else 0) ∧
    ∀ e, (B 0 ++ B 1 ++ B 2).countP (fun C => decide (e ∈ C)) = 2 := by
  rw [buildCover] at ok; split at ok; · contradiction
  rename_i valid
  have flow := (checkFlow_iff o f).mp (by simpa using valid)
  have layers (i : Fin 3) : decompose G order (supports f i) = some (B i) := by
    cases a : decompose G order (supports f 0) with
    | none => simp [a] at ok
    | some A =>
      cases b : decompose G order (supports f 1) with
      | none => simp [a, b] at ok
      | some T =>
        cases c : decompose G order (supports f 2) with
        | none => simp [a, b, c] at ok
        | some C =>
          have eq : ![A, T, C] = B := by simpa [a, b, c] using ok
          subst B; fin_cases i <;> assumption
  have proof := fun i => decompose_sound order _ (layers i)
  refine ⟨flow, proof, fun e => ?_⟩
  simp only [List.countP_append, (proof _).2, in_support]
  exact (by decide +kernel : ∀ a : Label, a ≠ 0 → (if bit 0 a = 1 then 1 else 0) +
    (if bit 1 a = 1 then 1 else 0) + (if bit 2 a = 1 then 1 else 0) = 2) (f e) (flow.2 e)

/-- **Complete construction on a nowhere-zero flow.** With an edge order containing
every identity the algorithm always returns three circuit layers. Together with soundness
this also distinguishes a missing search candidate from a false positive.

Source: Hušek–Šámal, [§1, p. 2 and §3.1, p. 8](https://arxiv.org/pdf/2607.24724v1#page=8); the algorithmic guarantee is derived here. -/
public theorem buildCover_complete [Fintype V] [DecidableEq E] (order : List E)
    (all : ∀ e, e ∈ order)
    (f : E → Label) (flow : o.IsNowhereZeroFlow f) : ∃ B, buildCover G order f = some B := by
  have layer (i : Fin 3) := decompose_complete order all _ ((flow_iff o f).mp flow.1 i)
  obtain ⟨A, a⟩ := layer 0; obtain ⟨B, b⟩ := layer 1; obtain ⟨C, c⟩ := layer 2
  exact ⟨![A, B, C], by simp [buildCover, (checkFlow_iff o f).mpr flow, a, b, c]⟩

omit [Fintype E] [DecidableEq V] in
/-- **Forgetting edge identities on a simple circuit.** If distinct edges have
distinct endpoint pairs, an indexed circuit gives a Mathlib cycle on the underlying
graph and its edge membership is preserved in both directions. The injectivity
assumption is essential: a parallel digon would project to the same simple edge twice.

Source: Hušek–Šámal, [§1, Definition 1.3, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the bridge to simple-graph walks is derived here. -/
public theorem Circuit.simple [DecidableEq E] {C : Finset E} (cyc : Circuit G C)
    (inj : Injective G.ends) :
    ∃ (v : V) (w : G.underlying.Walk v v), w.IsCycle ∧ ∀ e, G.ends e ∈ w.edges ↔ e ∈ C := by
  obtain ⟨v, p, non, edges, verts, rfl⟩ := cyc
  have tr : p.toWalk.IsTrail := ⟨by rw [IndexedWalk.edges_toWalk]; exact edges.map inj⟩
  refine ⟨v, p.toWalk, ⟨⟨tr, ?_⟩, by simpa using verts⟩, ?_⟩
  · intro eq; have h := congrArg Walk.edges eq; rw [IndexedWalk.edges_toWalk] at h
    exact non (List.map_eq_nil_iff.mp h)
  · intro e; rw [IndexedWalk.edges_toWalk, List.mem_toFinset, List.mem_map]; exact
      ⟨fun ⟨a, m, h⟩ => inj h ▸ m, fun m => ⟨e, m, rfl⟩⟩

/-- **Conditional double cover by ordinary simple-graph cycles.** In the absence
of parallel edges, forget each indexed circuit's edge labels to obtain a list of actual
Mathlib cycles. Every edge of the underlying simple graph appears in exactly two list
entries. A nowhere-zero Klein flow is assumed; bridgelessness alone is not used as a
substitute for the flow.

Source: Hušek–Šámal, [§1, Definitions 1.2–1.3, p. 2](https://arxiv.org/pdf/2607.24724v1#page=2); the simple-graph specialization follows from the indexed cover. -/
public theorem simple_double_cover [Finite V] (inj : Injective G.ends) {f : E → Label}
    (flow : o.IsNowhereZeroFlow f) : ∃ W : List (Σ v, G.underlying.Walk v v),
      (∀ w ∈ W, w.2.IsCycle) ∧ ∀ a ∈ G.underlying.edgeSet,
        W.countP (fun w => decide (a ∈ w.2.edges)) = 2 := by
  classical
  obtain ⟨L, ok, twice⟩ := circuit_double_cover o flow
  have convertList (T : List (Finset E)) (all : ∀ C ∈ T, Circuit G C) :
      ∃ W : List (Σ v, G.underlying.Walk v v),
      (∀ w ∈ W, w.2.IsCycle) ∧ ∀ e, W.countP (fun w => decide (G.ends e ∈ w.2.edges)) =
        T.countP (fun C => decide (e ∈ C)) := by
    induction T with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons C T ih =>
      obtain ⟨v, p, hp, mem⟩ := (all C (by simp)).simple inj
      obtain ⟨W, valid, count⟩ := ih (fun c m => all c (List.mem_cons_of_mem _ m))
      refine ⟨⟨v, p⟩ :: W, ?_, ?_⟩
      · intro w wm; rcases List.mem_cons.mp wm with rfl | wm; · exact hp
        exact valid _ wm
      · intro e; simp only [List.countP_cons, count, mem]
  obtain ⟨W, cyc, cnt⟩ := convertList L ok; refine ⟨W, cyc, ?_⟩
  intro a m; induction a using Sym2.inductionOn with | _ x y =>
    obtain ⟨e, eq⟩ := G.underlying_adj.mp (show G.underlying.Adj x y from m); rw [← eq, cnt, twice]

end SimpleGraph.EdgeIndexedMultigraph.Klein
