/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

/-!
# Certificates for independent sets in 2-connected cubic planar graphs

A yes-instance encodes a well-formed edge list for a 2-connected cubic planar graph on
`Fin n` and a threshold `0 < K ≤ n` for which there is an independent set of size at least `K`.

For a cubic graph on `Fin n` with decidable adjacency, `SimpleGraph.VisibleOrder.of_planar`
and `SimpleGraph.VisibleOrder.planar` let us check straight-line planarity using two injective
vertex orders. When the later end of an edge is inserted, no earlier vertex strictly between
its ends in horizontal order may still need an edge to a later vertex. We replace the ranks
in each order by their positions starting at zero to meet the verifier's strict bound of `n`.

The shared theorem `mem_NP_of_polyRaw` handles decoding. We prove that the list checks run in
polynomial time, that every accepted certificate establishes a yes-instance, and that every
yes-instance has an accepted certificate of polynomially bounded encoded length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

open SimpleGraph Finset

private theorem orders_of_planar {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hp : G.IsPlanar) :
    ∃ x y : Fin n → ℕ, (∀ a, x a < n) ∧ (∀ a, y a < n) ∧ G.VisibleOrder x y := by
  obtain ⟨x, y, ⟨ix, iy, vis⟩, -⟩ := VisibleOrder.of_planar hr hp
  have rank (f : Fin n → ℕ) (hf : Function.Injective f) :
      ∃ r : Fin n → ℕ, (∀ a, r a < n) ∧ Function.Injective r ∧
        ∀ a b, r a < r b ↔ f a < f b := by
    let s := univ.image f
    have hs : s.card = n := by simp [s, card_image_of_injective _ hf]
    let e := (s.orderIsoOfFin hs).symm
    let u (a : Fin n) : s := ⟨f a, mem_image_of_mem f (mem_univ a)⟩
    refine ⟨fun a => (e (u a)).val, fun a => (e (u a)).isLt, ?_, fun a b => e.lt_iff_lt⟩
    exact fun _ _ h => hf (congrArg Subtype.val (e.injective (Fin.ext h)))
  obtain ⟨X, bx, iX, ex⟩ := rank x ix
  obtain ⟨Y, by', iY, ey⟩ := rank y iy
  refine ⟨X, Y, bx, by', iX, iY, ?_⟩
  intro a b c d hab hcd hac hcb hy
  rw [lt_max_iff, ey, ey, ← lt_max_iff] at hy
  rw [← not_lt, max_lt_iff, ey, ey, ← max_lt_iff, not_lt]
  exact vis hab hcd ((ex a c).mp hac) ((ex c b).mp hcb) hy

/-! ### Checks on decoded lists

The first two lists record the horizontal and insertion orders, the third the chosen
vertices. The remaining lists certify connectivity by giving ranks descending to a root
for each deletion, including the empty deletion. All vertex loops use the length of the
first list, never an unchecked binary vertex count.
-/

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Instance := IndependentSetTwoConnectedCubicPlanarInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := List ℕ
private abbrev Cert := Row × Row × Row × List Row
private abbrev Bits := List Bool

private def Edge (es : Edges) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)

private def Legal (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private def coord (l : Row) (i : ℕ) := l.getD i 0

private def Ordered (vs : Row) (n : ℕ) (x : Row) : Prop :=
  (∀ a ∈ vs, coord x a < n) ∧ ∀ a ∈ vs, ∀ b ∈ vs, coord x a = coord x b → a = b

private def Visible (vs : Row) (es : Edges) (x h : Row) : Prop :=
  ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs, ∀ d ∈ vs, Edge es a b → Edge es c d →
    coord x a < coord x c → coord x c < coord x b →
    coord h c < max (coord h a) (coord h b) → coord h d ≤ max (coord h a) (coord h b)

private def Chosen (es : Edges) (n k : ℕ) (l : Row) : Prop :=
  l.Nodup ∧ k ≤ l.length ∧ (∀ a ∈ l, a < n) ∧ ∀ a ∈ l, ∀ b ∈ l, ¬Edge es a b

private def Tree (vs : Row) (es : Edges) (d : ℕ) (l : Row) : Prop :=
  ∃ r ∈ vs, r ≠ d ∧ ∀ a ∈ vs, a ≠ d → a ≠ r →
    ∃ b ∈ vs, b ≠ d ∧ Edge es a b ∧ coord l b < coord l a

open Classical in
private noncomputable def neighbors (vs : Row) (es : Edges) (a : ℕ) : Row :=
  vs.filter fun b => decide (Edge es a b)

private def Checks (i : Instance) (w : Cert) : Prop :=
  let vs := List.range w.1.length
  let n := i.1
  let es := i.2.1
  w.1.length = n ∧ 2 < n ∧ 0 < i.2.2 ∧ i.2.2 ≤ n ∧ Legal n es ∧
    (∀ a ∈ vs, (neighbors vs es a).length = 3) ∧
    (∀ d ∈ n :: vs, ∃ l ∈ w.2.2.2, Tree vs es d l) ∧
    Chosen es n i.2.2 w.2.2.1 ∧ Ordered vs n w.1 ∧ Ordered vs n w.2.1 ∧
    Visible vs es w.1 w.2.1

variable {n k : ℕ} {es : Edges}

private lemma edge_iff {a b : Fin n} : Edge es a b ↔ (edgeGraph n es).Adj a b := by
  simp [Edge, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_inj]

private lemma coord_ofFn (f : Fin n → ℕ) (a : Fin n) : coord (List.ofFn f) a = f a := by
  simp [coord, List.getD_eq_getElem?_getD, a.isLt]

private lemma ordered_iff (n : ℕ) (x : Row) : Ordered (List.range n) n x ↔
    (∀ a : Fin n, coord x a < n) ∧ Function.Injective (fun a : Fin n => coord x a) := by
  simp only [Ordered, List.mem_range, Function.Injective]
  constructor
  · exact fun ⟨h, g⟩ => ⟨fun a => h a a.isLt, fun a b e => Fin.ext (g a a.isLt b b.isLt e)⟩
  · exact fun ⟨h, g⟩ => ⟨fun a ha => h ⟨a, ha⟩, fun a ha b hb e =>
      congrArg Fin.val (@g ⟨a, ha⟩ ⟨b, hb⟩ e)⟩

private lemma visible_iff (n : ℕ) (es : Edges) (x h : Row) :
    Ordered (List.range n) n x ∧ Ordered (List.range n) n h ∧ Visible (List.range n) es x h ↔
      (∀ a : Fin n, coord x a < n) ∧ (∀ a : Fin n, coord h a < n) ∧
        (edgeGraph n es).VisibleOrder (fun a => coord x a) (fun a => coord h a) := by
  rw [ordered_iff, ordered_iff]
  constructor
  · rintro ⟨⟨bx, ix⟩, ⟨bh, ih⟩, g⟩
    refine ⟨bx, bh, ix, ih, ?_⟩
    intro a b c d e f
    exact g a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt)
      c (List.mem_range.mpr c.isLt) d (List.mem_range.mpr d.isLt) (edge_iff.mpr e) (edge_iff.mpr f)
  · rintro ⟨bx, bh, ix, ih, g⟩
    refine ⟨⟨bx, ix⟩, ⟨bh, ih⟩, ?_⟩
    intro a ha b hb c hc d hd e f
    exact @g ⟨a, List.mem_range.mp ha⟩ ⟨b, List.mem_range.mp hb⟩
      ⟨c, List.mem_range.mp hc⟩ ⟨d, List.mem_range.mp hd⟩ (edge_iff.mp e) (edge_iff.mp f)

open Classical in
private lemma cubic_iff (n : ℕ) (es : Edges) :
    (∀ a ∈ List.range n, (neighbors (List.range n) es a).length = 3) ↔
      (edgeGraph n es).IsRegularOfDegree 3 := by
  have eq (a : Fin n) : (neighbors (List.range n) es a).length = (edgeGraph n es).degree a := by
    rw [← card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup
      (show (neighbors (List.range n) es a).Nodup from List.nodup_range.filter _)]
    symm
    refine Finset.card_bij (fun b _ => b.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro b hb
      simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨b.isLt, edge_iff.mpr ((mem_neighborFinset _ _ _).mp hb)⟩
    · intro b hb
      simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hb
      exact ⟨⟨b, hb.1⟩, (mem_neighborFinset _ _ _).mpr (edge_iff.mp hb.2), rfl⟩
  constructor
  · intro h v; exact (eq v).symm.trans (h v (List.mem_range.mpr v.isLt))
  · intro h a ha
    let v : Fin n := ⟨a, List.mem_range.mp ha⟩
    exact (eq v).trans (h v)

open Classical in
private lemma explicit_bound (reg : (edgeGraph n es).IsRegularOfDegree 3) : n ≤ 2 * es.length := by
  let ends := es.map Prod.fst ++ es.map Prod.snd
  have sub : range n ⊆ ends.toFinset := by
    intro a ha
    let v : Fin n := ⟨a, mem_range.mp ha⟩
    have pos : 0 < ((edgeGraph n es).neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, reg v]; decide
    obtain ⟨w, hw⟩ := card_pos.mp pos
    have h := edge_iff.mpr ((mem_neighborFinset _ _ _).mp hw)
    rw [List.mem_toFinset, List.mem_append]
    rcases h.2 with h | h
    · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa [ends, two_mul] using (card_le_card sub).trans (List.toFinset_card_le _)

private lemma chosen_sound {l : Row} (h : Chosen es n k l) :
    IndependentSetTwoConnectedCubicPlanarFeasible (n, es, k) := by
  obtain ⟨nd, hk, hr, he⟩ := h
  let s : Finset (Fin n) := univ.filter fun a => a.val ∈ l
  refine ⟨s, ?_, ?_⟩
  · have eq : s.image Fin.val = l.toFinset := by
      ext a
      simp only [mem_image, s, mem_filter, mem_univ, true_and, List.mem_toFinset]
      exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun ha => ⟨⟨a, hr a ha⟩, ha, rfl⟩⟩
    rw [← List.toFinset_card_of_nodup nd, ← eq] at hk
    exact hk.trans card_image_le
  · rw [isIndepSet_iff]
    exact fun a ha b hb _ e => he a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 (edge_iff.mpr e)

private lemma chosen_complete (hf : IndependentSetTwoConnectedCubicPlanarFeasible (n, es, k)) :
    ∃ l, Chosen es n k l ∧ l.length ≤ n := by
  obtain ⟨s, hk, hi⟩ := hf
  change (edgeGraph n es).IsIndepSet _ at hi
  rw [isIndepSet_iff] at hi
  refine ⟨s.toList.map Fin.val, ⟨s.nodup_toList.map Fin.val_injective, by simpa using hk, ?_, ?_⟩,
    by simpa using s.card_le_univ⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  · intro a ha b hb h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have e : (edgeGraph n es).Adj v w := edge_iff.mp h
    exact hi (mem_toList.mp hv) (mem_toList.mp hw) e.ne e

private def domain (n d : ℕ) := {a : Fin n | a.val ≠ d}

private lemma tree_sound {d : ℕ} {l : Row} (h : Tree (List.range n) es d l) :
    ((edgeGraph n es).induce (domain n d)).Connected := by
  obtain ⟨r, hr, hd, hp⟩ := h
  let U := domain n d
  let g := (edgeGraph n es).induce U
  let root : U := ⟨⟨r, List.mem_range.mp hr⟩, hd⟩
  have reach (j : ℕ) : ∀ a : U, coord l a.val = j → g.Reachable root a := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro a he
      by_cases eq : a.val.val = r
      · have : a = root := Subtype.ext (Fin.ext eq)
        rw [this]
      obtain ⟨b, hb, hbd, e, lt⟩ := hp a.val (List.mem_range.mpr a.val.isLt) a.property eq
      let w : U := ⟨⟨b, List.mem_range.mp hb⟩, hbd⟩
      have adj : g.Adj a w := (edge_iff (a := a.val) (b := w.val)).mp e
      exact (ih _ (lt.trans_eq he) w rfl).trans adj.symm.reachable
  let _ : Nonempty U := ⟨root⟩
  exact ⟨fun a b => (reach _ a rfl).symm.trans (reach _ b rfl)⟩

private lemma tree_complete {d : ℕ} (hc : ((edgeGraph n es).induce (domain n d)).Connected) :
    ∃ l, Tree (List.range n) es d l ∧ l.length ≤ n ∧ ∀ a ∈ l, a < n := by
  classical
  let U := domain n d
  let g := (edgeGraph n es).induce U
  obtain ⟨r⟩ := hc.nonempty
  let f (a : Fin n) := if h : a ∈ U then g.dist r ⟨a, h⟩ else 0
  refine ⟨List.ofFn f, ⟨r.val.val, List.mem_range.mpr r.val.isLt, r.property, ?_⟩, by simp, ?_⟩
  · intro a ha hd ne
    let v : U := ⟨⟨a, List.mem_range.mp ha⟩, hd⟩
    have vr : v ≠ r := fun e => ne (congrArg (fun w : U => w.val.val) e)
    obtain ⟨w, e, he⟩ := exists_parent hc vr
    refine ⟨w.val, List.mem_range.mpr w.val.isLt, w.property, edge_iff.mpr
      (show (edgeGraph n es).Adj v.val w.val from e), ?_⟩
    change coord (List.ofFn f) w.val < coord (List.ofFn f) v.val
    rw [coord_ofFn, coord_ofFn]
    have hf (u : U) : f u.val = g.dist r u := by
      unfold f
      rw [dite_eq_left u.property]
    rw [hf w, hf v]
    exact (Nat.lt_succ_self _).trans_eq he
  · intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    dsimp only [f]
    split
    · rename_i hv
      obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist r ⟨v, hv⟩
      have hb : Fintype.card U ≤ n := by
        simpa using Fintype.card_le_of_injective (Subtype.val : U → Fin n) Subtype.val_injective
      exact he.symm.trans_lt (hp.length_lt.trans_le hb)
    · exact (Nat.zero_le _).trans_lt v.isLt

private lemma conn_sound {ts : List Row} (hn : 2 < n)
    (ht : ∀ d ∈ n :: List.range n, ∃ l ∈ ts, Tree (List.range n) es d l) :
    (edgeGraph n es).IsVertexConnected 2 := by
  refine ⟨by simpa, fun S hS => ?_⟩
  have del : ∃ d ∈ n :: List.range n, (↑S : Set (Fin n))ᶜ = domain n d := by
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
    · rw [card_eq_zero.mp h]
      refine ⟨n, by simp, ?_⟩
      ext v; simp [domain, v.isLt.ne]
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h
      refine ⟨v, by simp [v.isLt], ?_⟩
      ext w; simp [domain, Fin.val_inj]
  obtain ⟨d, hd, eq⟩ := del
  obtain ⟨l, -, hl⟩ := ht d hd
  rw [eq]; exact tree_sound hl

private lemma conn_complete (h : (edgeGraph n es).IsVertexConnected 2) :
    ∃ ts : List Row, (∀ d ∈ n :: List.range n, ∃ l ∈ ts, Tree (List.range n) es d l) ∧
      ts.length = n + 1 ∧ ∀ l ∈ ts, l.length ≤ n ∧ ∀ a ∈ l, a < n := by
  classical
  have row (d : Fin (n + 1)) : ∃ l, Tree (List.range n) es d l ∧ l.length ≤ n ∧ ∀ a ∈ l, a < n := by
    apply tree_complete
    by_cases hd : d.val < n
    · let v : Fin n := ⟨d, hd⟩
      have eq : domain n d = (↑({v} : Finset (Fin n)) : Set (Fin n))ᶜ := by
        ext w; simp [domain, ← Fin.val_inj, v]
      rw [eq]; exact h.connected_compl_singleton (by decide) v
    · have eq : domain n d = Set.univ := by
        ext w; simp [domain, show w.val ≠ d.val by have := w.isLt; omega]
      rw [eq]; exact (edgeGraph n es).induceUnivIso.connected_iff.mpr (h.connected (by decide))
  choose t ht hb using row
  refine ⟨List.ofFn t, ?_, by simp, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.mem_range] at hd
    let j : Fin (n + 1) := ⟨d, by omega⟩
    exact ⟨t j, List.mem_ofFn.mpr ⟨j, rfl⟩, ht j⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact hb j

private def Yes (i : Instance) : Prop :=
  WellFormed i ∧ IndependentSetTwoConnectedCubicPlanarFeasible i

private lemma sound (i : Instance) (w : Cert) (h : Checks i w) : Yes i := by
  obtain ⟨n, es, k⟩ := i
  simp only [Checks] at h
  obtain ⟨hlen, hn, hk, hkn, he, hdeg, ht, hsel, hvis⟩ := h
  rw [hlen] at hdeg ht hvis
  obtain ⟨-, -, vis⟩ := (visible_iff n es _ _).mp hvis
  exact ⟨⟨he, conn_sound hn ht, (cubic_iff n es).mp hdeg, vis.planar, hk, hkn⟩,
    chosen_sound hsel⟩

private noncomputable def bound : Polynomial ℕ :=
  let m := 2 * Polynomial.X
  let b := m * (2 * m + 1)
  3 * (2 * b + 1) + (m + 1) * (2 * b + 1)

private lemma complete {s : Bits} {i : Instance} (hs : bitDecode s = some i) (h : Yes i) :
    ∃ w, Checks i w ∧ (bitEncode w).length ≤ bound.eval s.length := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨⟨he, hc, hr, hp, hk, hkn⟩, hf⟩ := h
  change (edgeGraph n es).IsVertexConnected 2 at hc
  change (edgeGraph n es).IsRegularOfDegree 3 at hr
  obtain ⟨x, y, bx, by', vis⟩ := orders_of_planar hr hp
  obtain ⟨ts, ht, lt, bt⟩ := conn_complete hc
  obtain ⟨l, hl, bl⟩ := chosen_complete hf
  refine ⟨(List.ofFn x, List.ofFn y, l, ts), ?_, ?_⟩
  · simp only [Checks, List.length_ofFn]
    refine ⟨trivial, by simpa using hc.1, hk, hkn, he, (cubic_iff n es).mpr hr, ht, hl, ?_⟩
    rw [visible_iff]
    simp only [coord_ofFn]
    exact ⟨bx, by', vis⟩
  · let m := 2 * s.length
    let b := m * (2 * m + 1)
    have nm : n ≤ m := (explicit_bound hr).trans
      (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hs))
    have row {t : Row} (len : t.length ≤ n) (ht : ∀ a ∈ t, a < n) : (bitEncode t).length ≤ b :=
      bounded_nat_list_encode_length_le t m (len.trans nm) fun a ha => (ht a ha).trans_le nm
    have fn (f : Fin n → ℕ) (bf : ∀ a, f a < n) : (bitEncode (List.ofFn f)).length ≤ b := by
      apply row (by simp)
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact bf v
    have xlen := fn x bx
    have ylen := fn y by'
    have llen := row bl hl.2.2.1
    have tlen := PolyRaw.length_encode_list_le ts b fun t ht =>
      row (bt t ht).1 (bt t ht).2
    have tlen' := tlen.trans (Nat.mul_le_mul_right _ (show ts.length ≤ m + 1 by omega))
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, bound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    change _ ≤ 3 * (2 * b + 1) + (m + 1) * (2 * b + 1)
    omega

attribute [local fun_prop] PolyRaw.le

/-- **INDEPENDENT SET on 2-connected cubic planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetTwoConnectedCubicPlanar_mem_NP :
    independentSetTwoConnectedCubicPlanarDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw fun z : Instance × Cert => decide (Checks z.1 z.2) := by
    have decide_imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
        decide (p → q) = (!decide p || decide q) := by
      by_cases p <;> simp [*]
    have neighbors_eq (vs es a) : neighbors vs es a = vs.filter fun b => !decide (a = b) &&
        (decide ((a, b) ∈ es) || decide ((b, a) ∈ es)) := by
      exact List.filter_congr fun b _ =>
        Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (by simp [Edge]))
    simp only [Checks, Legal, Chosen, Ordered, Visible, Tree, neighbors_eq, Edge, coord, max_def,
      ← List.dedup_eq_self]
    simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
      decide_imp, ne_eq]
    fun_prop
  refine mem_NP_of_polyRaw (P := Yes) ?_ ?_ ?_ ?_ (fun x => ?_) hV
    (fun i c h => sound i c (of_decide_eq_true h)) bound ?_
  any_goals repeat' first
    | exact polyCanonical_nat | exact polyDecodable_nat | apply polyCanonical_prod
    | apply polyDecodable_prod | apply polyCanonical_list | apply polyDecodable_list
  · cases h : bitDecode (α := Instance) x <;>
      simp [independentSetTwoConnectedCubicPlanarDec, h, Yes]
  · intro i h
    obtain ⟨c, hc, he⟩ := complete (bitDecode_bitEncode i) h
    exact ⟨c, decide_eq_true hc, he⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar
