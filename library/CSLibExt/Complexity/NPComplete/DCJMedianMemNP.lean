/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith

/-!
# DCJ MEDIAN belongs to NP

The certificate lists the median and the successive graphs after each move on three paths, each
graph as an edge list. The check runs over the extremities, listed as the positions of the
doubled gene list: it compares graphs by their adjacencies and searches for the extremities of
each move. For a yes-instance, the DCJ distance formula gives an accepted certificate in which
each path has at most as many moves as there are genes, independently of the binary budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Path := List Edges
private abbrev Cert := Edges × Path × Path × Path

/-! ### The certificate predicate -/

private def route (i : DCJMedianInstance) (e m : Edges) (p : Path) : Prop :=
  let l := (e :: p).map (genome i)
  l.IsChain IsDCJ ∧ l.getLast? = some (genome i m)

private def valid (i : DCJMedianInstance) (c : Cert) : Prop :=
  WellFormed i ∧ IsGenome (genome i c.1) ∧
  c.2.1.length + c.2.2.1.length + c.2.2.2.length ≤ i.2.2.2.2 ∧
  route i i.2.1 c.1 c.2.1 ∧ route i i.2.2.1 c.1 c.2.2.1 ∧ route i i.2.2.2.1 c.1 c.2.2.2

/-! ### The check on lists of numbers

`V` lists the vertices, and a graph is an edge list or a Boolean relation on numbers. The names
ending in `B` are the Boolean forms of `IsGenome`, `IsDCJ`, `GenomeList` and `route` on `V`. -/

/-- Adjacency in the graph of the edge list `e`. -/
private def adj (e : Edges) (x y : ℕ) : Bool :=
  !decide (x = y) && (decide ((x, y) ∈ e) || decide ((y, x) ∈ e))

/-- Equality of the unordered pairs `xy` and `pq`. -/
private def same (x y p q : ℕ) : Bool :=
  decide (x = p) && decide (y = q) || decide (x = q) && decide (y = p)

/-- Adjacency in the graph whose only possible edge is `pq`. -/
private def link (p q x y : ℕ) : Bool := same x y p q && !decide (x = y)

/-- Whether the edge list `e` and the relation `r` have the same adjacencies on `V`. -/
private def graphIs (V : List ℕ) (e : Edges) (r : ℕ → ℕ → Bool) : Bool :=
  V.all fun x => V.all fun y => decide (adj e x y = r x y)

/-- Whether `x` has no neighbour in `V` in the graph of the edge list `e`. -/
private def free (V : List ℕ) (e : Edges) (x : ℕ) : Bool := V.all fun y => !adj e x y

private def genomeB (V : List ℕ) (e : Edges) : Bool :=
  V.all fun v => V.all fun x => V.all fun y => !(adj e v x && adj e v y) || decide (x = y)

private def dcjB (V : List ℕ) (e d : Edges) : Bool :=
  (V.any fun p => V.any fun q => adj e p q &&
    graphIs V d fun x y => adj e x y && !same x y p q) ||
  (V.any fun p => V.any fun q => !decide (p = q) && free V e p && free V e q &&
    graphIs V d fun x y => adj e x y || link p q x y) ||
  (V.any fun p => V.any fun q => V.any fun r => adj e p q && free V e r &&
    graphIs V d fun x y => adj e x y && !same x y p q || link p r x y) ||
  V.any fun p => V.any fun q => V.any fun r => V.any fun s =>
    adj e p q && adj e r s && !same p q r s &&
      graphIs V d fun x y =>
        adj e x y && !(same x y p q || same x y r s) || link p r x y || link q s x y

private def listB (V : List ℕ) (e : Edges) : Bool :=
  decide (e.dedup = e) && (e.all fun a => decide (a.1 ∈ V) && decide (a.2 ∈ V) &&
    !decide (a.1 = a.2) && !decide ((a.2, a.1) ∈ e)) && genomeB V e

private def routeB (V : List ℕ) (e m : Edges) (p : Path) : Bool :=
  ((e :: p).zip p).all (fun z => dcjB V z.1 z.2) &&
    graphIs V ((e :: p).getD p.length []) (adj m)

private def check (z : DCJMedianInstance × Cert) : Bool :=
  let V := List.range (z.1.1 ++ z.1.1).length
  z.1.1.all id && listB V z.1.2.1 && listB V z.1.2.2.1 && listB V z.1.2.2.2.1 &&
    genomeB V z.2.1 &&
    decide (z.2.2.1.length + z.2.2.2.1.length + z.2.2.2.2.length ≤ z.1.2.2.2.2) &&
    routeB V z.1.2.1 z.2.1 z.2.2.1 && routeB V z.1.2.2.1 z.2.1 z.2.2.2.1 &&
    routeB V z.1.2.2.2.1 z.2.1 z.2.2.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check routeB listB dcjB genomeB graphIs free link same adj
  fun_prop

variable {n : ℕ} {i : DCJMedianInstance}

private theorem any_range {f : ℕ → Bool} :
    (List.range n).any f = true ↔ ∃ x : Fin n, f x = true := by simp [Fin.exists_iff]

private theorem all_range {f : ℕ → Bool} :
    (List.range n).all f = true ↔ ∀ x : Fin n, f x = true := by simp [Fin.forall_iff]

private theorem adj_iff {e : Edges} {x y : Fin n} :
    adj e x y = true ↔ (edgeGraph n e).Adj x y := by simp [adj, edgeGraph, Fin.ext_iff]

private theorem same_iff {x y p q : Fin n} : same x y p q = true ↔ s(x, y) = s(p, q) := by
  simp [same, Fin.ext_iff]

private theorem link_iff {x y p q : Fin n} :
    link p q x y = true ↔ (SimpleGraph.edge p q).Adj x y := by
  simp [link, same_iff, SimpleGraph.edge_adj, Fin.ext_iff]

private theorem free_iff {e : Edges} {x : Fin n} :
    free (List.range n) e x = true ↔ ∀ y, ¬ (edgeGraph n e).Adj x y := by
  simp only [free, all_range, ← adj_iff, Bool.not_eq_true', Bool.not_eq_true]

private theorem graphIs_iff {e : Edges} {r : ℕ → ℕ → Bool} {G : SimpleGraph (Fin n)}
    (h : ∀ x y : Fin n, r x y = true ↔ G.Adj x y) :
    graphIs (List.range n) e r = true ↔ edgeGraph n e = G := by
  simp only [graphIs, all_range, decide_eq_true_eq, SimpleGraph.ext_iff, funext_iff, eq_iff_iff,
    ← adj_iff, ← h, ← Bool.eq_iff_iff]

private theorem genomeB_iff {e : Edges} :
    genomeB (List.range n) e = true ↔ IsGenome (edgeGraph n e) := by
  simp only [genomeB, IsGenome, all_range, ← adj_iff, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← imp_iff_not_or, and_imp,
    Fin.ext_iff]

private theorem dcjB_iff {e d : Edges} :
    dcjB (List.range n) e d = true ↔ IsDCJ (edgeGraph n e) (edgeGraph n d) := by
  simp only [dcjB, IsDCJ, any_range, Bool.or_eq_true, Bool.and_eq_true, or_assoc, and_assoc,
    adj_iff, free_iff, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, same_iff,
    ← Fin.ext_iff]
  refine or_congr (exists₂_congr fun p q => and_congr_right' (graphIs_iff fun x y => ?_))
    (or_congr (exists₂_congr fun p q => and_congr_right' (and_congr_right' (and_congr_right'
      (graphIs_iff fun x y => ?_)))) (or_congr (exists₂_congr fun p q => exists_congr fun r =>
        and_congr_right' (and_congr_right' (graphIs_iff fun x y => ?_)))
        (exists₂_congr fun p q => exists₂_congr fun r s => and_congr_right' (and_congr_right'
          (and_congr_right' (graphIs_iff fun x y => ?_))))))
  all_goals simp [adj_iff, same_iff, link_iff, SimpleGraph.deleteEdges_adj, or_assoc, and_assoc,
    ← Bool.not_eq_true]

private theorem isChain_iff_zip {α : Type} {S : α → α → Prop} {l : List α} : ∀ {a : α},
    (a :: l).IsChain S ↔ ∀ z ∈ (a :: l).zip l, S z.1 z.2 := by
  induction l with
  | nil => simp
  | cons b l ih => intro a; simp [List.isChain_cons_cons, ih]

private theorem listB_iff {e : Edges} :
    listB (List.range (2 * numGenes i)) e = true ↔ GenomeList i e := by
  simp only [listB, GenomeList, genomeB_iff, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, and_assoc,
    genome, ne_eq]

private theorem routeB_iff {e m : Edges} {p : Path} :
    routeB (List.range (2 * numGenes i)) e m p = true ↔ route i e m p := by
  rw [routeB, route, Bool.and_eq_true, graphIs_iff fun _ _ => adj_iff, List.isChain_map,
    isChain_iff_zip, List.getLast?_map, List.getLast?_eq_getElem?]
  simp [dcjB_iff, genome]

private theorem check_iff {c : Cert} : check (i, c) = true ↔ valid i c := by
  have hn : (i.1 ++ i.1).length = 2 * numGenes i := by simp [numGenes, two_mul]
  simp only [check, hn, valid, WellFormed, listB_iff, genomeB_iff, routeB_iff, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, id, and_assoc, genome]

/-! ### Soundness and small certificates -/

private theorem within_of_route {i : DCJMedianInstance} {e m : Edges} {p : Path}
    (h : route i e m p) : DCJWithin (genome i e) (genome i m) p.length :=
  ⟨(e :: p).map (genome i), by simp, rfl, h.2, h.1⟩

private theorem sound {i : DCJMedianInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ DCJMedianFeasible i := by
  obtain ⟨hw, hm, hk, ha, hb, hc⟩ := h
  exact ⟨hw, _, hm, _, _, _, hk, within_of_route ha, within_of_route hb, within_of_route hc⟩

/-- The distance formula gives an even stronger cap than cutting and rejoining all edges:
a shortest route takes at most the number of genes. -/
private theorem short_path {N k : ℕ} {G H : SimpleGraph (Fin (2 * N))}
    (hg : IsGenome G) (hh : IsGenome H) (hk : DCJWithin G H k) :
    ∃ p : List (SimpleGraph (Fin (2 * N))), p.length ≤ N ∧ p.length ≤ k ∧
      (G :: p).IsChain IsDCJ ∧ (G :: p).getLast? = some H := by
  obtain ⟨d, hd, ⟨l, hl, h₀, h₁, hc⟩, hmin⟩ :=
    WantedExt.Biology.ComputationalBiology.DCJDistanceWanted.dcj_distance G H hg hh
  have := hmin k hk
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain rfl : a = G := Option.some.inj h₀
    rw [List.length_cons] at hl
    exact ⟨l, by omega, by omega, hc, h₁⟩

private def graphBound (n : ℕ) := 2 * n * (2 * n) * (6 * (2 * n) + 3)

/-- List all ordered adjacent pairs. This works even without a matching invariant for the
intermediate graphs, and the length estimate only needs the size of the vertex set. -/
private theorem represent (i : DCJMedianInstance) (G : SimpleGraph (Fin (2 * numGenes i))) :
    ∃ e : Edges, genome i e = G ∧ (bitEncode e).length ≤ graphBound (numGenes i) := by
  classical
  let N := 2 * numGenes i
  let l := (Finset.univ : Finset (Fin N × Fin N)).toList.filter fun p => G.Adj p.1 p.2
  let e := l.map fun p => (p.1.val, p.2.val)
  have mem (x y : Fin N) : (x.val, y.val) ∈ e ↔ G.Adj x y := by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ : a = x ∧ b = y :=
        ⟨Fin.ext (Prod.mk.inj he).1, Fin.ext (Prod.mk.inj he).2⟩
      exact of_decide_eq_true (List.mem_filter.mp hab).2
    · intro h
      exact List.mem_map.mpr ⟨(x, y), by simp [l, h], rfl⟩
  refine ⟨e, ?_, ?_⟩
  · ext x y
    rw [genome, edgeGraph, SimpleGraph.fromRel_adj, mem, mem]
    exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, .inl h⟩⟩
  · have hlen : e.length ≤ N * N := by
      simp only [e, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    refine (length_bitEncode_list_le (m := 3 * N + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul hlen (by omega))
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have h₁ := (size_le_self q.1.val).trans q.1.isLt.le
    have h₂ := (size_le_self q.2.val).trans q.2.isLt.le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega

private theorem short_route {i : DCJMedianInstance} {e m : Edges} {k : ℕ}
    (he : IsGenome (genome i e)) (hm : IsGenome (genome i m))
    (hk : DCJWithin (genome i e) (genome i m) k) :
    ∃ p, route i e m p ∧ p.length ≤ k ∧
      (bitEncode p).length ≤ numGenes i * (2 * graphBound (numGenes i) + 1) := by
  obtain ⟨l, hl, hlk, hc, ht⟩ := short_path he hm hk
  choose enc henc hb using represent i
  have hmap : (l.map enc).map (genome i) = l := by
    simp [List.map_map, Function.comp_def, henc]
  refine ⟨l.map enc, by simpa [route, hmap] using And.intro hc ht, by simpa using hlk, ?_⟩
  apply (length_bitEncode_list_le (m := graphBound (numGenes i))
    (l := l.map enc) ?_).trans (Nat.mul_le_mul_right _ (by simpa using hl))
  intro e he
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp he
  exact hb g

private theorem complete {i : DCJMedianInstance} (hw : WellFormed i) (hf : DCJMedianFeasible i) :
    ∃ c, valid i c ∧ (bitEncode c).length ≤ 1000 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨M, hM, a, b, c, hk, ha, hb, hc⟩ := hf
  obtain ⟨m, rfl, hm⟩ := represent i M
  obtain ⟨p, hp, hpa, lp⟩ := short_route hw.2.1.2.2 hM ha
  obtain ⟨q, hq, hqb, lq⟩ := short_route hw.2.2.1.2.2 hM hb
  obtain ⟨r, hr, hrc, lr⟩ := short_route hw.2.2.2.2.2 hM hc
  refine ⟨(m, p, q, r), ⟨hw, hM, ?_, hp, hq, hr⟩, ?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add hpa hqb) hrc).trans hk
  · have hn : numGenes i ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.1).trans (by rw [length_bitEncode_prod]; omega)
    generalize (bitEncode i).length = k at hn ⊢
    simp only [length_bitEncode_prod]
    apply le_trans _ (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 4))
    unfold graphBound at hm lp lq lr
    nlinarith [Nat.zero_le (numGenes i ^ 3), Nat.zero_le (numGenes i ^ 4)]

/-- **DCJ MEDIAN for multichromosomal genomes belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dcjMedian_mem_NP :
    dcjMedianDec ∈ Cslib.Complexity.NP := by
  have ce : PolyCanonical Edges :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cp := polyCanonical_list ce
  have dp := polyDecodable_list de
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DCJMedianFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod ce
      (polyCanonical_prod ce (polyCanonical_prod ce polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod de
      (polyDecodable_prod de (polyDecodable_prod de polyDecodable_nat))))
    (polyCanonical_prod ce (polyCanonical_prod cp (polyCanonical_prod cp cp)))
    (polyDecodable_prod de (polyDecodable_prod dp (polyDecodable_prod dp dp)))
    (fun x => ?_) polyRaw_check (fun _ _ h => sound (check_iff.mp h))
    (Polynomial.C 1000 * (Polynomial.X + 1) ^ 4) (fun i h => ?_)
  · unfold dcjMedianDec
    cases bitDecode (α := DCJMedianInstance) x <;> simp
  · obtain ⟨c, hc, hl⟩ := complete h.1 h.2
    exact ⟨c, check_iff.mpr hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.DCJMedian
