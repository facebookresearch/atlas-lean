/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.BipartiteExtendability
public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-isolated obstructions to a perfect bipartite matching

Draw each edge between two labeled classes of $n$ vertices independently with probability
$p$. A missing perfect matching has a Hall witness. Choose a smallest witness across both
sides. Erasing one source vertex and comparing with the complementary witness on the other
side give a certificate with $j+1$ source vertices, $j$ target vertices and at least $2j$
internal edges, where $1\le j\le\lfloor(n-1)/2\rfloor$ if no vertex is isolated.

`finite_bound` counts certificates rather than treating the Hall events as independent.
`geometric_bound` sums the resulting estimate. In the critical window the probability
of a perfect matching thus differs by $o(1)$ from the probability of no isolated vertex
(`critical_gap`). This does not compute the limiting probability of no isolated vertex.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF of
December 8, 2026, [§6.1, Theorem 6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108).
The source states its finite-offset case for $c>0$. The parity-sensitive endpoint,
geometric majorant and extension to every real limiting offset are derived here. Two disjoint
two-leaf stars centered on opposite sides attain the odd-order endpoint.
-/

open Finset MeasureTheory Filter Topology
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval
namespace MathlibExt.Combinatorics.BipartiteMatching

variable {n : ℕ}
local notation "V" => Fin n
local notation "E" => Fin n × Fin n
local notation "Graph" => (Fin n × Fin n) → Bool

private def coord (b : Bool) : E ≃ E := if b then Equiv.prodComm _ _ else Equiv.refl _
private def adj (ω : Graph) (b : Bool) (x y : V) := ω (coord b (x, y)) = true
private instance (ω : Graph) (b : Bool) (x y : V) : Decidable (adj ω b x y) :=
  inferInstanceAs (Decidable (_ = true))
private lemma flip (ω : Graph) (b : Bool) (x y : V) : adj ω (!b) x y ↔ adj ω b y x := by
  cases b <;> rfl

/-- **A perfect bipartite matching.** A permutation matches every left vertex to a different
right vertex along a present edge; the two vertex classes have the same finite size.

Source: Frieze and Karoński, *Introduction to Random Graphs*,
[§6.1, Theorem 6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
@[expose] public def HasMatching (ω : Graph) : Prop := ∃ e : Equiv.Perm V, ∀ x, ω (x, e x) = true

/-- **No isolated vertex on either side.** Each row and each column of the bipartite
adjacency matrix contains a present edge.

Source: Frieze and Karoński,
[§6.1, Theorem 6.1, p. 98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
@[expose] public def NoIsolate (ω : Graph) : Prop :=
  (∀ x, ∃ y, ω (x, y) = true) ∧ ∀ y, ∃ x, ω (x, y) = true

/-- **Bipartite graph of an edge indicator.** Take two disjoint copies of the finite
vertex type and insert exactly the designated left–right edges, in either orientation.

Source: Frieze and Karoński, [§6.1, p. 98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public abbrev graphOf (ω : Graph) : SimpleGraph (V ⊕ V) :=
  SimpleGraph.Plummer.graph (fun x y => ω (x, y) = true)

/-- **The permutation criterion is a graph perfect matching.** A supported permutation
exists if and only if the bipartite graph has a spanning matching subgraph in Mathlib's
sense. Thus the probability estimates apply to actual graph matchings.

Source: the correspondence implicit in Frieze and Karoński,
[§6.1, (6.1), pp. 97–98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public theorem matching_iff (ω : Graph) :
    HasMatching ω ↔ ∃ M : (graphOf ω).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨e, he⟩
    let f : V ⊕ V → V ⊕ V := Sum.elim (fun x ↦ Sum.inr (e x)) (fun y ↦ Sum.inl (e.symm y))
    have inv : Function.Involutive f := by rintro (x | y) <;> simp [f]
    let M : (graphOf ω).Subgraph := {
      verts := Set.univ
      Adj := fun u v ↦ f u = v
      adj_sub := by
        rintro (x | y) _ rfl
        · exact he x
        · simpa [f, graphOf, SimpleGraph.Plummer.graph] using he (e.symm y)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by intro u v h; change f u = v at h; subst v; exact inv u⟩ }
    exact ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
      (fun v ↦ ⟨f v, rfl, fun _ h ↦ Eq.symm h⟩)⟩
  · rintro ⟨M, hM⟩
    have h := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    have cross (x : V) : ∃ y : V, M.Adj (.inl x) (.inr y) := by
      obtain ⟨w, hw, _⟩ := h (.inl x); cases w with
      | inl _ => exact False.elim (M.adj_sub hw)
      | inr y => exact ⟨y, hw⟩
    choose f hf using cross
    have inj : Function.Injective f := by
      intro x y eq; have a := (hf x).symm; have b := (hf y).symm; rw [← eq] at b
      exact Sum.inl.inj ((h (.inr (f x))).unique a b)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x ↦ M.adj_sub (hf x)⟩

/-- **The row and column condition is non-isolation.** Every coordinate row and column
contains an edge exactly when each vertex in the corresponding graph has a neighbor.

Source: Frieze and Karoński,
[§6.1, Theorem 6.1, p. 98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public theorem noIsolate_iff (ω : Graph) : NoIsolate ω ↔ ∀ v, ∃ w, (graphOf ω).Adj v w := by
  constructor
  · rintro h (x | y)
    · obtain ⟨y, hy⟩ := h.1 x; exact ⟨.inr y, hy⟩
    · obtain ⟨x, hx⟩ := h.2 y; exact ⟨.inl x, hx⟩
  · intro h; constructor
    · intro x; obtain ⟨w, hw⟩ := h (.inl x); cases w with
      | inl _ => exact False.elim hw
      | inr y => exact ⟨y, hw⟩
    · intro y; obtain ⟨w, hw⟩ := h (.inr y); cases w with
      | inr _ => exact False.elim hw
      | inl x => exact ⟨x, hw⟩

private lemma noIso {ω : Graph} (h : NoIsolate ω) (b : Bool) (x : V) : ∃ y, adj ω b x y := by
  cases b; exacts [h.1 x, h.2 x]
private lemma matching_noIso {ω : Graph} (h : HasMatching ω) : NoIsolate ω := by
  obtain ⟨e, he⟩ := h; exact ⟨fun x ↦ ⟨_, he x⟩, fun y ↦ ⟨e.symm y, by simpa using he (e.symm y)⟩⟩

/-- **Neighborhood on a chosen side.** Take the union of the neighbor sets of $S$;
`false` starts on the left and `true` starts on the right.

Source: Frieze and Karoński,
[§6.1, (6.1), p. 98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public abbrev neighbors (ω : Graph) (b : Bool) (s : Finset V) : Finset V :=
  SimpleGraph.Plummer.neighbors (fun x y => ω (if b then (y, x) else (x, y)) = true) s

private lemma in_neighbors (ω : Graph) (b : Bool) (s : Finset V) (y : V) :
    y ∈ neighbors ω b s ↔ ∃ x ∈ s, adj ω b x y := by
  cases b <;> simp [neighbors, SimpleGraph.Plummer.neighbors, adj, coord]

private lemma hall (ω : Graph) : HasMatching ω ↔ ∀ s, s.card ≤ (neighbors ω false s).card := by
  have eq (s : Finset V) : neighbors ω false s =
      s.biUnion (fun x ↦ univ.filter fun y ↦ ω (x, y) = true) := by
    ext y; simp [neighbors, SimpleGraph.Plummer.neighbors]
  simp only [eq]; rw [Finset.all_card_le_biUnion_card_iff_existsInjective']; constructor
  · rintro ⟨e, he⟩; exact ⟨e, e.injective, fun x ↦ mem_filter.mpr ⟨mem_univ _, he x⟩⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun x ↦ (mem_filter.mp (he x)).2⟩

-- Minimize over both orientations so the complementary witness competes on equal terms.
private lemma minimal {ω : Graph} (hn : ¬ HasMatching ω) :
    ∃ b s, (neighbors ω b s).card < s.card ∧
      ∀ b' s', (neighbors ω b' s').card < s'.card → s.card ≤ s'.card := by
  classical
  rw [hall] at hn; push Not at hn; obtain ⟨s, hs⟩ := hn
  let P (k : ℕ) := ∃ (b : Bool) (t : Finset V), t.card = k ∧ (neighbors ω b t).card < k
  have ex : ∃ k, P k := ⟨s.card, false, s, rfl, hs⟩
  obtain ⟨b, t, eq, defi⟩ := Nat.find_spec ex
  exact ⟨b, t, eq ▸ defi, fun b' s' h ↦ eq.trans_le (Nat.find_min' ex ⟨b', s', rfl, h⟩)⟩

/-- **A small Hall witness.** Without isolated vertices a graph that has no perfect
matching has a deficient set $S$ on one side with $2\le |S|\le\lfloor(n+1)/2\rfloor$.
Its neighborhood has exactly $|S|-1$ vertices, each joined to at least two vertices of
$S$. The proof takes a smallest witness across both sides; the sizes can tie in odd order.

Source: Frieze and Karoński,
[§6.1, proof of Theorem 6.1, pp. 98–99](https://www.math.cmu.edu/~af1p/Book.pdf#page=108);
the integer endpoint follows here by comparing $S$ with the complementary witness. -/
public theorem small_witness {ω : Graph} (hi : NoIsolate ω) (hn : ¬ HasMatching ω) :
    ∃ (b : Bool) (s : Finset V), 2 ≤ s.card ∧ s.card ≤ (n + 1) / 2 ∧
      (neighbors ω b s).card + 1 = s.card ∧ ∀ y ∈ neighbors ω b s,
      2 ≤ (s.filter fun x ↦ ω (if b then (y, x) else (x, y)) = true).card := by
  classical
  obtain ⟨b, s, hd, least⟩ := minimal hn
  let t := neighbors ω b s
  have ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := ne
  have erase (a : V) (ha : a ∈ s) : (s.erase a).card ≤ (neighbors ω b (s.erase a)).card := by
    by_contra! h; have := least b _ h; rw [card_erase_of_mem ha] at this; omega
  have sub (a : V) : neighbors ω b (s.erase a) ⊆ t := fun y hy ↦ by
    obtain ⟨z, hz, adjz⟩ := (in_neighbors ..).mp hy
    exact (in_neighbors ..).mpr ⟨z, mem_of_mem_erase hz, adjz⟩
  have eq : t.card + 1 = s.card := by
    have h := (erase x hx).trans (card_le_card (sub x))
    rw [card_erase_of_mem hx] at h
    change t.card < s.card at hd; omega
  obtain ⟨y, hy⟩ := noIso hi b x
  have htpos := card_pos.mpr (show t.Nonempty from ⟨y, (in_neighbors ..).mpr ⟨x, hx, hy⟩⟩)
  have comp : neighbors ω (!b) tᶜ ⊆ sᶜ := by
    intro a h; obtain ⟨z, hz, az⟩ := (in_neighbors ..).mp h; rw [mem_compl] at hz ⊢
    exact fun ha ↦ hz ((in_neighbors ..).mpr ⟨a, ha, (flip ..).mp az⟩)
  have rev : (neighbors ω (!b) tᶜ).card < tᶜ.card := by
    have h := card_le_card comp; simp only [card_compl, Fintype.card_fin] at h ⊢
    have hsn : s.card ≤ n := by simpa using card_le_univ s
    omega
  have bound := least (!b) _ rev; simp only [card_compl, Fintype.card_fin] at bound
  refine ⟨b, s, by omega, by omega, eq, ?_⟩
  intro v hv
  obtain ⟨a, ha, av⟩ := (in_neighbors ..).mp hv
  have still : v ∈ neighbors ω b (s.erase a) := by
    have h := erase a ha; rw [card_erase_of_mem ha] at h
    have heq : neighbors ω b (s.erase a) = t := eq_of_subset_of_card_le (sub a) (by omega)
    exact heq.symm ▸ hv
  obtain ⟨d, hd', dv⟩ := (in_neighbors ..).mp still
  have edge (z : V) (h : adj ω b z v) : ω (if b then (v, z) else (z, v)) = true := by
    cases b <;> exact h
  exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, edge _ av⟩, d,
    mem_filter.mpr ⟨mem_of_mem_erase hd', edge _ dv⟩, (ne_of_mem_erase hd').symm⟩

private def rect (b : Bool) (s t : Finset V) : Finset E := (s ×ˢ t).map (coord b).toEmbedding

private lemma rect_card (b : Bool) (s t : Finset V) : (rect b s t).card = s.card * t.card := by
  simp [rect]
private lemma rect_mem (b : Bool) (s t : Finset V) (x y : V) :
    coord b (x, y) ∈ rect b s t ↔ x ∈ s ∧ y ∈ t := by simp [rect]

private def cylinder (b : Bool) (s t : Finset V) (d : Finset E) : Set Graph :=
  containsEvent d ∩ avoidEvent (rect b s tᶜ)

private lemma mixed {α : Type*} [Fintype α] (p : I) {s t : Finset α}
    (hd : Disjoint s t) :
    (randomSubsetLaw (fun _ : α ↦ p)).real (containsEvent s ∩ avoidEvent t) =
      (p : ℝ) ^ s.card * (1 - p) ^ t.card := by
  classical
  have ind : (randomSubsetLaw (fun _ : α ↦ p)).real (containsEvent s ∩ avoidEvent t) =
      (randomSubsetLaw (fun _ : α ↦ p)).real (containsEvent s) *
        (randomSubsetLaw (fun _ : α ↦ p)).real (avoidEvent t) := by
    simp only [containsEvent_eq_pi, avoidEvent_eq_pi, ← Set.pi_inter_distrib,
      measureReal_def, randomSubsetLaw, Measure.pi_pi, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    apply prod_congr rfl; intro i _
    by_cases a : i ∈ s
    · have c : i ∉ t := disjoint_left.mp hd a; simp [a, c]
    · by_cases c : i ∈ t <;> simp [a, c]
  rw [ind, randomSubsetLaw_real_containsEvent, randomSubsetLaw_real_avoidEvent]; simp

private lemma cylinder_mass (p : I) (b : Bool) (s t : Finset V) {d : Finset E}
    (h : d ⊆ rect b s t) :
    (randomSubsetLaw (fun _ : E ↦ p)).real (cylinder b s t d) =
      (p : ℝ) ^ d.card * (1 - p) ^ (s.card * (n - t.card)) := by
  have di : Disjoint d (rect b s tᶜ) := by
    apply disjoint_left.mpr; intro e a c
    obtain ⟨u, hu, eq⟩ := mem_map.mp (h a); subst e
    exact (mem_compl.mp ((rect_mem ..).mp c).2) (mem_product.mp hu).2
  rw [cylinder, mixed p di, rect_card, card_compl, Fintype.card_fin]

private lemma certificate {ω : Graph} (hi : NoIsolate ω) (hn : ¬ HasMatching ω) :
    ∃ b j, j ∈ Icc 1 ((n - 1) / 2) ∧ ∃ s ∈ (univ : Finset V).powersetCard (j + 1),
      ∃ t ∈ (univ : Finset V).powersetCard j,
      ∃ d ∈ (rect b s t).powersetCard (2 * j), ω ∈ cylinder b s t d := by
  classical
  obtain ⟨b, s, hk, hsmall, ht, hdeg⟩ := small_witness hi hn
  let t := neighbors ω b s
  let D (y : V) := (s.filter fun x ↦ adj ω b x y).map
    (Function.Embedding.trans (Function.Embedding.sectL V y) (coord b).toEmbedding)
  have memD (y : V) (e : E) : e ∈ D y ↔ ∃ x ∈ s, adj ω b x y ∧ coord b (x, y) = e := by
    simp [D, Function.Embedding.sectL]; aesop
  have hcard (y : V) (hy : y ∈ t) : 2 ≤ (D y).card := by
    simp only [D, card_map]; have h := hdeg y hy; cases b <;> exact h
  have dd : (t : Set V).PairwiseDisjoint D := by
    intro y _ z _ yz; apply disjoint_left.mpr; intro e a c
    obtain ⟨x, _, _, hx⟩ := (memD ..).mp a; obtain ⟨w, _, _, hw⟩ := (memD ..).mp c
    exact yz (congrArg Prod.snd ((coord b).injective (hx.trans hw.symm)))
  have sz : 2 * t.card ≤ (t.biUnion D).card := by
    rw [card_biUnion dd]; simpa [Nat.mul_comm] using sum_le_sum (f := fun _ ↦ 2) hcard
  obtain ⟨d, ds, dc⟩ := exists_subset_card_eq sz
  have sub : d ⊆ rect b s t := by
    intro e he; obtain ⟨y, hy, mem⟩ := mem_biUnion.mp (ds he)
    obtain ⟨x, hx, _, rfl⟩ := (memD ..).mp mem
    exact (rect_mem ..).mpr ⟨hx, hy⟩
  change t.card + 1 = s.card at ht
  refine ⟨b, t.card, mem_Icc.mpr ⟨by omega, by omega⟩,
    s, mem_powersetCard.mpr ⟨subset_univ _, ht.symm⟩, t, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    d, mem_powersetCard.mpr ⟨sub, dc⟩, ?_, ?_⟩
  · intro e he; obtain ⟨y, _, mem⟩ := mem_biUnion.mp (ds he)
    obtain ⟨x, _, a, rfl⟩ := (memD ..).mp mem; exact a
  · intro e he; obtain ⟨⟨x, y⟩, hm, rfl⟩ := mem_map.mp he; obtain ⟨hx, hy⟩ := mem_product.mp hm
    cases a : ω (coord b (x, y))
    · rfl
    · exact False.elim ((mem_compl.mp hy) ((in_neighbors ..).mpr ⟨x, hx, a⟩))

/-- **Contribution of a Hall witness of size $j+1$.** Choose the $j+1$ vertices on
one side and $j$ on the other, then choose $2j$ required edges in their rectangle.
All $(j+1)(n-j)$ edges from the chosen source vertices to the complement of the target
set must be absent. For $0\le p\le1$ the formula sums certificate probabilities for one
side; overlapping certificates need not give disjoint events.

Source: Frieze and Karoński,
[§6.1, proof of Theorem 6.1, p. 99](https://www.math.cmu.edu/~af1p/Book.pdf#page=109). -/
@[expose] public def witnessTerm (n j : ℕ) (p : ℝ) : ℝ :=
  n.choose (j + 1) * (n.choose j : ℝ) * (((j + 1) * j).choose (2 * j) : ℝ) *
    p ^ (2 * j) * (1 - p) ^ ((j + 1) * (n - j))

private lemma union_bound {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset β) (A : β → Set α) (c : ℝ) (h : ∀ i ∈ s, μ.real (A i) ≤ c) :
    μ.real (⋃ i ∈ s, A i) ≤ (s.card : ℝ) * c := by
  exact (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

/-- **Finite probability of a matching obstruction without an isolated vertex.** In
$G(n,n,p)$, the probability that every vertex has a neighbor but no perfect matching
exists is at most twice the sum of `witnessTerm` over $1\le j\le\lfloor(n-1)/2\rfloor$.
The two orientations are counted separately; the bound does not assume independence
of different witnesses. It includes both endpoints $p=0,1$.

Source: Frieze and Karoński,
[§6.1, proof of Theorem 6.1, pp. 98–99](https://www.math.cmu.edu/~af1p/Book.pdf#page=108);
the odd-order upper endpoint is derived here. -/
public theorem finite_bound (p : I) :
    (randomSubsetLaw (fun _ : Fin n × Fin n ↦ p)).real {ω | NoIsolate ω ∧ ¬ HasMatching ω} ≤
      2 * ∑ j ∈ Icc 1 ((n - 1) / 2), witnessTerm n j p := by
  classical
  let μ := randomSubsetLaw (fun _ : E ↦ p)
  let sets (j : ℕ) := (univ : Finset V).powersetCard j
  let block (b : Bool) (j : ℕ) := ⋃ s ∈ sets (j + 1), ⋃ t ∈ sets j,
    ⋃ d ∈ (rect b s t).powersetCard (2 * j), cylinder b s t d
  let J := Icc 1 ((n - 1) / 2)
  have hsub : {ω : Graph | NoIsolate ω ∧ ¬ HasMatching ω} ⊆
      ⋃ b ∈ (univ : Finset Bool), ⋃ j ∈ J, block b j := by
    rintro ω ⟨hi, hn⟩; obtain ⟨b, j, hj, s, hs, t, ht, d, hd, he⟩ := certificate hi hn
    exact Set.mem_biUnion (mem_univ b) (Set.mem_biUnion hj
      (Set.mem_biUnion hs (Set.mem_biUnion ht (Set.mem_biUnion hd he))))
  have per (b : Bool) (j : ℕ) : μ.real (block b j) ≤ witnessTerm n j p := by
    let a := (p : ℝ) ^ (2 * j) * (1 - p) ^ ((j + 1) * (n - j))
    let c := (((j + 1) * j).choose (2 * j) : ℝ) * a
    have inside (s t : Finset V) (hs : s ∈ sets (j + 1)) (ht : t ∈ sets j) :
        μ.real (⋃ d ∈ (rect b s t).powersetCard (2 * j), cylinder b s t d) ≤ c := by
      have sk := (mem_powersetCard.mp hs).2; have tk := (mem_powersetCard.mp ht).2
      apply (union_bound μ _ _ a _).trans_eq
      · simp [c, card_powersetCard, rect_card, sk, tk]
      · intro d hd
        rw [cylinder_mass p b s t (mem_powersetCard.mp hd).1,
          (mem_powersetCard.mp hd).2, sk, tk]
    have one (s : Finset V) (hs : s ∈ sets (j + 1)) := union_bound μ (sets j) _ c (inside s · hs ·)
    exact (union_bound μ (sets (j + 1)) _ _ one).trans_eq
      (by simp [sets, c, a, witnessTerm, mul_assoc])
  apply (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
  have outer := union_bound μ (univ : Finset Bool) (fun b ↦ ⋃ j ∈ J, block b j)
    (∑ j ∈ J, witnessTerm n j p)
    (fun b _ ↦ (measureReal_biUnion_finset_le J (block b)).trans
      (sum_le_sum (fun j _ ↦ per b j)))
  simpa using outer

private lemma choose_bound {a b : ℕ} (h : b ≤ a) : (a.choose b : ℝ) ≤ (Real.exp 1 / b * a) ^ b :=
  (single_le_sum (f := fun i ↦ (a.choose i : ℝ)) (fun _ _ ↦ by positivity)
    (self_mem_range_succ b)).trans (Real.sum_choose_le_exp_pow h)

-- Separate the vertex choices and edge choices. The powers of j cancel.
private lemma ways {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (p : I) :
    (n.choose (j + 1) : ℝ) * (n.choose j : ℝ) * (((j + 1) * j).choose (2 * j) : ℝ) *
      (p : ℝ) ^ (2 * j) ≤
    n * ((Real.exp 1) ^ 2 * (n * p)) ^ (2 * j) := by
  let e := Real.exp 1; have ep : 0 ≤ e := (Real.exp_pos _).le
  have jp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have h1 : (n.choose (j + 1) : ℝ) ≤ n * (n.choose j : ℝ) := by
    exact_mod_cast (calc
      n.choose (j + 1) ≤ n.choose (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = n.choose j * (n - j) := Nat.choose_succ_right_eq _ _
      _ ≤ n * (n.choose j) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have jo : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 := choose_bound hjn
  have hj2 : 2 * j ≤ (j + 1) * j := Nat.mul_le_mul_right j (by omega)
  have h3 : (((j + 1) * j).choose (2 * j) : ℝ) ≤ (e * j) ^ (2 * j) := by
    apply (choose_bound hj2).trans; apply pow_le_pow_left₀ (by positivity)
    push_cast; calc e / (2 * j) * ((j + 1) * j) = e * ((j + 1) / 2) := by field_simp
                    _ ≤ e * j := mul_le_mul_of_nonneg_left (by linarith only [jo]) ep
  have pp := p.2.1
  calc
    _ ≤ ((n : ℝ) * (e / j * n) ^ j) * (e / j * n) ^ j * (e * j) ^ (2 * j) * (p : ℝ) ^ (2 * j) := by
      gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = n * (((e / j * n) * (e * j)) * (p : ℝ)) ^ (2 * j) := by
      rw [mul_pow, mul_pow, show 2 * j = j + j by omega, pow_add]; ring
    _ = _ := by have eq : (e / j * n) * (e * j) = e ^ 2 * n := by field_simp
                rw [eq, mul_assoc]

private noncomputable def ratio (x : ℝ) := ((Real.exp 1) ^ 2 * x) ^ 2 * Real.exp (-(1 / 3) * x)

-- The forbidden area is n + j (n - j - 1). Keep the first n intact.
private lemma absent_bound {n j : ℕ} (hj : j ∈ Icc 1 ((n - 1) / 2)) (p : I) :
    (1 - (p : ℝ)) ^ ((j + 1) * (n - j)) ≤
      Real.exp (-(n * p)) * Real.exp (-(1 / 3) * (n * p)) ^ j := by
  obtain ⟨jlo, jhi⟩ := mem_Icc.mp hj
  have jn : j ≤ n := by omega
  have third : (n : ℝ) / 3 ≤ (n : ℝ) - j - 1 := by
    have z : (n : ℝ) ≤ 3 * ((n - j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3 * (n - j - 1) by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub jn, Nat.cast_one] at z; linarith only [z]
  calc
    _ ≤ Real.exp (-(p : ℝ)) ^ ((j + 1) * (n - j)) :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast [Nat.cast_sub jn]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left third (Nat.cast_nonneg j)) p.2.1]

private lemma envelope {n j : ℕ} (hj : j ∈ Icc 1 ((n - 1) / 2)) (p : I) :
    witnessTerm n j p ≤ (n * Real.exp (-(n * p))) * ratio (n * p) ^ j := by
  have m := mem_Icc.mp hj
  have hpos : 0 ≤ ((Real.exp 1) ^ 2 * (n * (p : ℝ))) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) p.2.1)
  apply (mul_le_mul (ways m.1 (by omega : j ≤ n) p) (absent_bound hj p)
    (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpos _))).trans_eq
  simp only [ratio, mul_pow, ← pow_mul]; ring

/-- **Geometric upper bound for all nontrivial witnesses.** Set $x=np$ and
$r=(e^2 x)^2 e^{-x/3}$. Whenever $r<1$, the total probability of a Hall obstruction
without isolated vertices is at most $2ne^{-x}r/(1-r)$. One full block of $n$ absent
edges offsets the choice of a vertex; the other $j$ blocks have at least $n/3$ edges
each. Thus this estimate can be used throughout the critical window without a cutoff
between small and large witness sizes.

Source: derived here from the witness count in Frieze and Karoński,
[§6.1, proof of Theorem 6.1, p. 99](https://www.math.cmu.edu/~af1p/Book.pdf#page=109). -/
public theorem geometric_bound (p : I) :
    let x := (n : ℝ) * p
    let r := ((Real.exp 1) ^ 2 * x) ^ 2 * Real.exp (-(1 / 3) * x)
    r < 1 → (randomSubsetLaw (fun _ : E ↦ p)).real {ω | NoIsolate ω ∧ ¬ HasMatching ω} ≤
      2 * (n * Real.exp (-x)) * (r / (1 - r)) := by
  intro x r hr
  let J := Icc 1 ((n - 1) / 2)
  have rpos : 0 ≤ r := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have eq : J = Ico 1 (((n - 1) / 2) + 1) := by ext; simp [J]
  have g : ∑ j ∈ J, r ^ j ≤ r / (1 - r) := by
    rw [eq]; simpa only [pow_one] using
      geom_sum_Ico_le_of_lt_one (m := 1) (n := ((n - 1) / 2) + 1) rpos hr
  apply (finite_bound p).trans
  calc _ ≤ 2 * ∑ j ∈ J, (n * Real.exp (-x)) * r ^ j := by gcongr with j hj; exact envelope hj p
       _ = 2 * (n * Real.exp (-x)) * ∑ j ∈ J, r ^ j := by rw [← mul_sum]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)

/-- **Critical-window matching gap.** If $np_n-\log n\to c$ for any real $c$, then
the probability of no isolated vertex minus the probability of a perfect matching tends
to zero. No value of either probability is assumed. In particular this compares the
two events in the same bipartite model, not with the connectivity of $G(n,p)$.

Source: Frieze and Karoński,
[§6.1, Theorem 6.1 and proof, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108).
The source states its finite-offset case for $c>0$. The uniform geometric bound proved
here gives the gap for any sequence with a finite real limiting offset, including $c\le0$. -/
public theorem critical_gap (c : ℝ) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ let μ := randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)
      μ.real {ω | NoIsolate ω} - μ.real {ω | HasMatching ω}) atTop (𝓝 0) := by
  let x (n : ℕ) := n * (p n : ℝ)
  have hx : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr; intro A
    filter_upwards [hp.eventually (lt_mem_nhds (show c - 1 < c by linarith)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (A - c + 1)] with n h1 h2
    change c - 1 < x n - Real.log n at h1; change A - c + 1 ≤ Real.log n at h2; linarith
  have rlim : Tendsto (fun n ↦ ratio (x n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 3) (by norm_num)).comp hx
    simpa only [ratio, mul_pow, Real.rpow_two, mul_assoc, Function.comp_def, mul_zero] using
      h.const_mul (((Real.exp 1) ^ 2) ^ 2)
  have flim : Tendsto (fun n : ℕ ↦ n * Real.exp (-(x n))) atTop (𝓝 (Real.exp (-c))) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hp.neg).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change Real.exp (-(x n - Real.log n)) = _
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn)]
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub rlim
  have e := (flim.const_mul 2).mul (rlim.div den (by norm_num))
  simp only [sub_zero, zero_div, mul_zero] at e
  apply squeeze_zero' _ _ e
  · exact .of_forall fun n ↦ sub_nonneg.mpr (measureReal_mono (fun _ ↦ matching_noIso))
  · filter_upwards [rlim.eventually (gt_mem_nhds zero_lt_one)] with n hr
    let μ := randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)
    have bound := geometric_bound (n := n) (p n) hr
    change μ.real ({ω | NoIsolate ω} \ {ω | HasMatching ω}) ≤ _ at bound
    rw [measureReal_sdiff (fun _ ↦ matching_noIso) (Set.toFinite _).measurableSet] at bound
    exact bound

end MathlibExt.Combinatorics.BipartiteMatching
