/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-disjoint quadrilaterals in dense graphs (Erdős Problem 577)

If `G` is a graph with `4k` vertices and minimum degree at least `2k`, then `G` contains `k`
vertex-disjoint `4`-cycles.

## Main results

In the namespace `MathlibExt.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577Wanted`:

* `disjointQuadrilateralsMinDegree`: the statement above.
* `disjointQuadrilateralsMinDegree_holds`: its proof.

## Proof

We show by strong induction on `|U|` that a finite vertex set `U` splits into `4`-cycles when `4`
divides `|U|` and every vertex of `U` has at least `|U| / 2` neighbours in `U`. Deleting edges, we
may assume that some edge inside `U` has both endpoints of degree exactly `|U| / 2` in `U`. Among
the splits of `U` into nonempty parts `A` and `B`, choose one maximising
`|A| |B| - (|B| mod 2) - 2 e(A, B)`, where `e(A, B)` counts the edges between the parts. The tight
edge shows that the maximum is at least the value `0` of the splits with an empty part, and moving
one vertex shows that every vertex has at least half of its own part as neighbours.

* If `4` divides `|A|`, then both parts split into `4`-cycles by induction.
* If `|A|` is `3` and `|B|` is `1` modulo `4`, then a `4`-cycle with three vertices in `A` and one
  in `B` leaves two smaller sets that split by induction, or a complete graph on four vertices of
  least possible degree in `A` can move to `B`, which gives a maximal split with smaller `A`, or
  counting neighbours gives a contradiction.
* If `|A|` and `|B|` are `2` modulo `4`, then a `4`-cycle with two vertices in each part leaves two
  smaller sets that split by induction, or two adjacent vertices of least possible degree in one
  part can move to the other part, which gives the first case, or counting neighbours gives a
  contradiction.

Source: T. F. Bloom, Erdős Problems, Problem #577, https://www.erdosproblems.com/577 (status
PROVED). UnsolvedMath record UM-30006936 (`EP-577`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Resolution: H. Wang, Proof of the Erdős-Faudree conjecture on quadrilaterals, Graphs Combin. (2010),
833-877. The proof here is the argument described above, not a formalization of that paper.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577Wanted

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U A B S T : Finset V}

open scoped Classical in
/-- The neighbours of `v` that lie in the finite set `S`. -/
private noncomputable def nb (G : SimpleGraph V) (v : V) (S : Finset V) : Finset V :=
  S.filter fun w => G.Adj v w

/-- The number of neighbours of `v` that lie in the finite set `S`. -/
private noncomputable def nd (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ :=
  (nb G v S).card

omit [DecidableEq V] in
private lemma mem_nb {v w : V} : w ∈ nb G v S ↔ w ∈ S ∧ G.Adj v w := by
  simp [nb]

omit [DecidableEq V] in
private lemma nb_subset (v : V) : nb G v S ⊆ S := fun _ hw => (mem_nb.1 hw).1

omit [DecidableEq V] in
private lemma nd_eq_sum (v : V) (S : Finset V) [DecidablePred (G.Adj v)] :
    nd G v S = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [nd, nb, Finset.card_filter]
  exact Finset.sum_congr rfl fun w _ => by congr

private lemma nd_insert_of_adj {v x : V} (hx : x ∉ S) (h : G.Adj v x) :
    nd G v (insert x S) = nd G v S + 1 := by
  classical
  simp [nd_eq_sum, Finset.sum_insert hx, h, add_comm]

private lemma nd_insert_of_not_adj {v x : V} (hx : x ∉ S) (h : ¬ G.Adj v x) :
    nd G v (insert x S) = nd G v S := by
  classical
  simp [nd_eq_sum, Finset.sum_insert hx, h]

private lemma nd_erase_of_adj {v x : V} (hx : x ∈ S) (h : G.Adj v x) :
    nd G v (S.erase x) + 1 = nd G v S := by
  rw [← nd_insert_of_adj (Finset.notMem_erase x S) h, Finset.insert_erase hx]

private lemma nd_erase_of_not_adj {v x : V} (hx : x ∈ S) (h : ¬ G.Adj v x) :
    nd G v (S.erase x) = nd G v S := by
  rw [← nd_insert_of_not_adj (Finset.notMem_erase x S) h, Finset.insert_erase hx]

private lemma nd_le_erase {v x : V} (hx : x ∈ S) : nd G v S ≤ nd G v (S.erase x) + 1 := by
  by_cases h : G.Adj v x
  · exact (nd_erase_of_adj hx h).ge
  · rw [nd_erase_of_not_adj hx h]
    omega

private lemma nd_union (v : V) (h : Disjoint A B) :
    nd G v (A ∪ B) = nd G v A + nd G v B := by
  classical
  simp [nd_eq_sum, Finset.sum_union h]

omit [DecidableEq V] in
private lemma nd_lt {v : V} (hv : v ∈ S) : nd G v S + 1 ≤ S.card := by
  classical
  have h : nb G v S ⊆ S.erase v := fun w hw =>
    Finset.mem_erase.2 ⟨(mem_nb.1 hw).2.ne', (mem_nb.1 hw).1⟩
  have h2 := Finset.card_le_card h
  rw [Finset.card_erase_of_mem hv] at h2
  have h3 : 0 < S.card := Finset.card_pos.2 ⟨v, hv⟩
  unfold nd
  omega

omit [DecidableEq V] in
private lemma exists_nb {v : V} (h : 0 < nd G v S) : ∃ w ∈ S, G.Adj v w := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h
  exact ⟨w, mem_nb.1 hw⟩

omit [DecidableEq V] in
private lemma exists_common {X Y : Finset V} (hX : X ⊆ S) (hY : Y ⊆ S)
    (h : S.card < X.card + Y.card) : ∃ w, w ∈ X ∧ w ∈ Y := by
  classical
  obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hX hY h
  exact ⟨w, Finset.mem_inter.1 hw⟩

/-- `Tiled G S`: the finite set `S` splits into vertex sets of `4`-cycles of `G`. -/
private inductive Tiled (G : SimpleGraph V) : Finset V → Prop
  | empty : Tiled G ∅
  | step {S : Finset V} {a b c d : V} (hS : Tiled G S) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d)
      (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S) :
      Tiled G (insert a (insert b (insert c (insert d S))))

private lemma Tiled.union (hS : Tiled G S) (hT : Tiled G T) (h : Disjoint S T) :
    Tiled G (S ∪ T) := by
  induction hS with
  | empty => simpa using hT
  | @step S a b c d hS hab hbc hcd hda hac hbd ha hb hc hd ih =>
    simp only [Finset.disjoint_insert_left] at h
    obtain ⟨ha', hb', hc', hd', h'⟩ := h
    simp only [Finset.insert_union]
    exact Tiled.step (ih h') hab hbc hcd hda hac hbd (by simp [ha, ha']) (by simp [hb, hb'])
      (by simp [hc, hc']) (by simp [hd, hd'])

private lemma Tiled.mono {H : SimpleGraph V} (hHG : H ≤ G) (hS : Tiled H S) : Tiled G S := by
  induction hS with
  | empty => exact Tiled.empty
  | step hS hab hbc hcd hda hac hbd ha hb hc hd ih =>
    exact Tiled.step ih (hHG hab) (hHG hbc) (hHG hcd) (hHG hda) hac hbd ha hb hc hd

/-- A `4`-cycle on `{p, p', x, x'}` with `p, p' ∈ A` and `x, x' ∈ B`, in the cyclic order
`p, p', x, x'`, together with tilings of the rest of `A` and of the rest of `B`. -/
private lemma tiled_of_formI (hd : Disjoint A B) {p p' x x' : V} (hp : p ∈ A) (hp' : p' ∈ A)
    (hx : x ∈ B) (hx' : x' ∈ B) (hA : Tiled G ((A.erase p).erase p'))
    (hB : Tiled G ((B.erase x).erase x')) (h1 : G.Adj p p') (h2 : G.Adj p' x)
    (h3 : G.Adj x x') (h4 : G.Adj x' p) : Tiled G (A ∪ B) := by
  have hAB : ∀ v ∈ A, v ∉ B := fun v hv hv' => Finset.disjoint_left.1 hd hv hv'
  have hBA : ∀ v ∈ B, v ∉ A := fun v hv hv' => Finset.disjoint_left.1 hd hv' hv
  have hU := hA.union hB (hd.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have h := Tiled.step hU h1 h2 h3 h4 (fun h => hAB p hp (h ▸ hx)) (fun h => hAB p' hp' (h ▸ hx'))
    (by simp [hAB p hp]) (by simp [hAB p' hp']) (by simp [hBA x hx]) (by simp [hBA x' hx'])
  convert h using 1
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases e1 : v = p
  · simp [e1, hp]
  by_cases e2 : v = p'
  · simp [e2, hp']
  by_cases e3 : v = x
  · simp [e3, hx]
  by_cases e4 : v = x'
  · simp [e4, hx']
  simp [e1, e2, e3, e4]

/-- A `4`-cycle on `{p, p', x, x'}` with `p, p' ∈ A` and `x, x' ∈ B`, in the cyclic order
`p, x, p', x'`, together with tilings of the rest of `A` and of the rest of `B`. -/
private lemma tiled_of_formII (hd : Disjoint A B) {p p' x x' : V} (hp : p ∈ A) (hp' : p' ∈ A)
    (hx : x ∈ B) (hx' : x' ∈ B) (hA : Tiled G ((A.erase p).erase p'))
    (hB : Tiled G ((B.erase x).erase x')) (hpp : p ≠ p') (hxx : x ≠ x') (h1 : G.Adj p x)
    (h2 : G.Adj p' x) (h3 : G.Adj p' x') (h4 : G.Adj p x') : Tiled G (A ∪ B) := by
  have hAB : ∀ v ∈ A, v ∉ B := fun v hv hv' => Finset.disjoint_left.1 hd hv hv'
  have hBA : ∀ v ∈ B, v ∉ A := fun v hv hv' => Finset.disjoint_left.1 hd hv' hv
  have hU := hA.union hB (hd.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have h := Tiled.step hU h1 h2.symm h3 h4.symm hpp hxx
    (by simp [hAB p hp]) (by simp [hBA x hx]) (by simp [hAB p' hp']) (by simp [hBA x' hx'])
  convert h using 1
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases e1 : v = p
  · simp [e1, hp]
  by_cases e2 : v = p'
  · simp [e2, hp']
  by_cases e3 : v = x
  · simp [e3, hx]
  by_cases e4 : v = x'
  · simp [e4, hx']
  simp [e1, e2, e3, e4]

/-- A `4`-cycle `y, p, w, q` with `y ∈ B` and `p, w, q ∈ A`, together with tilings of the rest
of `A` and of the rest of `B`. -/
private lemma tiled_of_three_one (hd : Disjoint A B) {y p w q : V} (hy : y ∈ B) (hp : p ∈ A)
    (hw : w ∈ A) (hq : q ∈ A) (hA : Tiled G (((A.erase p).erase w).erase q))
    (hB : Tiled G (B.erase y)) (h1 : G.Adj y p) (h2 : G.Adj p w) (h3 : G.Adj w q)
    (h4 : G.Adj q y) (hpq : p ≠ q) : Tiled G (A ∪ B) := by
  have hAB : ∀ v ∈ A, v ∉ B := fun v hv hv' => Finset.disjoint_left.1 hd hv hv'
  have hBA : ∀ v ∈ B, v ∉ A := fun v hv hv' => Finset.disjoint_left.1 hd hv' hv
  have hU := hA.union hB (hd.mono ((Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) (Finset.erase_subset _ _))
  have h := Tiled.step hU h1 h2 h3 h4 (fun h => hBA y hy (h ▸ hw)) hpq
    (by simp [hBA y hy]) (by simp [hAB p hp]) (by simp [hAB w hw]) (by simp [hAB q hq])
  convert h using 1
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases e1 : v = p
  · simp [e1, hp]
  by_cases e2 : v = w
  · simp [e2, hw]
  by_cases e3 : v = q
  · simp [e3, hq]
  by_cases e4 : v = y
  · simp [e4, hy]
  simp [e1, e2, e3, e4]

/-- The number of edges between `A` and `B`. -/
private noncomputable def cut (G : SimpleGraph V) (A B : Finset V) : ℕ := ∑ p ∈ A, nd G p B

omit [DecidableEq V] in
private lemma cut_comm (A B : Finset V) : cut G A B = cut G B A := by
  classical
  simp only [cut, nd_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by simp [G.adj_comm]

private lemma cut_move {x : V} (hx : x ∈ A) (hxB : x ∉ B) :
    cut G (A.erase x) (insert x B) + nd G x B = cut G A B + nd G x A := by
  classical
  have h1 : cut G A B = nd G x B + ∑ p ∈ A.erase x, nd G p B :=
    (Finset.add_sum_erase A _ hx).symm
  have h2 : cut G (A.erase x) (insert x B)
      = ∑ p ∈ A.erase x, nd G p B + ∑ p ∈ A.erase x, if G.Adj x p then 1 else 0 := by
    rw [cut, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : G.Adj p x
    · rw [nd_insert_of_adj hxB h, ite_eq_left h.symm]
    · rw [nd_insert_of_not_adj hxB h, ite_eq_right fun h' => h h'.symm]
      rfl
  have h3 : nd G x A = ∑ p ∈ A.erase x, if G.Adj x p then 1 else 0 := by
    rw [← nd_eq_sum, nd_erase_of_not_adj hx (G.loopless.irrefl x)]
  omega

/-- The potential of a split of a vertex set into `A` and `B`: the product of the orders of the
parts, minus one if `B` has odd order, minus twice the number of crossing edges. -/
private noncomputable def pot (G : SimpleGraph V) (A B : Finset V) : ℤ :=
  (A.card : ℤ) * B.card - ((B.card % 2 : ℕ) : ℤ) - 2 * cut G A B

private lemma pot_move {x : V} (hx : x ∈ A) (hxB : x ∉ B) :
    pot G (A.erase x) (insert x B) = pot G A B + A.card - B.card - 1
      - (((B.card + 1) % 2 : ℕ) : ℤ) + ((B.card % 2 : ℕ) : ℤ) - 2 * nd G x A + 2 * nd G x B := by
  have h1 := cut_move (G := G) hx hxB
  have h2 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
  have h3 : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
  unfold pot
  rw [h3]
  have h1' : (cut G (A.erase x) (insert x B) : ℤ) = cut G A B + nd G x A - nd G x B := by omega
  have h2' : ((A.erase x).card : ℤ) = A.card - 1 := by omega
  rw [h1', h2']
  push_cast
  ring

/-- A split of `U` into two nonempty parts that maximises the potential among all splits. -/
private structure MaxSplit (G : SimpleGraph V) (U A B : Finset V) : Prop where
  disj : Disjoint A B
  union : A ∪ B = U
  neA : A.Nonempty
  neB : B.Nonempty
  max : ∀ A' B' : Finset V, Disjoint A' B' → A' ∪ B' = U → pot G A' B' ≤ pot G A B

private lemma MaxSplit.card (h : MaxSplit G U A B) : A.card + B.card = U.card := by
  rw [← h.union, Finset.card_union_of_disjoint h.disj]

private lemma MaxSplit.nd_add (h : MaxSplit G U A B) (v : V) :
    nd G v A + nd G v B = nd G v U := by
  rw [← h.union, nd_union v h.disj]

omit [DecidableEq V] in
private lemma pot_comm (h : (A.card + B.card) % 2 = 0) : pot G A B = pot G B A := by
  have : A.card % 2 = B.card % 2 := by omega
  unfold pot
  rw [cut_comm, this]
  ring

private lemma MaxSplit.symm (h : MaxSplit G U A B) (hU : U.card % 4 = 0) :
    MaxSplit G U B A := by
  have hc := h.card
  refine ⟨h.disj.symm, by rw [Finset.union_comm, h.union], h.neB, h.neA, fun A' B' h1 h2 => ?_⟩
  have h3 : A'.card + B'.card = U.card := by rw [← h2, Finset.card_union_of_disjoint h1]
  rw [pot_comm (by omega : (B.card + A.card) % 2 = 0)]
  exact h.max A' B' h1 h2

/-- Moving `x` from `A` to `B` gives another split. -/
private lemma split_move {x : V} (hd : Disjoint A B) (hu : A ∪ B = U) (hx : x ∈ A) :
    x ∉ B ∧ Disjoint (A.erase x) (insert x B) ∧ A.erase x ∪ insert x B = U := by
  have hxB : x ∉ B := Finset.disjoint_left.1 hd hx
  refine ⟨hxB, ?_, ?_⟩
  · rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase x A, hd.mono_left (Finset.erase_subset _ _)⟩
  · rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase hx, hu]

private lemma MaxSplit.of_le {A' B' : Finset V} (h : MaxSplit G U A B) (hd : Disjoint A' B')
    (hu : A' ∪ B' = U) (hA : A'.Nonempty) (hB : B'.Nonempty) (hp : pot G A B ≤ pot G A' B') :
    MaxSplit G U A' B' :=
  ⟨hd, hu, hA, hB, fun A'' B'' h1 h2 => (h.max A'' B'' h1 h2).trans hp⟩

/-- In a maximal split, each vertex has at least half of its part as neighbours. -/
private lemma MaxSplit.deg (h : MaxSplit G U A B) (hU : U.card % 4 = 0)
    (hdeg : ∀ v ∈ U, U.card ≤ 2 * nd G v U) {x : V} (hx : x ∈ A) : A.card ≤ 2 * nd G x A := by
  obtain ⟨h1, h2, h3⟩ := split_move h.disj h.union hx
  have h4 := h.max _ _ h2 h3
  rw [pot_move hx h1] at h4
  have h5 := hdeg x (h.union ▸ Finset.mem_union_left _ hx)
  have h6 := h.nd_add x
  have h7 := h.card
  omega

/-- A minimal counterexample: `U` satisfies the degree condition, every smaller set satisfying it
is tiled, and `U` is not. -/
private structure Counterexample (G : SimpleGraph V) (U : Finset V) : Prop where
  card4 : U.card % 4 = 0
  deg : ∀ v ∈ U, U.card ≤ 2 * nd G v U
  small : ∀ S : Finset V, S.card < U.card → S.card % 4 = 0 →
    (∀ v ∈ S, S.card ≤ 2 * nd G v S) → Tiled G S
  notTiled : ¬ Tiled G U

omit [DecidableEq V] in
private lemma card_two {X Y : Finset V} (hX : X ⊆ S) (hY : Y ⊆ S)
    (h : ∀ x, x ∈ X → x ∈ Y → False) : X.card + Y.card ≤ S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hy => h x hx hy)]
  exact Finset.card_le_card (Finset.union_subset hX hY)

omit [DecidableEq V] in
private lemma card_three {X Y Z : Finset V} (hX : X ⊆ S) (hY : Y ⊆ S) (hZ : Z ⊆ S)
    (h1 : ∀ x, x ∈ X → x ∈ Y → False) (h2 : ∀ x, x ∈ X → x ∈ Z → False)
    (h3 : ∀ x, x ∈ Y → x ∈ Z → False) : X.card + Y.card + Z.card ≤ S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hy => h1 x hx hy)]
  refine card_two (Finset.union_subset hX hY) hZ fun x hx hz => ?_
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h2 x hx hz
  · exact h3 x hx hz

private lemma card_three_inter {X Y Z : Finset V} (hX : X ⊆ S) (hY : Y ⊆ S) (hZ : Z ⊆ S)
    (h1 : (X ∩ Y).card ≤ 1) (h2 : (X ∩ Z).card ≤ 1) (h3 : (Y ∩ Z).card ≤ 1) :
    X.card + Y.card + Z.card ≤ S.card + 3 := by
  have h4 := Finset.card_union_add_card_inter X Y
  have h5 := Finset.card_union_add_card_inter (X ∪ Y) Z
  have h6 : ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have h7 := Finset.card_le_card (Finset.union_subset (Finset.union_subset hX hY) hZ)
  omega

omit [DecidableEq V] in
private lemma card_mul_le {W T : Finset V} {f : V → Finset V} {n : ℕ} (hf : ∀ w ∈ W, f w ⊆ T)
    (hn : ∀ w ∈ W, n ≤ (f w).card)
    (hd : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ x, x ∈ f w → x ∈ f w' → False) :
    W.card * n ≤ T.card := by
  classical
  have h1 : (W.biUnion f).card = ∑ w ∈ W, (f w).card := by
    refine Finset.card_biUnion ?_
    intro w hw w' hw' hne
    exact Finset.disjoint_left.2 fun x hx hx' => hd w hw w' hw' hne x hx hx'
  have h2 : W.card • n ≤ ∑ w ∈ W, (f w).card := Finset.card_nsmul_le_sum _ _ _ hn
  have h3 := Finset.card_le_card (Finset.biUnion_subset.2 hf)
  rw [smul_eq_mul] at h2
  omega

omit [DecidableEq V] in
private lemma adj_of_card {v : V} (hv : v ∈ S) (h : S.card ≤ nd G v S + 1) {w : V} (hw : w ∈ S)
    (hne : w ≠ v) : G.Adj v w := by
  classical
  have h1 : nb G v S ⊆ S.erase v := fun w hw =>
    Finset.mem_erase.2 ⟨(mem_nb.1 hw).2.ne', (mem_nb.1 hw).1⟩
  have h2 : nb G v S = S.erase v := by
    refine Finset.eq_of_subset_of_card_le h1 ?_
    rw [Finset.card_erase_of_mem hv]
    unfold nd at h
    omega
  exact (mem_nb.1 (h2 ▸ Finset.mem_erase.2 ⟨hne, hw⟩)).2

private lemma Counterexample.degA (c : Counterexample G U) (h : MaxSplit G U A B) {v : V}
    (hv : v ∈ A) : A.card ≤ 2 * nd G v A ∧ A.card + B.card ≤ 2 * (nd G v A + nd G v B) ∧
      nd G v A + 1 ≤ A.card := by
  refine ⟨h.deg c.card4 c.deg hv, ?_, nd_lt hv⟩
  rw [h.card, h.nd_add]
  exact c.deg v (h.union ▸ Finset.mem_union_left _ hv)

private lemma Counterexample.degB (c : Counterexample G U) (h : MaxSplit G U A B) {v : V}
    (hv : v ∈ B) : B.card ≤ 2 * nd G v B ∧ A.card + B.card ≤ 2 * (nd G v A + nd G v B) ∧
      nd G v B + 1 ≤ B.card := by
  have := c.degA (h.symm c.card4) hv
  omega

/-- Both parts of a maximal split cannot have order divisible by four. -/
private lemma Counterexample.case_zero (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 0) : False := by
  have h1 := h.card
  have h2 := c.card4
  have h3 := h.neA.card_pos
  have h4 := h.neB.card_pos
  refine c.notTiled (h.union ▸ Tiled.union (c.small A (by omega) hA fun v hv => (c.degA h hv).1)
    (c.small B (by omega) (by omega) fun v hv => (c.degB h hv).1) h.disj)

/-- The odd case: the parts of a maximal split cannot have orders `3` and `1` modulo four. -/
private lemma Counterexample.case_one (c : Counterexample G U) (n : ℕ) :
    ∀ A B : Finset V, A.card = n → MaxSplit G U A B → B.card % 4 = 1 → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn h hB
  have hcard := h.card
  have h4 := c.card4
  have hA3 : A.card % 4 = 3 := by omega
  have dA : ∀ p ∈ A, A.card + 1 ≤ 2 * nd G p A := fun p hp => by
    have := (c.degA h hp).1
    omega
  have dB : ∀ y ∈ B, B.card + 1 ≤ 2 * nd G y B := fun y hy => by
    have := (c.degB h hy).1
    omega
  have hB5 : 5 ≤ B.card := by
    obtain ⟨y, hy⟩ := h.neB
    have h1 := dB y hy
    have h2 := (c.degB h hy).2.2
    omega
  have hB1 : ∀ y ∈ B, Tiled G (B.erase y) := by
    intro y hy
    have h1 := Finset.card_erase_add_one hy
    refine c.small _ (by omega) (by omega) fun v hv => ?_
    have h2 := dB v (Finset.mem_of_mem_erase hv)
    have h3 := nd_le_erase (G := G) (v := v) hy
    omega
  have hw : ∀ y ∈ B, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → G.Adj y p → G.Adj y q → ∀ w ∈ A, G.Adj p w →
      G.Adj w q → ∃ z ∈ A, 2 * nd G z A = A.card + 1 ∧ G.Adj z p ∧ G.Adj z w ∧ G.Adj z q := by
    intro y hy p hp q hq hpq hyp hyq w hw hpw hwq
    by_contra hcon
    push Not at hcon
    have hw' : w ∈ A.erase p := Finset.mem_erase.2 ⟨hpw.ne', hw⟩
    have hq' : q ∈ (A.erase p).erase w :=
      Finset.mem_erase.2 ⟨hwq.ne', Finset.mem_erase.2 ⟨hpq.symm, hq⟩⟩
    have e1 := Finset.card_erase_add_one hp
    have e2 := Finset.card_erase_add_one hw'
    have e3 := Finset.card_erase_add_one hq'
    refine c.notTiled (h.union ▸ tiled_of_three_one h.disj hy hp hw hq
      (c.small _ (by omega) (by omega) fun z hz => ?_) (hB1 y hy) hyp hpw hwq hyq.symm hpq)
    have hzA : z ∈ A :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    have f0 := dA z hzA
    have f1 := nd_le_erase (G := G) (v := z) hp
    have f2 := nd_le_erase (G := G) (v := z) hw'
    have f3 := nd_le_erase (G := G) (v := z) hq'
    by_cases hz1 : 2 * nd G z A = A.card + 1
    · by_cases g1 : G.Adj z p
      · by_cases g2 : G.Adj z w
        · have := nd_erase_of_not_adj hq' (hcon z hzA hz1 g1 g2)
          omega
        · have := nd_erase_of_not_adj hw' g2
          omega
      · have := nd_erase_of_not_adj hp g1
        omega
    · omega
  have hR : ∀ y ∈ B, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → G.Adj y p → G.Adj y q →
      ∃ z ∈ A, ∃ z' ∈ A, 2 * nd G z A = A.card + 1 ∧ 2 * nd G z' A = A.card + 1 ∧
        G.Adj z z' ∧ G.Adj z p ∧ G.Adj z q ∧ G.Adj z' p ∧ G.Adj z' q := by
    intro y hy p hp q hq hpq hyp hyq
    obtain ⟨w, hwp, hwq⟩ := exists_common (nb_subset (G := G) (S := A) p) (nb_subset (G := G) q)
      (by have := dA p hp; have := dA q hq; unfold nd at *; omega)
    rw [mem_nb] at hwp hwq
    obtain ⟨z, hz, hz1, hzp, -, hzq⟩ := hw y hy p hp q hq hpq hyp hyq w hwp.1 hwp.2 hwq.2.symm
    obtain ⟨z', hz', hz1', hzp', hzz, hzq'⟩ := hw y hy p hp q hq hpq hyp hyq z hz hzp.symm hzq
    exact ⟨z, hz, z', hz', hz1, hz1', hzz.symm, hzp, hzq, hzp', hzq'⟩
  have hK4 : ∀ z₁ ∈ A, ∀ z₂ ∈ A, ∀ z₃ ∈ A, ∀ z₄ ∈ A, 2 * nd G z₁ A = A.card + 1 →
      2 * nd G z₂ A = A.card + 1 → 2 * nd G z₃ A = A.card + 1 → 2 * nd G z₄ A = A.card + 1 →
      G.Adj z₁ z₂ → G.Adj z₁ z₃ → G.Adj z₁ z₄ → G.Adj z₂ z₃ → G.Adj z₂ z₄ → G.Adj z₃ z₄ →
      False := by
    intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ l₁ l₂ l₃ l₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄
    obtain ⟨n₁, d₁, u₁⟩ := split_move h.disj h.union m₁
    have m₂' : z₂ ∈ A.erase z₁ := Finset.mem_erase.2 ⟨a₁₂.ne', m₂⟩
    obtain ⟨n₂, d₂, u₂⟩ := split_move d₁ u₁ m₂'
    have m₃₁ : z₃ ∈ A.erase z₁ := Finset.mem_erase.2 ⟨a₁₃.ne', m₃⟩
    have m₃' : z₃ ∈ (A.erase z₁).erase z₂ := Finset.mem_erase.2 ⟨a₂₃.ne', m₃₁⟩
    obtain ⟨n₃, d₃, u₃⟩ := split_move d₂ u₂ m₃'
    have m₄₁ : z₄ ∈ A.erase z₁ := Finset.mem_erase.2 ⟨a₁₄.ne', m₄⟩
    have m₄₂ : z₄ ∈ (A.erase z₁).erase z₂ := Finset.mem_erase.2 ⟨a₂₄.ne', m₄₁⟩
    have m₄' : z₄ ∈ ((A.erase z₁).erase z₂).erase z₃ := Finset.mem_erase.2 ⟨a₃₄.ne', m₄₂⟩
    obtain ⟨n₄, d₄, u₄⟩ := split_move d₃ u₃ m₄'
    have c₁ := Finset.card_erase_add_one m₁
    have c₂ := Finset.card_erase_add_one m₂'
    have c₃ := Finset.card_erase_add_one m₃'
    have c₄ := Finset.card_erase_add_one m₄'
    have b₁ := Finset.card_insert_of_notMem n₁
    have b₂ := Finset.card_insert_of_notMem n₂
    have b₃ := Finset.card_insert_of_notMem n₃
    have b₄ := Finset.card_insert_of_notMem n₄
    have p₁ := pot_move (G := G) m₁ n₁
    have p₂ := pot_move (G := G) m₂' n₂
    have p₃ := pot_move (G := G) m₃' n₃
    have p₄ := pot_move (G := G) m₄' n₄
    have r₁ := (c.degA h m₁).2.1
    have r₂ := (c.degA h m₂).2.1
    have r₃ := (c.degA h m₃).2.1
    have r₄ := (c.degA h m₄).2.1
    have s₂ := nd_erase_of_adj m₁ a₁₂.symm
    have t₂ := nd_insert_of_adj n₁ a₁₂.symm
    have s₃ := nd_erase_of_adj m₁ a₁₃.symm
    have t₃ := nd_insert_of_adj n₁ a₁₃.symm
    have s₃' := nd_erase_of_adj m₂' a₂₃.symm
    have t₃' := nd_insert_of_adj n₂ a₂₃.symm
    have s₄ := nd_erase_of_adj m₁ a₁₄.symm
    have t₄ := nd_insert_of_adj n₁ a₁₄.symm
    have s₄' := nd_erase_of_adj m₂' a₂₄.symm
    have t₄' := nd_insert_of_adj n₂ a₂₄.symm
    have s₄'' := nd_erase_of_adj m₃' a₃₄.symm
    have t₄'' := nd_insert_of_adj n₃ a₃₄.symm
    refine ih _ ?_ _ _ rfl (h.of_le d₄ u₄ (Finset.card_pos.1 ?_) (Finset.insert_nonempty _ _) ?_) ?_
    · omega
    · omega
    · omega
    · omega
  have hM2 : ∀ p ∈ A, ∀ q ∈ A, 2 * nd G p A = A.card + 1 → 2 * nd G q A = A.card + 1 →
      G.Adj p q → ∀ y ∈ B, G.Adj y p → G.Adj y q → False := by
    intro p hp q hq lp lq hpq y hy hyp hyq
    obtain ⟨z, hz, z', hz', l, l', hzz, h1, h2, h3, h5⟩ := hR y hy p hp q hq hpq.ne hyp hyq
    exact hK4 p hp q hq z hz z' hz' lp lq l l' hpq h1.symm h3.symm h2.symm h5.symm hzz
  have low : ∀ p ∈ A, 2 * nd G p A = A.card + 1 → B.card ≤ 2 * nd G p B + 1 := by
    intro p hp lp
    have := (c.degA h hp).2.1
    omega
  have hM1 : ∀ p ∈ A, 2 * nd G p A = A.card + 1 → ∀ r ∈ A, r ≠ p →
      ∀ y ∈ B, G.Adj y p → G.Adj y r → False := by
    intro p hp lp r hr hrp y hy hyp hyr
    obtain ⟨z, hz, z', hz', l, l', hzz, h1, h2, h3, h5⟩ := hR y hy p hp r hr hrp.symm hyp hyr
    have h6 := card_three (nb_subset (G := G) (S := B) p) (nb_subset (G := G) z)
      (nb_subset (G := G) z')
      (fun x hx hx' => hM2 p hp z hz lp l h1.symm x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
      (fun x hx hx' => hM2 p hp z' hz' lp l' h3.symm x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
      (fun x hx hx' => hM2 z hz z' hz' l l' hzz x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
    have g1 := low p hp lp
    have g2 := low z hz l
    have g3 := low z' hz' l'
    unfold nd at g1 g2 g3
    omega
  by_cases hE : ∃ p ∈ A, ∃ q ∈ A, 2 * nd G p A = A.card + 1 ∧ 2 * nd G q A = A.card + 1 ∧
      G.Adj p q
  · obtain ⟨p, hp, q, hq, lp, lq, hpq⟩ := hE
    have hq' : q ∈ A.erase p := Finset.mem_erase.2 ⟨hpq.ne', hq⟩
    have e1 := Finset.card_erase_add_one hp
    have e2 := Finset.card_erase_add_one hq'
    obtain ⟨r, hr⟩ : ((A.erase p).erase q).Nonempty := Finset.card_pos.1 (by omega)
    simp only [Finset.mem_erase] at hr
    obtain ⟨hrq, hrp, hrA⟩ := hr
    have h6 := card_three (nb_subset (G := G) (S := B) p) (nb_subset (G := G) q)
      (nb_subset (G := G) r)
      (fun x hx hx' => hM2 p hp q hq lp lq hpq x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
      (fun x hx hx' => hM1 p hp lp r hrA hrp x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
      (fun x hx hx' => hM1 q hq lq r hrA hrq x (mem_nb.1 hx).1 (mem_nb.1 hx).2.symm
        (mem_nb.1 hx').2.symm)
    have g1 := low p hp lp
    have g2 := low q hq lq
    have g3 := c.degA h hrA
    obtain ⟨y, hy, hpy⟩ := exists_nb (G := G) (v := p) (S := B) (by omega)
    have h7 : nb G y A ⊆ {p} := by
      intro x hx
      rw [mem_nb] at hx
      by_contra hne
      exact hM1 p hp lp x hx.1 (by simpa using hne) y hy hpy.symm hx.2
    have h8 := Finset.card_le_card h7
    rw [Finset.card_singleton] at h8
    have g4 := c.degB h hy
    unfold nd at *
    omega
  · have hno : ∀ y ∈ B, nd G y A ≤ 1 := by
      intro y hy
      refine Finset.card_le_one.2 fun p hp q hq => ?_
      rw [mem_nb] at hp hq
      by_contra hne
      obtain ⟨z, hz, z', hz', l, l', hzz, -⟩ := hR y hy p hp.1 q hq.1 hne hp.2 hq.2
      exact hE ⟨z, hz, z', hz', l, l', hzz⟩
    obtain ⟨y, hy⟩ := h.neB
    have g1 := hno y hy
    have g2 := c.degB h hy
    obtain ⟨m, hm⟩ : ∃ m, 2 * m + A.card = B.card + 2 := ⟨(B.card + 2 - A.card) / 2, by omega⟩
    have h6 : A.card • m ≤ cut G A B := Finset.card_nsmul_le_sum _ _ _ fun p hp => by
      have := c.degA h hp
      omega
    have h7 : cut G B A ≤ B.card • 1 := Finset.sum_le_card_nsmul _ _ _ hno
    rw [cut_comm] at h7
    simp only [smul_eq_mul, mul_one] at h6 h7
    have h8 : 3 ≤ A.card := by omega
    have h9 : 2 ≤ m := by omega
    nlinarith

private lemma Counterexample.noI (c : Counterexample G U) (h : MaxSplit G U A B) {p p' x x' : V}
    (hp : p ∈ A) (hp' : p' ∈ A) (hx : x ∈ B) (hx' : x' ∈ B)
    (hA : Tiled G ((A.erase p).erase p')) (hB : Tiled G ((B.erase x).erase x'))
    (h1 : G.Adj p p') (h2 : G.Adj p' x) (h3 : G.Adj x x') (h4 : G.Adj x' p) : False :=
  c.notTiled (h.union ▸ tiled_of_formI h.disj hp hp' hx hx' hA hB h1 h2 h3 h4)

private lemma Counterexample.noII (c : Counterexample G U) (h : MaxSplit G U A B) {p p' x x' : V}
    (hp : p ∈ A) (hp' : p' ∈ A) (hx : x ∈ B) (hx' : x' ∈ B)
    (hA : Tiled G ((A.erase p).erase p')) (hB : Tiled G ((B.erase x).erase x'))
    (hpp : p ≠ p') (hxx : x ≠ x') (h1 : G.Adj p x) (h2 : G.Adj p' x) (h3 : G.Adj p' x')
    (h4 : G.Adj p x') : False :=
  c.notTiled (h.union ▸ tiled_of_formII h.disj hp hp' hx hx' hA hB hpp hxx h1 h2 h3 h4)

/-- Call a vertex low if it is adjacent to exactly half of its part. Deleting two vertices of `A`
without a common low neighbour in `A` leaves a tiled set. -/
private lemma Counterexample.good (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p p' : V} (hp : p ∈ A) (hp' : p' ∈ A) (hne : p ≠ p')
    (hz : ∀ z ∈ A, 2 * nd G z A = A.card → G.Adj z p → G.Adj z p' → False) :
    Tiled G ((A.erase p).erase p') := by
  have hp1 : p' ∈ A.erase p := Finset.mem_erase.2 ⟨hne.symm, hp'⟩
  have e1 := Finset.card_erase_add_one hp
  have e2 := Finset.card_erase_add_one hp1
  have e3 := h.card
  refine c.small _ (by omega) (by omega) fun z hzm => ?_
  have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzm)
  have f0 := (c.degA h hzA).1
  have f1 := nd_le_erase (G := G) (v := z) hp
  have f2 := nd_le_erase (G := G) (v := z) hp1
  by_cases hl : 2 * nd G z A = A.card
  · by_cases g1 : G.Adj z p
    · have := nd_erase_of_not_adj hp1 (hz z hzA hl g1)
      omega
    · have := nd_erase_of_not_adj hp g1
      omega
  · omega

/-- Deleting a low vertex and any other vertex leaves a tiled set. -/
private lemma Counterexample.good_low (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p p' : V} (hp : p ∈ A) (hp' : p' ∈ A) (hne : p ≠ p')
    (hl : 2 * nd G p A = A.card) : Tiled G ((A.erase p).erase p') := by
  refine c.good h hA hp hp' hne fun z hz hzl hzp hzp' => ?_
  obtain ⟨n₁, d₁, u₁⟩ := split_move h.disj h.union hp
  have m₂ : z ∈ A.erase p := Finset.mem_erase.2 ⟨hzp.ne, hz⟩
  obtain ⟨n₂, d₂, u₂⟩ := split_move d₁ u₁ m₂
  have c₁ := Finset.card_erase_add_one hp
  have c₂ := Finset.card_erase_add_one m₂
  have b₁ := Finset.card_insert_of_notMem n₁
  have p₁ := pot_move (G := G) hp n₁
  have p₂ := pot_move (G := G) m₂ n₂
  have r₁ := (c.degA h hp).2.1
  have r₂ := (c.degA h hz).2.1
  have s₂ := nd_erase_of_adj hp hzp
  have t₂ := nd_insert_of_adj n₁ hzp
  have e3 := h.card
  have e4 := c.card4
  refine c.case_zero (h.of_le d₂ u₂ ⟨p', ?_⟩ (Finset.insert_nonempty _ _) ?_) ?_
  · exact Finset.mem_erase.2 ⟨hzp'.ne', Finset.mem_erase.2 ⟨hne.symm, hp'⟩⟩
  · omega
  · omega

private lemma tiled_swap {p p' : V} (h : Tiled G ((A.erase p).erase p')) :
    Tiled G ((A.erase p').erase p) := by
  rwa [Finset.erase_right_comm]

/-- A low vertex of `A` is adjacent to every low vertex of `B`. -/
private lemma Counterexample.low_adj_low (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p x : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card)
    (hx : x ∈ B) (hxl : 2 * nd G x B = B.card) : G.Adj p x := by
  by_contra hpx
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have g1 := (c.degA h hp).2.1
  have g2 := (c.degB h hx).2.1
  have e1 := Finset.card_erase_add_one hp
  have e2 := Finset.card_erase_add_one hx
  have sub : ∀ {v w : V} {S : Finset V}, ¬ G.Adj v w → nb G v S ⊆ S.erase w :=
    fun hvw y hy => Finset.mem_erase.2
      ⟨fun hyw => hvw (hyw ▸ (mem_nb.1 hy).2), (mem_nb.1 hy).1⟩
  obtain ⟨p', hp1, hp2⟩ := exists_common (S := A.erase p) (sub (G.loopless.irrefl p))
    (sub fun h' => hpx h'.symm) (X := nb G p A) (Y := nb G x A) (by unfold nd at *; omega)
  obtain ⟨x', hx1, hx2⟩ := exists_common (S := B.erase x) (sub (G.loopless.irrefl x))
    (sub hpx) (X := nb G x B) (Y := nb G p B) (by unfold nd at *; omega)
  rw [mem_nb] at hp1 hp2 hx1 hx2
  exact c.noI h hp hp1.1 hx hx1.1 (c.good_low h hA hp hp1.1 hp1.2.ne hpl)
    (c.good_low hs hB hx hx1.1 hx1.2.ne hxl) hp1.2 hp2.2.symm hx1.2 hx2.2.symm

/-- Crossing neighbours of a neighbour of a low vertex are low. -/
private lemma Counterexample.low_of_adj (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p p₁ y : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card)
    (hp₁ : p₁ ∈ A) (hpp : G.Adj p p₁) (hy : y ∈ B) (hpy : G.Adj p₁ y) :
    2 * nd G y B = B.card := by
  by_contra hyl
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have g1 := (c.degA h hp).2.1
  have g2 := (c.degB h hy).1
  have e2 := Finset.card_erase_add_one hy
  have g3 : (nb G p B).card ≤ ((nb G p B).erase y).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := nb G p B) (a := y)
    omega
  obtain ⟨x', hx1, hx2⟩ := exists_common (S := B.erase y) (X := (nb G p B).erase y)
    (Y := nb G y B) (Finset.erase_subset_erase _ (nb_subset p))
    (fun w hw => Finset.mem_erase.2 ⟨(mem_nb.1 hw).2.ne', (mem_nb.1 hw).1⟩)
    (by unfold nd at *; omega)
  rw [Finset.mem_erase, mem_nb] at hx1
  rw [mem_nb] at hx2
  have hgp := c.good_low h hA hp hp₁ hpp.ne hpl
  by_cases hz : ∃ z ∈ B, 2 * nd G z B = B.card ∧ G.Adj z y ∧ G.Adj z x'
  · obtain ⟨z, hz, hzl, hzy, -⟩ := hz
    exact c.noI h hp hp₁ hy hz hgp (tiled_swap (c.good_low hs hB hz hy hzy.ne hzl)) hpp hpy
      hzy.symm (c.low_adj_low h hA hp hpl hz hzl).symm
  · push Not at hz
    exact c.noI h hp hp₁ hy hx2.1 hgp (c.good hs hB hy hx2.1 hx2.2.ne
      fun z hz1 hz2 hz3 hz4 => hz z hz1 hz2 hz3 hz4) hpp hpy hx2.2 hx1.2.2.symm

/-- A neighbour of a low vertex has at most one crossing neighbour. -/
private lemma Counterexample.crossing_le_one (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p p₁ : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card)
    (hp₁ : p₁ ∈ A) (hpp : G.Adj p p₁) : nd G p₁ B ≤ 1 := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  refine Finset.card_le_one.2 fun y hy y' hy' => ?_
  rw [mem_nb] at hy hy'
  by_contra hne
  have l1 := c.low_of_adj h hA hp hpl hp₁ hpp hy.1 hy.2
  have l2 := c.low_of_adj h hA hp hpl hp₁ hpp hy'.1 hy'.2
  exact c.noII h hp hp₁ hy.1 hy'.1 (c.good_low h hA hp hp₁ hpp.ne hpl)
    (c.good_low hs hB hy.1 hy'.1 hne l1) hpp.ne hne (c.low_adj_low h hA hp hpl hy.1 l1) hy.2 hy'.2
    (c.low_adj_low h hA hp hpl hy'.1 l2)

private lemma Counterexample.card_le_of_low (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card) :
    B.card ≤ A.card := by
  obtain ⟨p₁, hp₁, hpp⟩ := exists_nb (G := G) (v := p) (S := A) (by omega)
  have g1 := c.crossing_le_one h hA hp hpl hp₁ hpp
  have g2 := c.degA h hp₁
  omega

/-- There cannot be low vertices in both parts. -/
private lemma Counterexample.not_low_low (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p x : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card)
    (hx : x ∈ B) (hxl : 2 * nd G x B = B.card) : False := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have k1 := c.card_le_of_low h hA hp hpl
  have k2 := c.card_le_of_low hs hB hx hxl
  obtain ⟨p₁, hp₁, hpp⟩ := exists_nb (G := G) (v := p) (S := A) (by omega)
  have g1 := c.crossing_le_one h hA hp hpl hp₁ hpp
  have g2 := c.degA h hp₁
  obtain ⟨y, hy, hpy⟩ := exists_nb (G := G) (v := p₁) (S := B) (by omega)
  have yl := c.low_of_adj h hA hp hpl hp₁ hpp hy hpy
  obtain ⟨x₁, hx₁, hyx⟩ := exists_nb (G := G) (v := y) (S := B) (by omega)
  have g3 := c.degB h hx₁
  obtain ⟨q, hq, hxq⟩ := exists_nb (G := G) (v := x₁) (S := A) (by omega)
  have ql := c.low_of_adj hs hB hy yl hx₁ hyx hq hxq
  have hne : q ≠ p₁ := by
    rintro rfl
    have h2 : A.card = 2 := by omega
    have h3 : B ⊆ nb G q B := fun w hw => mem_nb.2 ⟨hw, c.low_adj_low h hA hq ql hw (by
      have := c.degB h hw
      omega)⟩
    have := Finset.card_le_card h3
    unfold nd at g1
    omega
  exact c.noI h hq hp₁ hy hx₁ (c.good_low h hA hq hp₁ hne ql) (c.good_low hs hB hy hx₁ hyx.ne yl)
    (adj_of_card hp₁ (by omega) hq hne).symm hpy hyx hxq

/-- There cannot be low vertices in exactly one part. -/
private lemma Counterexample.not_low_only (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) {p : V} (hp : p ∈ A) (hpl : 2 * nd G p A = A.card)
    (hn : ∀ x ∈ B, 2 * nd G x B ≠ B.card) : False := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have hno : ∀ p₁ ∈ A, G.Adj p p₁ → ∀ y ∈ B, ¬ G.Adj p₁ y := fun p₁ hp₁ hpp y hy hpy =>
    hn y hy (c.low_of_adj h hA hp hpl hp₁ hpp hy hpy)
  obtain ⟨p₁, hp₁, hpp⟩ := exists_nb (G := G) (v := p) (S := A) (by omega)
  have g0 : nd G p₁ B = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun y hy => ?_)
    exact hno p₁ hp₁ hpp y (mem_nb.1 hy).1 (mem_nb.1 hy).2
  have g1 := c.degA h hp₁
  have hB6 : 6 ≤ B.card := by
    obtain ⟨x, hx⟩ := h.neB
    have := c.degB h hx
    have := hn x hx
    omega
  obtain ⟨m, hm⟩ : ∃ m, 2 * m + B.card = A.card := ⟨(A.card - B.card) / 2, by omega⟩
  have g2 := (c.degA h hp).2.1
  have e1 := Finset.card_erase_add_one hp
  have key : (nb G p B).card * m ≤ ((A.erase p) \ nb G p A).card := by
    refine card_mul_le (f := fun x => (nb G x A).erase p) ?_ ?_ ?_
    · intro x hx q hq
      rw [mem_nb] at hx
      rw [Finset.mem_erase, mem_nb] at hq
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hq.1, hq.2.1⟩, fun hq' => ?_⟩
      exact hno q hq.2.1 (mem_nb.1 hq').2 x hx.1 hq.2.2.symm
    · intro x hx
      rw [mem_nb] at hx
      have k1 := c.degB h hx.1
      have k2 := Finset.pred_card_le_card_erase (s := nb G x A) (a := p)
      unfold nd at *
      omega
    · intro x hx x' hx' hne q hq hq'
      rw [mem_nb] at hx hx'
      rw [Finset.mem_erase, mem_nb] at hq hq'
      exact c.noII h hp hq.2.1 hx.1 hx'.1 (c.good_low h hA hp hq.2.1 hq.1.symm hpl)
        (c.good hs hB hx.1 hx'.1 hne fun z hz1 hz2 _ _ => hn z hz1 hz2) hq.1.symm hne hx.2
        hq.2.2.symm hq'.2.2.symm hx'.2
  have k3 : ((A.erase p) \ nb G p A).card + (nb G p A).card ≤ (A.erase p).card :=
    card_two Finset.sdiff_subset
      (fun w hw => Finset.mem_erase.2 ⟨(mem_nb.1 hw).2.ne', (mem_nb.1 hw).1⟩)
      fun x hx hx' => (Finset.mem_sdiff.1 hx).2 hx'
  unfold nd at *
  have k4 : 3 ≤ (nb G p B).card := by omega
  have k5 : 2 ≤ m := by omega
  have k6 : (nb G p B).card * 2 ≥ B.card := by omega
  have k7 : (nb G p B).card * m + 1 ≤ m + (nb G p B).card := by omega
  nlinarith

private lemma three_mul_le {N : Finset V} {f : V → Finset V} {t : ℕ} (hN : 2 < N.card)
    (hs : ∀ p ∈ N, f p ⊆ S) (ht : ∀ p ∈ N, t + 1 ≤ (f p).card)
    (hi : ∀ p ∈ N, ∀ p' ∈ N, p ≠ p' → (f p ∩ f p').card ≤ 1) : 3 * t ≤ S.card := by
  obtain ⟨p₁, p₂, p₃, m₁, m₂, m₃, n₁₂, n₁₃, n₂₃⟩ := Finset.two_lt_card_iff.1 hN
  have k1 := card_three_inter (hs p₁ m₁) (hs p₂ m₂) (hs p₃ m₃) (hi p₁ m₁ p₂ m₂ n₁₂)
    (hi p₁ m₁ p₃ m₃ n₁₃) (hi p₂ m₂ p₃ m₃ n₂₃)
  have k2 := ht p₁ m₁
  have k3 := ht p₂ m₂
  have k4 := ht p₃ m₃
  omega

private lemma false_of_counts {z i t : ℕ} (h1 : i * t ≤ z) (h2 : z ≤ i + t) (h3 : 3 * t ≤ z + 1)
    (h4 : 2 ≤ t) : False := by
  have h5 := Nat.mul_le_mul_right t h2
  rw [add_mul] at h5
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨w, rfl⟩ : ∃ w, z = 3 * s + 5 + w := ⟨z - (3 * s + 5), by omega⟩
  nlinarith [Nat.zero_le (w * s), Nat.zero_le (s * s)]

/-- Two vertices of `A` have at most one common crossing neighbour if both parts stay tiled after
deleting any two vertices. -/
private lemma Counterexample.inter_le_one (c : Counterexample G U) (h : MaxSplit G U A B)
    (gA : ∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → Tiled G ((A.erase p).erase p'))
    (gB : ∀ p ∈ B, ∀ p' ∈ B, p ≠ p' → Tiled G ((B.erase p).erase p')) {p p' : V} (hp : p ∈ A)
    (hp' : p' ∈ A) (hne : p ≠ p') : (nb G p B ∩ nb G p' B).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx x' hx' => ?_
  rw [Finset.mem_inter, mem_nb, mem_nb] at hx hx'
  by_contra hxx
  exact c.noII h hp hp' hx.1.1 hx'.1.1 (gA p hp p' hp' hne) (gB x hx.1.1 x' hx'.1.1 hxx) hne
    hxx hx.1.2 hx.2.2 hx'.2.2 hx'.1.2

/-- No low vertices, parts of different orders. -/
private lemma Counterexample.not_lt (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) (hnA : ∀ p ∈ A, 2 * nd G p A ≠ A.card)
    (hnB : ∀ x ∈ B, 2 * nd G x B ≠ B.card) (hlt : A.card < B.card) : False := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have gA : ∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → Tiled G ((A.erase p).erase p') := fun p hp p' hp' hne =>
    c.good h hA hp hp' hne fun z hz1 hz2 _ _ => hnA z hz1 hz2
  have gB : ∀ p ∈ B, ∀ p' ∈ B, p ≠ p' → Tiled G ((B.erase p).erase p') := fun p hp p' hp' hne =>
    c.good hs hB hp hp' hne fun z hz1 hz2 _ _ => hnB z hz1 hz2
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image A (fun p => nd G p A) h.neA
  have g1 := c.degA h hq
  have g1' := hnA q hq
  obtain ⟨e, he⟩ : ∃ e, nd G q A + e + 1 = A.card := ⟨A.card - nd G q A - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, 2 * t + A.card = B.card + 2 * e :=
    ⟨(B.card + 2 * e - A.card) / 2, by omega⟩
  have hdB : ∀ p ∈ A, t + 1 ≤ (nb G p B).card := by
    intro p hp
    have k1 := c.degA h hp
    have k2 := hqmax p hp
    unfold nd at *
    omega
  obtain ⟨y, hy, hqy⟩ := exists_nb (G := G) (v := q) (S := B) (by
    have := hdB q hq
    unfold nd
    omega)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((nb G q A).biUnion fun p => nb G p B).erase y := ⟨_, rfl⟩
  have hZm : ∀ z, z ∈ Z ↔ z ≠ y ∧ ∃ p ∈ A, G.Adj q p ∧ z ∈ B ∧ G.Adj p z := by
    intro z
    simp only [hZ, Finset.mem_erase, Finset.mem_biUnion, mem_nb]
    refine and_congr_right fun _ => exists_congr fun p => ?_
    tauto
  have h1 : (nb G y B).card + Z.card ≤ (B.erase y).card := by
    refine card_two (fun w hw => Finset.mem_erase.2 ⟨(mem_nb.1 hw).2.ne', (mem_nb.1 hw).1⟩) ?_ ?_
    · intro z hz
      obtain ⟨hzy, p, -, -, hzB, -⟩ := (hZm z).1 hz
      exact Finset.mem_erase.2 ⟨hzy, hzB⟩
    · intro z hz1 hz
      obtain ⟨hzy, p, hp, hqp, hzB, hpz⟩ := (hZm z).1 hz
      exact c.noI h hq hp hzB hy (gA q hq p hp hqp.ne) (gB z hzB y hy hzy) hqp hpz
        (mem_nb.1 hz1).2.symm hqy.symm
  have h2 : (nb G y A \ nb G q A).card + (nb G q A).card ≤ A.card :=
    card_two (Finset.sdiff_subset.trans (nb_subset y)) (nb_subset q)
      fun x hx hx' => (Finset.mem_sdiff.1 hx).2 hx'
  have h2' := Finset.card_inter_add_card_sdiff (nb G y A) (nb G q A)
  have h3 : (nb G y A ∩ nb G q A).card * t ≤ Z.card := by
    refine card_mul_le (f := fun p => (nb G p B).erase y) ?_ ?_ ?_
    · intro p hp z hz
      rw [Finset.mem_inter, mem_nb, mem_nb] at hp
      rw [Finset.mem_erase, mem_nb] at hz
      exact (hZm z).2 ⟨hz.1, p, hp.1.1, hp.2.2, hz.2.1, hz.2.2⟩
    · intro p hp
      have k1 := hdB p (mem_nb.1 (Finset.mem_inter.1 hp).1).1
      have k2 := Finset.pred_card_le_card_erase (s := nb G p B) (a := y)
      omega
    · intro p hp p' hp' hne z hz hz'
      rw [Finset.mem_inter, mem_nb, mem_nb] at hp hp'
      rw [Finset.mem_erase, mem_nb] at hz hz'
      exact c.noII h hp.1.1 hp'.1.1 hy hz.2.1 (gA p hp.1.1 p' hp'.1.1 hne)
        (gB y hy z hz.2.1 hz.1.symm) hne hz.1.symm hp.1.2.symm hp'.1.2.symm hz'.2.2 hz.2.2
  have h5 : 3 * t ≤ Z.card + 1 := by
    have hq3 : 2 < (nb G q A).card := by
      unfold nd at g1 g1'
      omega
    refine (three_mul_le (S := insert y Z) (f := fun p => nb G p B) hq3 ?_ ?_ ?_).trans
      (Finset.card_insert_le y Z)
    · intro p hp z hz
      rw [mem_nb] at hp hz
      by_cases hzy : z = y
      · exact hzy ▸ Finset.mem_insert_self y Z
      · exact Finset.mem_insert_of_mem ((hZm z).2 ⟨hzy, p, hp.1, hp.2, hz.1, hz.2⟩)
    · exact fun p hp => hdB p (mem_nb.1 hp).1
    · exact fun p hp p' hp' hne => c.inter_le_one h gA gB (mem_nb.1 hp).1 (mem_nb.1 hp').1 hne
  have g2 := (c.degB h hy).2.1
  have e2 := Finset.card_erase_add_one hy
  unfold nd at *
  exact false_of_counts h3 (by omega) h5 (by omega)

/-- No low vertices, parts of equal orders. -/
private lemma Counterexample.not_eq (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) (hnA : ∀ p ∈ A, 2 * nd G p A ≠ A.card)
    (hnB : ∀ x ∈ B, 2 * nd G x B ≠ B.card) (heq : A.card = B.card) {q : V} (hq : q ∈ A)
    (hqB : ∀ x ∈ B, nd G x B ≤ nd G q A) : False := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  have gA : ∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → Tiled G ((A.erase p).erase p') := fun p hp p' hp' hne =>
    c.good h hA hp hp' hne fun z hz1 hz2 _ _ => hnA z hz1 hz2
  have gB : ∀ p ∈ B, ∀ p' ∈ B, p ≠ p' → Tiled G ((B.erase p).erase p') := fun p hp p' hp' hne =>
    c.good hs hB hp hp' hne fun z hz1 hz2 _ _ => hnB z hz1 hz2
  have g1 := c.degA h hq
  obtain ⟨y, hy, hqy⟩ := exists_nb (G := G) (v := q) (S := B) (by omega)
  have hdis : ∀ x ∈ B, G.Adj y x → (nb G x A).card + (nb G q A).card ≤ A.card := by
    intro x hx hyx
    refine card_two (nb_subset x) (nb_subset q) fun p hp hp' => ?_
    rw [mem_nb] at hp hp'
    exact c.noI h hq hp.1 hx hy (gA q hq p hp.1 hp'.2.ne) (gB x hx y hy hyx.ne') hp'.2 hp.2.symm
      hyx.symm hqy.symm
  have hall : ∀ x ∈ B, G.Adj y x → ∀ r ∈ A, ¬ G.Adj q r → G.Adj x r := by
    intro x hx hyx r hr hqr
    by_contra hxr
    have k1 : (nb G x A).card + (nb G q A).card ≤ (A.erase r).card := by
      refine card_two (fun p hp => ?_) (fun p hp => ?_) fun p hp hp' => ?_
      · rw [mem_nb] at hp
        exact Finset.mem_erase.2 ⟨fun hpr => hxr (hpr ▸ hp.2), hp.1⟩
      · rw [mem_nb] at hp
        exact Finset.mem_erase.2 ⟨fun hpr => hqr (hpr ▸ hp.2), hp.1⟩
      · rw [mem_nb] at hp hp'
        exact c.noI h hq hp.1 hx hy (gA q hq p hp.1 hp'.2.ne) (gB x hx y hy hyx.ne') hp'.2
          hp.2.symm hyx.symm hqy.symm
    have k2 := Finset.card_erase_add_one hr
    have k3 := (c.degB h hx).2.1
    have k4 := hqB x hx
    unfold nd at *
    omega
  have g2 := (c.degB h hy).1
  have g2' := hnB y hy
  have g3 := h.neB.card_pos
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.1
    (show 1 < (nb G y B).card by unfold nd at *; omega)
  rw [mem_nb] at hx₁ hx₂
  have hq1 := hall x₁ hx₁.1 hx₁.2 q hq (G.loopless.irrefl q)
  have hq2 := hall x₂ hx₂.1 hx₂.2 q hq (G.loopless.irrefl q)
  by_cases hr : ∃ r ∈ A, r ≠ q ∧ ¬ G.Adj q r
  · obtain ⟨r, hr, hrq, hqr⟩ := hr
    exact c.noII h hq hr hx₁.1 hx₂.1 (gA q hq r hr hrq.symm) (gB x₁ hx₁.1 x₂ hx₂.1 hne) hrq.symm
      hne hq1.symm (hall x₁ hx₁.1 hx₁.2 r hr hqr).symm (hall x₂ hx₂.1 hx₂.2 r hr hqr).symm
      hq2.symm
  · push Not at hr
    have k1 : A.erase q ⊆ nb G q A := fun w hw =>
      mem_nb.2 ⟨Finset.mem_of_mem_erase hw, hr w (Finset.mem_of_mem_erase hw)
        (Finset.ne_of_mem_erase hw)⟩
    have k2 := Finset.card_le_card k1
    have k3 := Finset.card_erase_add_one hq
    obtain ⟨q₁, hq₁, hqq⟩ := exists_nb (G := G) (v := q) (S := A) (by omega)
    have k4 := c.degA h hq₁
    obtain ⟨z, hz, hqz⟩ := exists_nb (G := G) (v := q₁) (S := B) (by omega)
    have fin : ∀ x ∈ B, G.Adj y x → G.Adj x q → x ≠ z → False := by
      intro x hx hyx hxq hxz
      have k5 := hdis x hx hyx
      have k6 := (c.degB h hx).2.1
      have k7 : G.Adj x z := adj_of_card hx (by unfold nd at *; omega) hz hxz.symm
      exact c.noI h hq hq₁ hz hx (gA q hq q₁ hq₁ hqq.ne) (gB z hz x hx hxz.symm) hqq hqz k7.symm
        hxq
    by_cases hz1 : x₁ = z
    · exact fin x₂ hx₂.1 hx₂.2 hq2 fun h' => hne (hz1.trans h'.symm)
    · exact fin x₁ hx₁.1 hx₁.2 hq1 hz1

/-- The remaining even case: the parts of a maximal split cannot both have order `2` modulo
four. -/
private lemma Counterexample.case_two (c : Counterexample G U) (h : MaxSplit G U A B)
    (hA : A.card % 4 = 2) : False := by
  have hs := h.symm c.card4
  have hc := h.card
  have h4 := c.card4
  have hB : B.card % 4 = 2 := by omega
  by_cases h1 : ∃ p ∈ A, 2 * nd G p A = A.card
  · obtain ⟨p, hp, hpl⟩ := h1
    by_cases h2 : ∃ x ∈ B, 2 * nd G x B = B.card
    · obtain ⟨x, hx, hxl⟩ := h2
      exact c.not_low_low h hA hp hpl hx hxl
    · push Not at h2
      exact c.not_low_only h hA hp hpl h2
  · push Not at h1
    by_cases h2 : ∃ x ∈ B, 2 * nd G x B = B.card
    · obtain ⟨x, hx, hxl⟩ := h2
      exact c.not_low_only hs hB hx hxl h1
    · push Not at h2
      rcases lt_trichotomy A.card B.card with hlt | heq | hlt
      · exact c.not_lt h hA h1 h2 hlt
      · obtain ⟨q, hq, hqm⟩ := Finset.exists_max_image A (fun p => nd G p A) h.neA
        obtain ⟨q', hq', hqm'⟩ := Finset.exists_max_image B (fun p => nd G p B) h.neB
        rcases le_total (nd G q' B) (nd G q A) with hle | hle
        · exact c.not_eq h hA h1 h2 heq hq fun x hx => (hqm' x hx).trans hle
        · exact c.not_eq hs hB h2 h1 heq.symm hq' fun x hx => (hqm x hx).trans hle
      · exact c.not_lt hs hB h2 h1 hlt

/-- A minimal counterexample has no maximal split. -/
private lemma Counterexample.false_of_maxSplit (c : Counterexample G U) (h : MaxSplit G U A B) :
    False := by
  have hc := h.card
  have h4 := c.card4
  have : A.card % 4 = 0 ∨ A.card % 4 = 1 ∨ A.card % 4 = 2 ∨ A.card % 4 = 3 := by omega
  rcases this with hA | hA | hA | hA
  · exact c.case_zero h hA
  · exact c.case_one _ B A rfl (h.symm h4) hA
  · exact c.case_two h hA
  · exact c.case_one _ A B rfl h (by omega)

omit [DecidableEq V] in
/-- Passing to an edge-minimal spanning subgraph that keeps the degree condition on `U`, some edge
inside `U` has both endpoints of the smallest allowed degree. -/
private lemma exists_tight_edge [Finite V] (hU : U.Nonempty) (h2 : U.card % 2 = 0)
    (hdeg : ∀ v ∈ U, U.card ≤ 2 * nd G v U) :
    ∃ H ≤ G, (∀ v ∈ U, U.card ≤ 2 * nd H v U) ∧ ∃ u ∈ U, ∃ v ∈ U, H.Adj u v ∧
      2 * nd H u U = U.card ∧ 2 * nd H v U = U.card := by
  classical
  obtain ⟨H, hHG, hH, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun H : SimpleGraph V => ∀ v ∈ U, U.card ≤ 2 * nd H v U) G hdeg
  refine ⟨H, hHG, hH, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpos := hU.card_pos
  have edge : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → 2 * nd H u U = U.card ∨ 2 * nd H v U = U.card := by
    intro u hu v hv huv
    by_contra hne
    push Not at hne
    have hle : H.deleteEdges {s(u, v)} ≤ H := H.deleteEdges_le _
    have hnot : ¬ (H.deleteEdges {s(u, v)}).Adj u v := by simp
    refine hnot (hmin (fun w hw => ?_) hle huv)
    have key : ∀ a b : V, a ∈ U → b ∈ U → s(u, v) = s(a, b) → 2 * nd H a U ≠ U.card →
        U.card ≤ 2 * nd (H.deleteEdges {s(u, v)}) a U := by
      intro a b ha hb hab hal
      have k1 : (nb H a U).erase b ⊆ nb (H.deleteEdges {s(u, v)}) a U := by
        intro x hx
        rw [Finset.mem_erase, mem_nb] at hx
        refine mem_nb.2 ⟨hx.2.1, ?_⟩
        rw [SimpleGraph.deleteEdges_adj, hab]
        refine ⟨hx.2.2, fun h' => hx.1 ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h'
        rcases h' with h' | h'
        · exact h'.2
        · exact h'.2.trans h'.1
      have k2 := Finset.card_le_card k1
      have k3 := Finset.pred_card_le_card_erase (s := nb H a U) (a := b)
      have k4 := hH a ha
      unfold nd at *
      omega
    by_cases hwu : w = u
    · subst hwu
      exact key w v hw hv rfl hne.1
    by_cases hwv : w = v
    · subst hwv
      exact key w u hw hu Sym2.eq_swap hne.2
    have k1 : nb H w U ⊆ nb (H.deleteEdges {s(u, v)}) w U := by
      intro x hx
      rw [mem_nb] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hx.2, fun h' => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h'
      rcases h' with h' | h'
      · exact hwu h'.1
      · exact hwv h'.1
    have k2 := Finset.card_le_card k1
    have k3 := hH w hw
    unfold nd at *
    omega
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter fun v => 2 * nd H v U = U.card := ⟨_, rfl⟩
  have hTm : ∀ v, v ∈ T ↔ v ∈ U ∧ 2 * nd H v U = U.card := by simp [hT]
  have tight : ∀ v ∈ T, nb H v U ⊆ U \ T := by
    intro v hv w hw
    rw [mem_nb] at hw
    refine Finset.mem_sdiff.2 ⟨hw.1, fun hwT => ?_⟩
    exact hcon v ((hTm v).1 hv).1 w hw.1 hw.2 ((hTm v).1 hv).2 ((hTm w).1 hwT).2
  have loose : ∀ v ∈ U \ T, nb H v U ⊆ T := by
    intro v hv w hw
    rw [mem_nb] at hw
    rw [Finset.mem_sdiff, hTm] at hv
    rcases edge v hv.1 w hw.1 hw.2 with h | h
    · exact absurd ⟨hv.1, h⟩ hv.2
    · exact (hTm w).2 ⟨hw.1, h⟩
  have hsum : (U \ T).card + T.card ≤ U.card :=
    card_two Finset.sdiff_subset (fun v hv => ((hTm v).1 hv).1)
      fun x hx hx' => (Finset.mem_sdiff.1 hx).2 hx'
  obtain ⟨u, hu⟩ := hU
  obtain ⟨t, ht⟩ : T.Nonempty := by
    by_cases huT : u ∈ T
    · exact ⟨u, huT⟩
    · have k1 := hH u hu
      obtain ⟨w, hw⟩ : (nb H u U).Nonempty := Finset.card_pos.1 (by unfold nd at k1; omega)
      exact ⟨w, loose u (Finset.mem_sdiff.2 ⟨hu, huT⟩) hw⟩
  have k1 := Finset.card_le_card (tight t ht)
  have k2 := ((hTm t).1 ht).2
  obtain ⟨s, hs⟩ : (U \ T).Nonempty := Finset.card_pos.1 (by unfold nd at k2; omega)
  have k3 := Finset.card_le_card (loose s hs)
  have k4 := hH s (Finset.mem_sdiff.1 hs).1
  have k5 : 2 * nd H s U ≠ U.card := fun h' =>
    (Finset.mem_sdiff.1 hs).2 ((hTm s).2 ⟨(Finset.mem_sdiff.1 hs).1, h'⟩)
  unfold nd at *
  omega

omit [DecidableEq V] in
private lemma pot_empty_left (h : B.card % 2 = 0) : pot G ∅ B = 0 := by
  simp [pot, cut, h]

omit [DecidableEq V] in
private lemma pot_empty_right : pot G A ∅ = 0 := by
  simp [pot, cut, nd, nb]

/-- An edge whose endpoints have degree exactly half of `U` yields a maximal split. -/
private lemma exists_maxSplit (h4 : U.card % 4 = 0) {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (huv : G.Adj u v) (hul : 2 * nd G u U = U.card) (hvl : 2 * nd G v U = U.card) :
    ∃ A B, MaxSplit G U A B := by
  have d0 : Disjoint U (∅ : Finset V) := Finset.disjoint_empty_right U
  obtain ⟨n₁, d₁, u₁⟩ := split_move d0 (Finset.union_empty U) hu
  have hv' : v ∈ U.erase u := Finset.mem_erase.2 ⟨huv.ne', hv⟩
  obtain ⟨n₂, d₂, u₂⟩ := split_move d₁ u₁ hv'
  have p₁ := pot_move (G := G) hu n₁
  have p₂ := pot_move (G := G) hv' n₂
  have e₁ := Finset.card_erase_add_one hu
  have e₂ := Finset.card_erase_add_one hv'
  have b₁ := Finset.card_insert_of_notMem n₁
  have s₂ := nd_erase_of_adj hu huv.symm
  have t₂ := nd_insert_of_adj n₁ huv.symm
  have z₁ : nd G u (∅ : Finset V) = 0 := by simp [nd, nb]
  have z₂ : nd G v (∅ : Finset V) = 0 := by simp [nd, nb]
  have z₃ := pot_empty_right (G := G) (A := U)
  rw [Finset.card_empty] at p₁ b₁
  have hedge : 0 ≤ pot G ((U.erase u).erase v) (insert v (insert u ∅)) := by omega
  have hlt := nd_lt (G := G) hu
  obtain ⟨F, hF⟩ : ∃ F, F = U.powerset.filter fun B => B.Nonempty ∧ (U \ B).Nonempty :=
    ⟨_, rfl⟩
  have hFm : ∀ A' B' : Finset V, Disjoint A' B' → A' ∪ B' = U → A'.Nonempty → B'.Nonempty →
      B' ∈ F ∧ U \ B' = A' := by
    intro A' B' hd hun hA hB
    have h1 : U \ B' = A' := by
      rw [← hun, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
    refine ⟨?_, h1⟩
    rw [hF, Finset.mem_filter, Finset.mem_powerset, h1]
    exact ⟨hun ▸ Finset.subset_union_right, hB, hA⟩
  have hedge0 : ((U.erase u).erase v).Nonempty := Finset.card_pos.1 (by omega)
  have hedgeF := hFm _ _ d₂ u₂ hedge0 (Finset.insert_nonempty _ _)
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image F (fun B => pot G (U \ B) B) ⟨_, hedgeF.1⟩
  have hB' := hB
  rw [hF, Finset.mem_filter, Finset.mem_powerset] at hB'
  have hge : 0 ≤ pot G (U \ B) B := by
    have := hmax _ hedgeF.1
    simp only [hedgeF.2] at this
    exact hedge.trans this
  refine ⟨U \ B, B, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB'.1, hB'.2.2, hB'.2.1,
    fun A' B'' hd hun => ?_⟩
  rcases A'.eq_empty_or_nonempty with rfl | hA
  · rw [Finset.empty_union] at hun
    rw [pot_empty_left (by rw [hun]; omega)]
    exact hge
  rcases B''.eq_empty_or_nonempty with rfl | hB2
  · rw [pot_empty_right]
    exact hge
  obtain ⟨m1, m2⟩ := hFm A' B'' hd hun hA hB2
  have := hmax _ m1
  simpa only [m2] using this

/-- A finite vertex set of order divisible by four in which every vertex is adjacent to at least
half of the set splits into `4`-cycles. -/
private theorem tiled_of_half_degree [Finite V] (n : ℕ) :
    ∀ (G : SimpleGraph V) (U : Finset V), U.card = n → U.card % 4 = 0 →
      (∀ v ∈ U, U.card ≤ 2 * nd G v U) → Tiled G U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G U hn h4 hdeg
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact Tiled.empty
  obtain ⟨H, hHG, hH, u, hu, v, hv, huv, hul, hvl⟩ := exists_tight_edge hU (by omega) hdeg
  refine Tiled.mono hHG ?_
  by_contra hT
  obtain ⟨A, B, h⟩ := exists_maxSplit h4 hu hv huv hul hvl
  exact Counterexample.false_of_maxSplit
    ⟨h4, hH, fun S hS hS4 hSd => ih _ (hn ▸ hS) H S rfl hS4 hSd, hT⟩ h

/-- A tiled set of order `4 k` carries `k` vertex-disjoint `4`-cycles, as an injective map. -/
private lemma Tiled.exists_map (h : Tiled G S) : ∃ (n : ℕ) (f : Fin n × Fin 4 → V),
    S.card = 4 * n ∧ Function.Injective f ∧ (∀ x, f x ∈ S) ∧
      ∀ i : Fin n, ∀ j : Fin 4, G.Adj (f (i, j)) (f (i, j + 1)) := by
  induction h with
  | empty => exact ⟨0, fun x => x.1.elim0, by simp, fun x => x.1.elim0, fun x => x.1.elim0,
      fun i => i.elim0⟩
  | @step S a b c d hS hab hbc hcd hda hac hbd ha hb hc hd ih =>
    obtain ⟨n, f, hn, hinj, hmem, hadj⟩ := ih
    have hg : ∀ j : Fin 4, ![a, b, c, d] j ∉ S := by
      intro j
      fin_cases j <;> simp [ha, hb, hc, hd]
    have hgi : Function.Injective ![a, b, c, d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [hab.ne, hab.ne', hbc.ne, hbc.ne', hcd.ne, hcd.ne', hda.ne, hda.ne', hac.symm,
          hbd.symm]
    refine ⟨n + 1, fun x => Fin.cases (![a, b, c, d] x.2) (fun i => f (i, x.2)) x.1, ?_, ?_, ?_,
      ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hd, hn]
      · ring
      · simp [hc, hcd.ne]
      · simp [hb, hbc.ne, hbd]
      · simp [ha, hab.ne, hac, hda.ne']
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hij
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact Prod.ext rfl (hgi hij)
        | succ i' =>
          have h' : ![a, b, c, d] j = f (i', j') := hij
          exact absurd (h' ▸ hmem (i', j')) (hg j)
      | succ i =>
        induction i' using Fin.cases with
        | zero =>
          have h' : f (i, j) = ![a, b, c, d] j' := hij
          exact absurd (h' ▸ hmem (i, j)) (hg j')
        | succ i' =>
          have := hinj hij
          simp only [Prod.mk.injEq] at this ⊢
          exact ⟨congrArg _ this.1, this.2⟩
    · rintro ⟨i, j⟩
      induction i using Fin.cases with
      | zero => fin_cases j <;> simp
      | succ i => simp [hmem (i, j)]
    · intro i j
      induction i using Fin.cases with
      | zero =>
        fin_cases j
        · exact hab
        · exact hbc
        · exact hcd
        · exact hda
      | succ i => exact hadj i j

/-- Erdős Problem 577 (Erdős and Faudree): every graph on `4k` vertices with minimum degree at
least `2k` contains `k` vertex-disjoint `4`-cycles. The `i`-th cycle is
`f (i, 0), f (i, 1), f (i, 2), f (i, 3)`, consecutive vertices (indices mod `4`) being adjacent;
injectivity of `f` makes the four vertices of each cycle distinct and the cycles disjoint. -/
def disjointQuadrilateralsMinDegree : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin (4 * k))), (∀ v, 2 * k ≤ (G.neighborSet v).ncard) →
    ∃ f : Fin k × Fin 4 → Fin (4 * k), Function.Injective f ∧
      ∀ i : Fin k, ∀ j : Fin 4, G.Adj (f (i, j)) (f (i, j + 1))

/--
Resolved true: Wang proved the Erdős-Faudree conjecture that every graph on `4k` vertices with
minimum degree at least `2k` contains `k` vertex-disjoint quadrilaterals; erdosproblems.com/577
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #577,
https://www.erdosproblems.com/577 (status PROVED); resolution: H. Wang, Proof of the Erdős-Faudree
conjecture on quadrilaterals, Graphs Combin. (2010), 833-877, erdosproblems.com/577: a conjecture of
Erdős and Faudree, proved by Wang, https://www.erdosproblems.com/577.
-/
public theorem disjointQuadrilateralsMinDegree_holds : disjointQuadrilateralsMinDegree
    := by
  intro k G hdeg
  have hcard : (Finset.univ : Finset (Fin (4 * k))).card = 4 * k := by simp
  have hT : Tiled G (Finset.univ : Finset (Fin (4 * k))) := by
    refine tiled_of_half_degree _ G _ rfl (by omega) fun v _ => ?_
    have h1 : G.neighborSet v = (nb G v Finset.univ : Set (Fin (4 * k))) := by
      ext w
      simp [mem_nb]
    have h2 := hdeg v
    rw [h1, Set.ncard_coe_finset] at h2
    unfold nd
    omega
  obtain ⟨n, f, hn, hinj, -, hadj⟩ := hT.exists_map
  obtain rfl : k = n := by omega
  exact ⟨f, hinj, hadj⟩

end MathlibExt.GraphTheory.DisjointQuadrilateralsMinDegreeErdosProblem577Wanted
