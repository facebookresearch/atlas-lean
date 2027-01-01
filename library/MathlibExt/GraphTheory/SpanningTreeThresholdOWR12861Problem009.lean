/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009CombThresholdLogOverNHolds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.Combinatorics.HamiltonicityGameCriticalBias
import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078

/-!
# Spanning trees of bounded degree have threshold of order `log n / n`

## Main definitions

* `MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted.boundedDegreeTreeThreshold`:
  for every `Δ` there are `0 < c ≤ C` such that a.a.s. `G(n, c log n / n)` contains no `n`-vertex
  tree of maximum degree at most `Δ`, and a.a.s. `G(n, C log n / n)` contains every such tree.

## Main results

* `boundedDegreeTreeThreshold_holds`, in the namespace
  `MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted`: the statement holds.

## Outline of the proof

The lower bound is the second moment method for isolated vertices.

The upper bound follows the strategy of Montgomery's paper. A tree with `n` vertices and maximum
degree at most `Δ` has many leaves, or for some length `k` between about `log n / log log n` and
`log n ^ 2` many leaves and many disjoint bare paths of length `k`, or many bare paths of length
`log n ^ 2`. The interiors of the bare paths and the leaves are removed, and the rest of the tree is
embedded greedily, keeping the extendability property of Glebov, Johannsen and Krivelevich, while a
prescribed small set is covered by parents of leaves. The bare paths are then led through nested
zones of the random graph. In every zone the unused vertices are spanned by a path, by Pósa
rotations and boosters, and this path is cut into pieces that become parts of the bare paths in the
next smaller zone. The last vertices are matched to the parents of the removed leaves when the tree
has many leaves or `k` is at most of order `log n`. For larger `k` the path in the last zone is cut
at vertices whose neighbours in a small well connected reservoir are distinct, by Haxell's theorem
on independent transversals, and the unused vertices of the reservoir are absorbed, either by
alternating paths that end in leaves, or, for `k` about `log n ^ 2`, by absorbers inside the long
bare paths.

## References

* E. Lubetzky (with J. Kahn and N. Wormald), in Combinatorics, Oberwolfach Reports 11 (2014),
  no. 1, pp. 42-43, DOI 10.4171/OWR/2014/01. UnsolvedMath record UM-30002461 (`OWR-12861-009`),
  dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* R. Montgomery, Spanning trees in random graphs, Adv. Math. 356 (2019), 106793, arXiv:1810.03299,
  https://arxiv.org/abs/1810.03299.
-/

namespace MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted

@[expose] public section Statement

open Filter Topology unitInterval

open Classical in
/-- Part (b), Kahn's conjecture: for every `Δ`, the threshold for `G(n, p)` to contain the
`n`-vertex trees of maximum degree at most `Δ` has order `log n / n`: for some `c > 0`, a.a.s.
`G(n, c log n / n)` contains no such tree, and for some `C`, a.a.s. `G(n, C log n / n)` contains
every such tree. -/
def boundedDegreeTreeThreshold : Prop :=
  ∀ Δ : ℕ, ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (logEdgeProb c n)).real
      {G | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ (∀ v, T.degree v ≤ Δ) ∧ T.IsContained G})
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (logEdgeProb C n)).real
      {G | ∀ T : SimpleGraph (Fin n), T.IsTree → (∀ v, T.degree v ≤ Δ) → T.IsContained G})
      atTop (𝓝 1)

end Statement

/-! ### Extendable partial embeddings -/

section ExtPart
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices with a neighbour in `U`. -/
private noncomputable def nb (G : SimpleGraph V) (U : Finset V) : Finset V := by
  classical exact univ.filter fun y => ∃ x ∈ U, G.Adj x y

omit [DecidableEq V] in
private lemma mem_nb {G : SimpleGraph V} {U : Finset V} {y : V}
    : y ∈ nb G U ↔ ∃ x ∈ U, G.Adj x y := by
  simp [nb]

private lemma nb_union (G : SimpleGraph V) (U W : Finset V) : nb G (U ∪ W) = nb G U ∪ nb G W := by
  ext y
  simp only [mem_nb, mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

omit [DecidableEq V] in
private lemma nb_mono (G : SimpleGraph V) {U W : Finset V} (h : U ⊆ W) : nb G U ⊆ nb G W := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_nb.1 hy
  exact mem_nb.2 ⟨x, h hx, hxy⟩

/-- Montgomery's `(d, m)`-extendability as a state `(A, r)`. -/
private def Ext (G : SimpleGraph V) (m : ℕ) (A : Finset V) (r : V → ℕ) : Prop :=
  ∀ U : Finset V, U.card ≤ 2 * m → ∑ x ∈ U, r x ≤ (nb G U \ A).card

/-- Any two disjoint sets of size `m` span an edge. -/
private def Joined (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ X Y : Finset V, m ≤ X.card → m ≤ Y.card → Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

private lemma Ext.mono {G : SimpleGraph V} {m m' : ℕ} {A : Finset V} {r r' : V → ℕ}
    (h : Ext G m A r)
    (hm : m' ≤ m) (hr : ∀ x, r' x ≤ r x) : Ext G m' A r' := fun U hU =>
  (sum_le_sum fun x _ => hr x).trans (h U (hU.trans (by omega)))

/-- Removing a set `B` of vertices, each hanging from a parent, keeps extendability. -/
private lemma Ext.prune {G : SimpleGraph V} {m : ℕ} {A B : Finset V} {r r' : V → ℕ} (π : V → V)
    (h : Ext G m (A ∪ B) r) (hAB : Disjoint A B) (hπ : ∀ y ∈ B, G.Adj (π y) y)
    (hr : ∀ x, r' x ≤ r x + (B.filter fun y => π y = x).card) : Ext G m A r' := by
  intro U hU
  have h1 : ∑ x ∈ U, (B.filter fun y => π y = x).card = (B.filter fun y => π y ∈ U).card := by
    rw [card_eq_sum_card_fiberwise (f := π) (t := U)
      (fun y hy => by simpa using (mem_filter.1 hy).2)]
    refine sum_congr rfl fun x hx => congrArg card ?_
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨⟨hy, hx⟩, rfl⟩
    · rintro ⟨⟨hy, _⟩, h⟩
      exact ⟨hy, h⟩
  have h2 : (nb G U \ (A ∪ B)) ∪ (B.filter fun y => π y ∈ U) ⊆ nb G U \ A := by
    intro y hy
    simp only [mem_union, mem_sdiff, mem_filter, not_or] at hy ⊢
    rcases hy with ⟨h, h', _⟩ | ⟨hy, hU'⟩
    · exact ⟨h, h'⟩
    · exact ⟨mem_nb.2 ⟨_, hU', hπ y hy⟩, disjoint_right.1 hAB hy⟩
  have h3 : Disjoint (nb G U \ (A ∪ B)) (B.filter fun y => π y ∈ U) := by
    rw [disjoint_left]
    intro y hy hy'
    simp only [mem_union, mem_sdiff, mem_filter, not_or] at hy hy'
    exact hy.2.2 hy'.1
  calc ∑ x ∈ U, r' x ≤ ∑ x ∈ U, (r x + (B.filter fun y => π y = x).card) :=
        sum_le_sum fun x _ => hr x
    _ = ∑ x ∈ U, r x + (B.filter fun y => π y ∈ U).card := by rw [sum_add_distrib, h1]
    _ ≤ (nb G U \ (A ∪ B)).card + (B.filter fun y => π y ∈ U).card := by
        have := h U hU
        omega
    _ = ((nb G U \ (A ∪ B)) ∪ (B.filter fun y => π y ∈ U)).card := (card_union_of_disjoint h3).symm
    _ ≤ _ := card_le_card h2

omit [DecidableEq V] in
private lemma Joined.card_nb {G : SimpleGraph V} {m : ℕ} (hG : Joined G m) {U : Finset V}
    (hU : m ≤ U.card) : Fintype.card V ≤ (nb G U).card + U.card + m := by
  classical
  by_contra hc
  have h1 : m ≤ (univ \ (nb G U ∪ U)).card := by
    have := card_sdiff_add_card (univ : Finset V) (nb G U ∪ U)
    have h2 := card_union_le (nb G U) U
    have h3 : (univ ∪ (nb G U ∪ U) : Finset V).card = Fintype.card V := by
      rw [union_eq_left.2 (subset_univ _), card_univ]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hG U _ hU h1
    (disjoint_left.2 fun x hx hx' => by simp [hx] at hx')
  simp only [mem_sdiff, mem_univ, mem_union, true_and, not_or] at hy
  exact hy.1 (mem_nb.2 ⟨x, hx, hxy⟩)

/-- Adding one leaf at `s` (Glebov, Johannsen and Krivelevich; Montgomery, Lemma 3.3). -/
private lemma Ext.add_leaf {G : SimpleGraph V} {m d : ℕ} {A : Finset V} {r : V → ℕ}
    (h : Ext G m A r)
    (hG : Joined G m) (_hm : 0 < m) (hd : ∀ x, r x ≤ d) {s : V} (hs : 0 < r s)
    (hroom : A.card + 2 * d * m + 3 * m + 1 ≤ Fintype.card V) :
    ∃ y, G.Adj s y ∧ y ∉ A ∧ Ext G m (insert y A) (Function.update r s (r s - 1)) := by
  classical
  by_contra hcon
  push Not at hcon
  -- tight sets
  let Tight : Finset V → Prop := fun U => U.card ≤ 2 * m ∧ ∑ x ∈ U, r x = (nb G U \ A).card
  have hsmall : ∀ U, Tight U → U.card < m := by
    rintro U ⟨hU, hUt⟩
    by_contra hge
    have h1 := hG.card_nb (not_lt.1 hge)
    have h2 : ∑ x ∈ U, r x ≤ U.card * d := by
      simpa using sum_le_card_nsmul U r d fun x _ => hd x
    have h3 : U.card * d ≤ 2 * m * d := Nat.mul_le_mul_right d hU
    have h4 : (nb G U).card ≤ (nb G U \ A).card + A.card := by
      have := le_card_sdiff A (nb G U)
      omega
    nlinarith
  have hunion : ∀ U W, Tight U → Tight W → Tight (U ∪ W) := by
    intro U W hU hW
    have hu := hsmall U hU
    have hw := hsmall W hW
    have hc : (U ∪ W).card ≤ 2 * m := (card_union_le U W).trans (by omega)
    refine ⟨hc, le_antisymm (h _ hc) ?_⟩
    have h1 := h (U ∩ W) ((card_le_card inter_subset_left).trans (by omega))
    have h2 := sum_union_inter (s₁ := U) (s₂ := W) (f := r)
    have h3 : (nb G (U ∪ W) \ A).card + (nb G (U ∩ W) \ A).card
        ≤ (nb G U \ A).card + (nb G W \ A).card := by
      rw [← card_union_add_card_inter (nb G U \ A) (nb G W \ A), nb_union, union_sdiff_distrib]
      refine Nat.add_le_add_left (card_le_card ?_) _
      exact subset_inter (sdiff_subset_sdiff (nb_mono G inter_subset_left) le_rfl)
        (sdiff_subset_sdiff (nb_mono G inter_subset_right) le_rfl)
    have h4 := hU.2
    have h5 := hW.2
    omega
  have hex : ∀ y ∈ nb G {s} \ A, ∃ U, Tight U ∧ s ∉ U ∧ y ∈ nb G U := by
    intro y hy
    simp only [mem_sdiff, mem_nb, mem_singleton, exists_eq_left] at hy
    have h1 := hcon y hy.1 hy.2
    unfold Ext at h1
    push Not at h1
    obtain ⟨U, hU, hlt⟩ := h1
    have h2 := h U hU
    have h3 : nb G U \ insert y A = (nb G U \ A).erase y := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    rw [h3] at hlt
    by_cases hsU : s ∈ U
    · have h4 : ∑ x ∈ U, Function.update r s (r s - 1) x + 1 = ∑ x ∈ U, r x := by
        have h5 : ∑ x ∈ U.erase s, Function.update r s (r s - 1) x = ∑ x ∈ U.erase s, r x :=
          sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
        have h6 := add_sum_erase U (Function.update r s (r s - 1)) hsU
        have h7 := add_sum_erase U r hsU
        rw [Function.update_self] at h6
        omega
      have := pred_card_le_card_erase (s := nb G U \ A) (a := y)
      omega
    · have h4 : ∑ x ∈ U, Function.update r s (r s - 1) x = ∑ x ∈ U, r x :=
        sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hsU) _ _
      have hy' : y ∈ nb G U \ A := by
        by_contra hn
        rw [erase_eq_of_notMem hn] at hlt
        omega
      have := card_erase_of_mem hy'
      exact ⟨U, ⟨hU, by omega⟩, hsU, (mem_sdiff.1 hy').1⟩
  have key : ∀ S : Finset V, S ⊆ nb G {s} \ A → ∃ U, Tight U ∧ s ∉ U ∧ S ⊆ nb G U := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, ⟨by simp, by simp [nb]⟩, by simp, by simp⟩
    | insert y S _ ih =>
      intro hS
      obtain ⟨U, hU, hsU, hSU⟩ := ih ((subset_insert y S).trans hS)
      obtain ⟨W, hW, hsW, hyW⟩ := hex y (hS (mem_insert_self y S))
      refine ⟨U ∪ W, hunion U W hU hW, by simp [hsU, hsW], ?_⟩
      rw [nb_union]
      exact insert_subset (mem_union_right _ hyW) (hSU.trans subset_union_left)
  obtain ⟨U, hU, hsU, hsub⟩ := key _ le_rfl
  have hu := hsmall U hU
  have h1 := h (insert s U) ((card_insert_le s U).trans (by omega))
  rw [sum_insert hsU, insert_eq, nb_union, union_sdiff_distrib,
    union_eq_right.2 (fun y hy => mem_sdiff.2 ⟨hsub hy, (mem_sdiff.1 hy).2⟩)] at h1
  have := hU.2
  omega

/-- Growing a tree given by parent indices `par i < i` from an occupied root `s`
(Montgomery, Corollary 3.7). -/
private lemma Ext.grow {G : SimpleGraph V} {m d : ℕ} {A : Finset V} {r : V → ℕ} (h : Ext G m A r)
    (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) {s : V} (hsA : s ∈ A) (par : ℕ → ℕ)
    (hpar : ∀ i, 1 ≤ i → par i < i) (t : ℕ)
    (hs : ((Icc 1 t).filter fun i => par i = 0).card ≤ r s)
    (hr : ∀ x, x ∉ A → ∀ j, 1 ≤ j → ((Icc 1 t).filter fun i => par i = j).card ≤ r x)
    (hroom : A.card + t + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ φ : ℕ → V, φ 0 = s ∧ (∀ i ∈ Icc 1 t, φ i ∉ A) ∧ Set.InjOn φ (Icc 0 t : Finset ℕ) ∧
      (∀ i ∈ Icc 1 t, G.Adj (φ (par i)) (φ i)) ∧
      Ext G m (A ∪ (Icc 1 t).image φ)
        (fun x => r x - ((Icc 1 t).filter fun i => φ (par i) = x).card) := by
  classical
  -- grow the first `u` vertices
  suffices H : ∀ u ≤ t, ∃ φ : ℕ → V, φ 0 = s ∧ (∀ i ∈ Icc 1 u, φ i ∉ A) ∧
      Set.InjOn φ (Icc 0 u : Finset ℕ) ∧ (∀ i ∈ Icc 1 u, G.Adj (φ (par i)) (φ i)) ∧
      Ext G m (A ∪ (Icc 1 u).image φ)
        (fun x => r x - ((Icc 1 u).filter fun i => φ (par i) = x).card) from H t le_rfl
  intro u
  induction u with
  | zero => exact fun _ => ⟨fun _ => s, rfl, by simp, by simp, by simp, by simpa using h⟩
  | succ u ih =>
    intro hu
    obtain ⟨φ, h0, hA, hinj, hadj, hE⟩ := ih (by omega)
    have hpu : par (u + 1) ≤ u := Nat.lt_succ_iff.1 (hpar (u + 1) (by omega))
    have hIcc : Icc 1 (u + 1) = insert (u + 1) (Icc 1 u) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnot : u + 1 ∉ Icc 1 u := by simp
    have hchild : ((Icc 1 u).filter fun i => φ (par i) = φ (par (u + 1))).card <
        ((Icc 1 t).filter fun i => par i = par (u + 1)).card := by
      refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
      · rw [mem_filter, mem_Icc] at hi ⊢
        refine ⟨by omega, hinj ?_ ?_ hi.2⟩
        · have := hpar i hi.1.1
          simp only [coe_Icc, Set.mem_Icc]; omega
        · simp only [coe_Icc, Set.mem_Icc]; omega
      · have := hsub (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hu⟩, rfl⟩)
        exact hnot (mem_filter.1 this).1
    have hpos : 0 < r (φ (par (u + 1))) -
        ((Icc 1 u).filter fun i => φ (par i) = φ (par (u + 1))).card := by
      by_cases hp : par (u + 1) = 0
      · rw [hp] at hchild ⊢
        rw [h0] at hchild ⊢
        omega
      · have := hr (φ (par (u + 1))) (hA _ (mem_Icc.2 ⟨by omega, hpu⟩)) (par (u + 1)) (by omega)
        omega
    have hcard : (A ∪ (Icc 1 u).image φ).card ≤ A.card + u := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
      simp
    obtain ⟨y, hy, hyA, hyE⟩ := hE.add_leaf hG hm (d := d)
      (fun x => (Nat.sub_le _ _).trans (hd x)) hpos (by omega)
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hyA
    have hne : ∀ i ≤ u, φ i ≠ y := by
      intro i hi
      by_cases h' : i = 0
      · subst h'
        rw [h0]
        exact ne_of_mem_of_not_mem hsA hyA.1
      · exact hyA.2 i (mem_Icc.2 ⟨by omega, hi⟩)
    have hold : ∀ i ≤ u, Function.update φ (u + 1) y i = φ i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have hparold : ∀ i ∈ Icc 1 (u + 1), Function.update φ (u + 1) y (par i) = φ (par i) := by
      intro i hi
      rw [mem_Icc] at hi
      have := hpar i hi.1
      exact hold _ (by omega)
    refine ⟨Function.update φ (u + 1) y, by rw [hold 0 (by omega), h0], ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hIcc, mem_insert] at hi
      rcases hi with rfl | hi
      · rw [Function.update_self]
        exact hyA.1
      · rw [hold i (mem_Icc.1 hi).2]
        exact hA i hi
    · intro i hi j hj hij
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      rcases Nat.lt_or_ge u i with hi' | hi' <;> rcases Nat.lt_or_ge u j with hj' | hj'
      · omega
      · obtain rfl : i = u + 1 := by omega
        rw [Function.update_self, hold j hj'] at hij
        exact absurd hij.symm (hne j hj')
      · obtain rfl : j = u + 1 := by omega
        rw [Function.update_self, hold i hi'] at hij
        exact absurd hij (hne i hi')
      · rw [hold i hi', hold j hj'] at hij
        exact hinj (by simpa using hi') (by simpa using hj') hij
    · intro i hi
      rw [hparold i hi]
      rw [hIcc, mem_insert] at hi
      rcases hi with rfl | hi
      · rw [Function.update_self]
        exact hy
      · rw [hold i (mem_Icc.1 hi).2]
        exact hadj i hi
    · have h1 : A ∪ (Icc 1 (u + 1)).image (Function.update φ (u + 1) y) =
          insert y (A ∪ (Icc 1 u).image φ) := by
        rw [hIcc, image_insert, Function.update_self, union_insert,
          image_congr (g := φ) fun i hi => hold i (mem_Icc.1 hi).2]
      rw [h1]
      refine hyE.mono le_rfl fun x => ?_
      have h2 : ((Icc 1 (u + 1)).filter fun i => Function.update φ (u + 1) y (par i) = x) =
          (Icc 1 (u + 1)).filter fun i => φ (par i) = x :=
        filter_congr fun i hi => by rw [hparold i hi]
      rw [h2, hIcc, filter_insert]
      by_cases hx : φ (par (u + 1)) = x
      · subst hx
        rw [ite_eq_left rfl, card_insert_of_notMem (fun h' => hnot (mem_filter.1 h').1),
          Function.update_self]
        omega
      · rw [ite_eq_right hx, Function.update_of_ne (Ne.symm hx)]

/-- Keep only the subset `I` of the newly added vertices `N`. -/
private lemma Ext.prune_sub {G : SimpleGraph V} {m : ℕ} {A N I : Finset V} {r : V → ℕ} (π : V → V)
    (h : Ext G m (A ∪ N) (fun x => r x - (N.filter fun y => π y = x).card)) (hAN : Disjoint A N)
    (hπ : ∀ y ∈ N, G.Adj (π y) y) (hI : I ⊆ N) :
    Ext G m (A ∪ I) (fun x => r x - (I.filter fun y => π y = x).card) := by
  refine Ext.prune (B := N \ I) (r := fun x => r x - (N.filter fun y => π y = x).card) π ?_ ?_
    (fun y hy => hπ y (mem_sdiff.1 hy).1) fun x => ?_
  · rwa [union_assoc, union_sdiff_of_subset hI]
  · rw [disjoint_union_left]
    exact ⟨hAN.mono_right sdiff_subset, disjoint_sdiff⟩
  · have h1 : (N.filter fun y => π y = x).card =
        (I.filter fun y => π y = x).card + ((N \ I).filter fun y => π y = x).card := by
      rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset hI]
      exact disjoint_filter_filter disjoint_sdiff
    omega

/-- `Ext.grow` with the new vertices recorded as a set with a parent map. -/
private lemma Ext.grow' {G : SimpleGraph V} {m d : ℕ} {A : Finset V} {r : V → ℕ} (h : Ext G m A r)
    (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) {s : V} (hsA : s ∈ A) (par : ℕ → ℕ)
    (hpar : ∀ i, 1 ≤ i → par i < i) (t : ℕ)
    (hs : ((Icc 1 t).filter fun i => par i = 0).card ≤ r s)
    (hr : ∀ x, x ∉ A → ∀ j, 1 ≤ j → ((Icc 1 t).filter fun i => par i = j).card ≤ r x)
    (hroom : A.card + t + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ (φ : ℕ → V) (π : V → V), φ 0 = s ∧ Set.InjOn φ (Icc 0 t : Finset ℕ) ∧
      Disjoint A ((Icc 1 t).image φ) ∧ (∀ i ∈ Icc 1 t, π (φ i) = φ (par i)) ∧
      (∀ y ∈ (Icc 1 t).image φ, G.Adj (π y) y) ∧
      Ext G m (A ∪ (Icc 1 t).image φ)
        (fun x => r x - (((Icc 1 t).image φ).filter fun y => π y = x).card) := by
  classical
  obtain ⟨φ, h0, hA, hinj, hadj, hE⟩ := h.grow hG hm hd hsA par hpar t hs hr hroom
  have hinj' : Set.InjOn φ (Icc 1 t : Finset ℕ) := hinj.mono (by
    intro i hi
    simp only [coe_Icc, Set.mem_Icc] at hi ⊢
    omega)
  let π : V → V := fun y => φ (par (Function.invFunOn φ (Icc 1 t : Finset ℕ) y))
  have hπ : ∀ i ∈ Icc 1 t, π (φ i) = φ (par i) := fun i hi =>
    congrArg (fun j => φ (par j)) (hinj'.leftInvOn_invFunOn (mem_coe.2 hi))
  refine ⟨φ, π, h0, hinj, ?_, hπ, ?_, hE.mono le_rfl fun x => ?_⟩
  · rw [disjoint_right]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact hA i hi
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [hπ i hi]
    exact hadj i hi
  · refine Nat.sub_le_sub_left ?_ _
    rw [filter_image, card_image_of_injOn (hinj'.mono (coe_subset.2 (filter_subset _ _)))]
    exact card_le_card fun i hi => by
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, by rw [hπ i hi.1]; exact hi.2⟩

/-- Size of the first `h` levels of the `D`-ary heap. -/
private def lev (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => D * lev D h + 1

private lemma lev_succ' (D h : ℕ) : lev D (h + 1) = lev D h + D ^ h := by
  induction h with
  | zero => simp [lev]
  | succ h ih =>
    have e1 : lev D (h + 1 + 1) = D * lev D (h + 1) + 1 := rfl
    have e2 : lev D (h + 1) = D * lev D h + 1 := rfl
    have e3 : D * lev D (h + 1) = D * lev D h + D * D ^ h := by rw [ih, mul_add]
    rw [e1, e3, pow_succ, mul_comm (D ^ h) D]
    linarith

/-- Parent index: a path of length `p` followed by a `D`-ary heap. -/
private def hpar (p D i : ℕ) : ℕ := if i ≤ p then i - 1 else p + (i - p - 1) / D

private lemma hpar_lt (p D i : ℕ) (hi : 1 ≤ i) : hpar p D i < i := by
  unfold hpar
  split_ifs with h
  · omega
  · have := Nat.div_le_self (i - p - 1) D
    omega

private lemma hpar_card {p D : ℕ} (hD : 0 < D) (t j : ℕ) :
    ((Icc 1 t).filter fun i => hpar p D i = j).card ≤ D := by
  by_cases hj : j < p
  · refine le_trans (card_le_card (t := {j + 1}) fun i hi => ?_)
      (by simpa using Nat.succ_le_of_lt hD)
    rw [mem_filter, mem_Icc] at hi
    have := hi.2
    unfold hpar at this
    rw [mem_singleton]
    split_ifs at this
    · omega
    · have h3 := (Nat.le_add_right p ((i - p - 1) / D)).trans_eq this
      omega
  · refine le_trans (card_le_card (t := Ico (p + 1 + D * (j - p)) (p + 1 + D * (j - p) + D))
      fun i hi => ?_) (by simp)
    rw [mem_filter, mem_Icc] at hi
    have h2 := hi.2
    unfold hpar at h2
    rw [mem_Ico]
    split_ifs at h2 with h
    · omega
    · have h3 : (i - p - 1) / D = j - p := by omega
      have h4 := Nat.div_add_mod (i - p - 1) D
      have h5 := Nat.mod_lt (i - p - 1) hD
      rw [h3] at h4
      omega

/-- The index path from the root to a heap node in level `h`. -/
private lemma index_path {p D : ℕ} (hD : 0 < D) (h c : ℕ) (hc : lev D h ≤ c)
    (hc' : c < lev D (h + 1)) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ f (p + h) = p + c ∧
      ∀ k < p + h, 1 ≤ f (k + 1) ∧ hpar p D (f (k + 1)) = f k := by
  induction h generalizing c with
  | zero =>
    have : c = 0 := by simp [lev] at hc'; omega
    subst this
    refine ⟨id, rfl, rfl, fun k hk => ⟨by simp, ?_⟩⟩
    simp only [hpar, id]
    rw [ite_eq_left (by omega)]
    omega
  | succ h ih =>
    have h1 : lev D h ≤ (c - 1) / D := by
      rw [Nat.le_div_iff_mul_le hD, mul_comm]
      rw [lev] at hc
      omega
    have h2 : (c - 1) / D < lev D (h + 1) := by
      rw [Nat.div_lt_iff_lt_mul hD, mul_comm]
      rw [lev] at hc'
      have : 1 ≤ lev D (h + 1) := by rw [lev]; omega
      have := Nat.mul_le_mul hD this
      omega
    obtain ⟨f, f0, fh, hf⟩ := ih _ h1 h2
    have hc1 : 1 ≤ c := le_trans (by rw [lev]; omega) hc
    refine ⟨fun k => if k ≤ p + h then f k else p + c, by simp [f0], ?_, fun k hk => ?_⟩
    · simp only
      rw [ite_eq_right (by omega)]
    · simp only
      by_cases hk' : k < p + h
      · rw [ite_eq_left (show k + 1 ≤ p + h by omega), ite_eq_left (show k ≤ p + h by omega)]
        exact hf k hk'
      · obtain rfl : k = p + h := by omega
        rw [ite_eq_right (by omega), ite_eq_left le_rfl, fh]
        refine ⟨by omega, ?_⟩
        rw [hpar, ite_eq_right (by omega)]
        congr 2
        omega

/-- Connecting two occupied vertices by a path of length `p + 2 * h + 1` through free vertices,
keeping extendability (Montgomery, Lemma 3.10 and Corollary 3.12). -/
private theorem Ext.connect {G : SimpleGraph V} {m d D h p : ℕ} {A : Finset V} {r : V → ℕ}
    (hE : Ext G m A r) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 0 < D)
    (hDm : m ≤ D ^ h) {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hra : D ≤ r a)
    (hrb : D ≤ r b) (hr : ∀ x, x ∉ A → D ≤ r x)
    (hroom : A.card + p + 2 * lev D h + 2 * d * m + 5 * m ≤ Fintype.card V) :
    ∃ P : ℕ → V, P 0 = a ∧ P (p + 2 * h + 1) = b ∧
      Set.InjOn P (Icc 0 (p + 2 * h + 1) : Finset ℕ) ∧
      (∀ k < p + 2 * h + 1, G.Adj (P k) (P (k + 1))) ∧
      (∀ k ∈ Ioo 0 (p + 2 * h + 1), P k ∉ A) ∧
      Ext G m (A ∪ (Ioo 0 (p + 2 * h + 1)).image P)
        (fun x => r x - if x ∈ (Icc 0 (p + 2 * h + 1)).image P then 1 else 0) := by
  classical
  have hlev := lev_succ' D h
  -- the two trees
  obtain ⟨φ, π₁, h01, inj1, dis1, hπ1, adj1, hE1⟩ := hE.grow' hG hm hd ha (hpar p D)
    (fun i hi => hpar_lt p D i hi) (p + lev D h + m - 1) ((hpar_card hD _ _).trans hra)
    (fun x hx j _ => (hpar_card hD _ _).trans (hr x hx)) (by omega)
  set N₁ := (Icc 1 (p + lev D h + m - 1)).image φ with hN1
  have hA1 : ∀ i ≤ p + lev D h + m - 1, φ i ∈ A ∪ N₁ := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact mem_union_left _ (h01 ▸ ha)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 ⟨by omega, hi⟩))
  have hπmem : ∀ y ∈ N₁, π₁ y = a ∨ π₁ y ∈ N₁ := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [hπ1 i hi]
    rw [mem_Icc] at hi
    have hlt := hpar_lt p D i hi.1
    by_cases h0 : hpar p D i = 0
    · rw [h0, h01]
      exact Or.inl rfl
    · exact Or.inr (mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩))
  have hzero : ∀ x, x ≠ a → x ∉ N₁ → (N₁.filter fun y => π₁ y = x).card = 0 := by
    intro x hxa hx
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro y hy rfl
    rcases hπmem y hy with h' | h'
    · exact hxa h'
    · exact hx h'
  have hcard1 : (A ∪ N₁).card ≤ A.card + (p + lev D h + m - 1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
  have hbN : b ∉ N₁ := disjoint_left.1 dis1 hb
  obtain ⟨ψ, π₂, h02, inj2, dis2, hπ2, adj2, hE2⟩ := hE1.grow' hG hm
    (fun x => (Nat.sub_le _ _).trans (hd x)) (mem_union_left _ hb) (hpar 0 D)
    (fun i hi => hpar_lt 0 D i hi) (lev D h + m - 1)
    ((hpar_card hD _ _).trans (by simp only [hzero b (Ne.symm hab) hbN]; exact hrb))
    (fun x hx j _ => (hpar_card hD _ _).trans (by
      rw [mem_union, not_or] at hx
      simp only [hzero x (fun h' => hx.1 (h' ▸ ha)) hx.2]
      exact hr x hx.1)) (by omega)
  set N₂ := (Icc 1 (lev D h + m - 1)).image ψ with hN2
  have hφψ : ∀ i ≤ p + lev D h + m - 1, ∀ j ≤ lev D h + m - 1, φ i ≠ ψ j := by
    intro i hi j hj hij
    by_cases h0 : j = 0
    · subst h0
      rw [h02] at hij
      by_cases h0' : i = 0
      · subst h0'
        exact hab (h01 ▸ hij)
      · exact hbN (hij ▸ mem_image_of_mem _ (mem_Icc.2 ⟨by omega, hi⟩))
    · exact disjoint_left.1 dis2 (hA1 i hi) (hij ▸ mem_image_of_mem _ (mem_Icc.2 ⟨by omega, hj⟩))
  -- an edge between the two last levels
  obtain ⟨x, hx, y, hy, hxy⟩ := hG ((range m).image fun c => φ (p + (lev D h + c)))
    ((range m).image fun c => ψ (0 + (lev D h + c)))
    (by
      rw [card_image_of_injOn, card_range]
      intro c hc c' hc' hcc
      simp only [coe_range, Set.mem_Iio] at hc hc'
      have := inj1 (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hcc
      omega)
    (by
      rw [card_image_of_injOn, card_range]
      intro c hc c' hc' hcc
      simp only [coe_range, Set.mem_Iio] at hc hc'
      have := inj2 (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hcc
      omega)
    (by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
      obtain ⟨c', hc', h'⟩ := mem_image.1 hz'
      rw [mem_range] at hc hc'
      exact hφψ _ (by omega) _ (by omega) h'.symm)
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
  obtain ⟨c', hc', rfl⟩ := mem_image.1 hy
  rw [mem_range] at hc hc'
  obtain ⟨f, f0, fh, hf⟩ := index_path (p := p) hD h (lev D h + c) (by omega) (by omega)
  obtain ⟨g, g0, gh, hg⟩ := index_path (p := 0) hD h (lev D h + c') (by omega) (by omega)
  have fmono : ∀ j ≤ p + h, ∀ i < j, f i < f j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj i hi
      have h1 := hf j (by omega)
      have h2 := hpar_lt p D _ h1.1
      rcases Nat.lt_or_ge i j with hij | hij
      · have := ih (by omega) i hij
        omega
      · obtain rfl : i = j := by omega
        omega
  have gmono : ∀ j ≤ h, ∀ i < j, g i < g j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj i hi
      have h1 := hg j (by omega)
      have h2 := hpar_lt 0 D _ h1.1
      rcases Nat.lt_or_ge i j with hij | hij
      · have := ih (by omega) i hij
        omega
      · obtain rfl : i = j := by omega
        omega
  rw [zero_add] at gh
  have fle : ∀ i ≤ p + h, f i ≤ p + lev D h + m - 1 := by
    intro i hi
    rcases Nat.lt_or_ge i (p + h) with hi' | hi'
    · have := fmono _ le_rfl i hi'
      omega
    · obtain rfl : i = p + h := by omega
      omega
  have gle : ∀ i ≤ h, g i ≤ lev D h + m - 1 := by
    intro i hi
    rcases Nat.lt_or_ge i h with hi' | hi'
    · have := gmono _ le_rfl i hi'
      omega
    · obtain rfl : i = h := by omega
      omega
  have fpos : ∀ i ≤ p + h, 1 ≤ i → 1 ≤ f i := fun i hi hi' => by
    have := fmono i hi 0 hi'
    omega
  have gpos : ∀ i ≤ h, 1 ≤ i → 1 ≤ g i := fun i hi hi' => by
    have := gmono i hi 0 hi'
    omega
  have finj : ∀ i ≤ p + h, ∀ j ≤ p + h, φ (f i) = φ (f j) → i = j := by
    intro i hi j hj hij
    have h1 := inj1 (by simpa using fle i hi) (by simpa using fle j hj) hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := fmono j hj i h2
      omega
    · exact h2
    · have := fmono i hi j h2
      omega
  have ginj : ∀ i ≤ h, ∀ j ≤ h, ψ (g i) = ψ (g j) → i = j := by
    intro i hi j hj hij
    have h1 := inj2 (by simpa using gle i hi) (by simpa using gle j hj) hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := gmono j hj i h2
      omega
    · exact h2
    · have := gmono i hi j h2
      omega
  have fN : ∀ i ≤ p + h, 1 ≤ i → φ (f i) ∈ N₁ := fun i hi hi' =>
    mem_image_of_mem _ (mem_Icc.2 ⟨fpos i hi hi', fle i hi⟩)
  have gN : ∀ i ≤ h, 1 ≤ i → ψ (g i) ∈ N₂ := fun i hi hi' =>
    mem_image_of_mem _ (mem_Icc.2 ⟨gpos i hi hi', gle i hi⟩)
  have N12 : ∀ y ∈ N₂, y ∉ N₁ := fun y hy hy' =>
    disjoint_left.1 dis2 (mem_union_right _ hy') hy
  -- the path
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → V, (∀ k ≤ p + h, P k = φ (f k)) ∧
      ∀ k, p + h < k → P k = ψ (g (p + 2 * h + 1 - k)) :=
    ⟨fun k => if k ≤ p + h then φ (f k) else ψ (g (p + 2 * h + 1 - k)),
      fun k hk => ite_eq_left hk, fun k hk => ite_eq_right (by omega)⟩
  have hPinj : Set.InjOn P (Icc 0 (p + 2 * h + 1) : Finset ℕ) := by
    intro i hi j hj hij
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_or_ge (p + h) i with hi' | hi' <;> rcases Nat.lt_or_ge (p + h) j with hj' | hj'
    · rw [hP2 i hi', hP2 j hj'] at hij
      have := ginj _ (by omega) _ (by omega) hij
      omega
    · rw [hP2 i hi', hP1 j hj'] at hij
      exact absurd hij.symm (hφψ _ (fle j hj') _ (gle _ (by omega)))
    · rw [hP1 i hi', hP2 j hj'] at hij
      exact absurd hij (hφψ _ (fle i hi') _ (gle _ (by omega)))
    · rw [hP1 i hi', hP1 j hj'] at hij
      exact finj i hi' j hj' hij
  -- the combined parent map
  let π : V → V := fun y => if y ∈ N₁ then π₁ y else π₂ y
  have πa : ∀ k, 1 ≤ k → k ≤ p + h → π (P k) = P (k - 1) := by
    intro k hk hk'
    rw [hP1 k hk', hP1 (k - 1) (by omega)]
    simp only [π]
    rw [ite_eq_left (fN k hk' hk), hπ1 _ (mem_Icc.2 ⟨fpos k hk' hk, fle k hk'⟩)]
    have := (hf (k - 1) (by omega)).2
    rw [Nat.sub_add_cancel hk] at this
    rw [this]
  have πb : ∀ k, p + h < k → k < p + 2 * h + 1 → π (P k) = P (k + 1) := by
    intro k hk hk'
    rw [hP2 k hk, hP2 (k + 1) (by omega)]
    simp only [π]
    rw [ite_eq_right (N12 _ (gN _ (by omega) (by omega))),
      hπ2 _ (mem_Icc.2 ⟨gpos _ (by omega) (by omega), gle _ (by omega)⟩)]
    have := (hg (p + 2 * h + 1 - (k + 1)) (by omega)).2
    rw [show p + 2 * h + 1 - (k + 1) + 1 = p + 2 * h + 1 - k by omega] at this
    rw [this]
  have hπadj : ∀ y ∈ N₁ ∪ N₂, G.Adj (π y) y := by
    intro y hy
    simp only [π]
    split_ifs with h1
    · exact adj1 y h1
    · exact adj2 y ((mem_union.1 hy).resolve_left h1)
  have hmem : ∀ k ∈ Ioo 0 (p + 2 * h + 1), P k ∈ N₁ ∪ N₂ := by
    intro k hk
    rw [mem_Ioo] at hk
    rcases Nat.lt_or_ge (p + h) k with hk' | hk'
    · rw [hP2 k hk']
      exact mem_union_right _ (gN _ (by omega) (by omega))
    · rw [hP1 k hk']
      exact mem_union_left _ (fN k hk' hk.1)
  have hAN : Disjoint A (N₁ ∪ N₂) :=
    disjoint_union_right.2 ⟨dis1, dis2.mono_left subset_union_left⟩
  have hEN : Ext G m (A ∪ (N₁ ∪ N₂))
      (fun x => r x - ((N₁ ∪ N₂).filter fun y => π y = x).card) := by
    rw [← union_assoc]
    refine hE2.mono le_rfl fun x => ?_
    have h1 : ((N₁ ∪ N₂).filter fun y => π y = x) =
        (N₁.filter fun y => π₁ y = x) ∪ (N₂.filter fun y => π₂ y = x) := by
      rw [filter_union]
      congr 1
      · exact filter_congr fun y hy => by simp only [π, ite_eq_left hy]
      · exact filter_congr fun y hy => by simp only [π, ite_eq_right (N12 y hy)]
    rw [h1, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.2
      fun y hy hy' => N12 y hy' hy))]
    omega
  refine ⟨P, by rw [hP1 0 (by omega), f0, h01], ?_, hPinj, ?_, ?_, ?_⟩
  · rw [hP2 _ (by omega), Nat.sub_self, g0, h02]
  · intro k hk
    rcases lt_trichotomy k (p + h) with hk' | hk' | hk'
    · have h1 := hπadj _ (hmem (k + 1) (mem_Ioo.2 ⟨by omega, by omega⟩))
      rwa [πa (k + 1) (by omega) (by omega), Nat.add_sub_cancel] at h1
    · subst hk'
      rw [hP1 _ le_rfl, hP2 _ (by omega), fh,
        show p + 2 * h + 1 - (p + h + 1) = h by omega, gh]
      exact hxy
    · have h1 := hπadj _ (hmem k (mem_Ioo.2 ⟨by omega, by omega⟩))
      rw [πb k hk' hk] at h1
      exact h1.symm
  · exact fun k hk => disjoint_right.1 hAN (hmem k hk)
  · refine (hEN.prune_sub π hAN hπadj (I := (Ioo 0 (p + 2 * h + 1)).image P) (fun y hy => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact hmem k hk)).mono le_rfl fun x => Nat.sub_le_sub_left ?_ _
    split_ifs with hx
    · refine card_le_one.2 fun y hy z hz => ?_
      rw [mem_filter] at hy hz
      obtain ⟨⟨i, hi, rfl⟩, hyx⟩ := And.imp_left mem_image.1 hy
      obtain ⟨⟨j, hj, rfl⟩, hzx⟩ := And.imp_left mem_image.1 hz
      rw [mem_Ioo] at hi hj
      have hIc : ∀ k ≤ p + 2 * h + 1, k ∈ ((Icc 0 (p + 2 * h + 1) : Finset ℕ) : Set ℕ) :=
        fun k hk => by simpa using hk
      rcases Nat.lt_or_ge (p + h) i with hi' | hi' <;>
        rcases Nat.lt_or_ge (p + h) j with hj' | hj'
      · rw [πb i hi' hi.2] at hyx
        rw [πb j hj' hj.2] at hzx
        have := hPinj (hIc _ (by omega)) (hIc _ (by omega)) (hyx.trans hzx.symm)
        rw [show i = j by omega]
      · rw [πb i hi' hi.2] at hyx
        rw [πa j hj.1 hj'] at hzx
        have := hPinj (hIc _ (by omega)) (hIc _ (by omega)) (hyx.trans hzx.symm)
        omega
      · rw [πa i hi.1 hi'] at hyx
        rw [πb j hj' hj.2] at hzx
        have := hPinj (hIc _ (by omega)) (hIc _ (by omega)) (hyx.trans hzx.symm)
        omega
      · rw [πa i hi.1 hi'] at hyx
        rw [πa j hj.1 hj'] at hzx
        have := hPinj (hIc _ (by omega)) (hIc _ (by omega)) (hyx.trans hzx.symm)
        rw [show i = j by omega]
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      rintro y hy rfl
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [mem_Ioo] at hi
      apply hx
      rcases Nat.lt_or_ge (p + h) i with hi' | hi'
      · rw [πb i hi' hi.2]
        exact mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩)
      · rw [πa i hi.1 hi']
        exact mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩)
end ExtPart

/-! ### Connecting two sets -/

section MultiPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pendant state: `N` is the set of added vertices and `π` their parent map. -/
private def Pend (G : SimpleGraph V) (m : ℕ) (A N : Finset V) (r : V → ℕ) (π : V → V) : Prop :=
  Disjoint A N ∧ (∀ y ∈ N, G.Adj (π y) y) ∧
    Ext G m (A ∪ N) (fun x => r x - (N.filter fun y => π y = x).card)

private lemma Pend.sub {G : SimpleGraph V} {m : ℕ} {A N I : Finset V} {r : V → ℕ} {π : V → V}
    (h : Pend G m A N r π) (hI : I ⊆ N) : Pend G m A I r π :=
  ⟨h.1.mono_right hI, fun y hy => h.2.1 y (hI hy), h.2.2.prune_sub π h.1 h.2.1 hI⟩

/-- Adding a tree to a pendant state. -/
private lemma Pend.grow {G : SimpleGraph V} {m d : ℕ} {A N : Finset V} {r : V → ℕ} {π : V → V}
    (h : Pend G m A N r π) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) {s : V}
    (hs : s ∈ A ∪ N) (par : ℕ → ℕ) (hpar : ∀ i, 1 ≤ i → par i < i) (t : ℕ)
    (hN : ∀ y ∈ N, π y ∈ A ∪ N)
    (hsr : ((Icc 1 t).filter fun i => par i = 0).card + (N.filter fun y => π y = s).card ≤ r s)
    (hr : ∀ x, x ∉ A → ∀ j, 1 ≤ j → ((Icc 1 t).filter fun i => par i = j).card ≤ r x)
    (hroom : (A ∪ N).card + t + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ (φ : ℕ → V) (π' : V → V), φ 0 = s ∧ Set.InjOn φ (Icc 0 t : Finset ℕ) ∧
      Disjoint (A ∪ N) ((Icc 1 t).image φ) ∧ (∀ i ∈ Icc 1 t, π' (φ i) = φ (par i)) ∧
      (∀ y ∈ N, π' y = π y) ∧ Pend G m A (N ∪ (Icc 1 t).image φ) r π' ∧
      ∀ y ∈ N ∪ (Icc 1 t).image φ, π' y ∈ A ∪ (N ∪ (Icc 1 t).image φ) := by
  classical
  obtain ⟨φ, π₂, h0, inj, dis, hπ, adj, hE⟩ := h.2.2.grow' hG hm
    (fun x => (Nat.sub_le _ _).trans (hd x)) hs par hpar t (by omega)
    (fun x hx j hj => by
      rw [mem_union, not_or] at hx
      have h1 : (N.filter fun y => π y = x).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro y hy rfl
        rcases mem_union.1 (hN y hy) with h' | h'
        · exact hx.1 h'
        · exact hx.2 h'
      simp only [h1]
      exact hr x hx.1 j hj) hroom
  set M := (Icc 1 t).image φ with hM
  have hMN : ∀ y ∈ M, y ∉ N := fun y hy hy' =>
    disjoint_left.1 dis (mem_union_right _ hy') hy
  let π' : V → V := fun y => if y ∈ N then π y else π₂ y
  have e1 : ∀ y ∈ N, π' y = π y := fun y hy => ite_eq_left hy
  have e2 : ∀ y ∈ M, π' y = π₂ y := fun y hy => ite_eq_right (hMN y hy)
  have e3 : ∀ i ∈ Icc 1 t, π' (φ i) = φ (par i) := fun i hi => by
    rw [e2 _ (mem_image_of_mem _ hi), hπ i hi]
  refine ⟨φ, π', h0, inj, dis, e3, e1, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact disjoint_union_right.2 ⟨h.1, dis.mono_left subset_union_left⟩
  · intro y hy
    rcases mem_union.1 hy with hy | hy
    · rw [e1 y hy]
      exact h.2.1 y hy
    · rw [e2 y hy]
      exact adj y hy
  · rw [← union_assoc]
    refine hE.mono le_rfl fun x => ?_
    have h1 : ((N ∪ M).filter fun y => π' y = x) =
        (N.filter fun y => π y = x) ∪ (M.filter fun y => π₂ y = x) := by
      rw [filter_union]
      congr 1
      · exact filter_congr fun y hy => by rw [e1 y hy]
      · exact filter_congr fun y hy => by rw [e2 y hy]
    rw [h1, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.2
      fun y hy hy' => hMN y hy' hy))]
    omega
  · intro y hy
    rcases mem_union.1 hy with hy | hy
    · rw [e1 y hy, ← union_assoc]
      exact mem_union_left _ (hN y hy)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [e3 i hi]
      rw [mem_Icc] at hi
      by_cases hz : par i = 0
      · rw [hz, h0, ← union_assoc]
        exact mem_union_left _ hs
      · have := hpar i hi.1
        exact mem_union_right _ (mem_union_right _
          (mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩)))

/-- Growing full `D`-ary heaps of depth `h` from every vertex of a set `Z` of occupied vertices. -/
private lemma Pend.forest {G : SimpleGraph V} {m d D h : ℕ} {A N : Finset V} {r : V → ℕ} {π : V → V}
    (hP : Pend G m A N r π) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 0 < D)
    (hN : ∀ y ∈ N, π y ∈ A ∪ N) (Z : Finset V) (hZ : Z ⊆ A ∪ N)
    (hZr : ∀ z ∈ Z, D + (N.filter fun y => π y = z).card ≤ r z) (hr : ∀ x, x ∉ A → D ≤ r x)
    (hroom : (A ∪ N).card + Z.card * (lev D (h + 1) - 1) + 2 * d * m + 3 * m
      ≤ Fintype.card V) :
    ∃ (F : Finset V) (π' : V → V) (φ : V → ℕ → V), Disjoint (A ∪ N) F ∧
      F.card ≤ Z.card * (lev D (h + 1) - 1) ∧ (∀ y ∈ N, π' y = π y) ∧
      Pend G m A (N ∪ F) r π' ∧ (∀ y ∈ N ∪ F, π' y ∈ A ∪ (N ∪ F)) ∧
      (∀ y ∈ F, π' y ∈ Z ∪ F) ∧
      (∀ z ∈ Z, φ z 0 = z ∧ (∀ i ∈ Icc 1 (lev D (h + 1) - 1), φ z i ∈ F ∧
        π' (φ z i) = φ z (hpar 0 D i)) ∧
        Set.InjOn (φ z) (Icc 0 (lev D (h + 1) - 1) : Finset ℕ)) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∀ i ∈ Icc 0 (lev D (h + 1) - 1),
        ∀ j ∈ Icc 0 (lev D (h + 1) - 1), φ z i ≠ φ z' j := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨∅, π, fun z _ => z, by simp, by simp, by simp, by simpa using hP, by simpa using hN,
      by simp, by simp, by simp⟩
  | insert z Z hz ih =>
    have hcZ : (insert z Z).card = Z.card + 1 := card_insert_of_notMem hz
    rw [hcZ, add_mul, one_mul] at hroom
    obtain ⟨F, π', φ, dF, cF, e1, hP', hN', hF, hφ, hcross⟩ := ih
      ((subset_insert z Z).trans hZ) (fun x hx => hZr x (mem_insert_of_mem hx)) (by omega)
    set t := lev D (h + 1) - 1 with ht
    have hzAN : z ∈ A ∪ N := hZ (mem_insert_self z Z)
    have hzF : z ∉ F := disjoint_left.1 dF hzAN
    have hc0 : ((N ∪ F).filter fun y => π' y = z).card = (N.filter fun y => π y = z).card := by
      congr 1
      ext y
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hy | hy, hyz⟩
        · exact ⟨hy, by rw [← e1 y hy, hyz]⟩
        · rcases mem_union.1 (hF y hy) with h' | h'
          · exact absurd (hyz ▸ h') hz
          · exact absurd (hyz ▸ h') hzF
      · rintro ⟨hy, hyz⟩
        exact ⟨Or.inl hy, by rw [e1 y hy, hyz]⟩
    have hcANF : (A ∪ (N ∪ F)).card ≤ (A ∪ N).card + Z.card * t := by
      rw [← union_assoc]
      exact (card_union_le _ _).trans (Nat.add_le_add_left cF _)
    obtain ⟨ψ, π₂, h0, inj, dis, hπ, e2, hP2, hN2⟩ := hP'.grow hG hm hd
      (by rw [← union_assoc]; exact mem_union_left _ hzAN) (hpar 0 D)
      (fun i hi => hpar_lt 0 D i hi) t hN'
      (by
        rw [hc0]
        exact (Nat.add_le_add_right (hpar_card hD _ _) _).trans (hZr z (mem_insert_self z Z)))
      (fun x hx j _ => (hpar_card hD _ _).trans (hr x hx)) (by omega)
    set M := (Icc 1 t).image ψ with hM
    have dM : Disjoint (A ∪ N ∪ F) M := by rwa [union_assoc]
    have hψM : ∀ i ∈ Icc 1 t, ψ i ∈ M := fun i hi => mem_image_of_mem _ hi
    have hold : ∀ z' ∈ Z, ∀ j ∈ Icc 0 t, φ z' j ∈ A ∪ N ∪ F := by
      intro z' hz' j hj
      rw [mem_Icc] at hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [(hφ z' hz').1]
        exact mem_union_left _ (hZ (mem_insert_of_mem hz'))
      · exact mem_union_right _ ((hφ z' hz').2.1 j (mem_Icc.2 ⟨by omega, hj.2⟩)).1
    have hne : ∀ z' ∈ Z, ∀ i ∈ Icc 0 t, ∀ j ∈ Icc 0 t, ψ i ≠ φ z' j := by
      intro z' hz' i hi j hj hij
      by_cases hi0 : i = 0
      · subst hi0
        rw [h0] at hij
        rw [mem_Icc] at hj
        by_cases hj0 : j = 0
        · subst hj0
          rw [(hφ z' hz').1] at hij
          exact hz (hij ▸ hz')
        · exact hzF (hij ▸ ((hφ z' hz').2.1 j (mem_Icc.2 ⟨by omega, hj.2⟩)).1)
      · rw [mem_Icc] at hi
        exact disjoint_left.1 dM (hold z' hz' j hj)
          (hij ▸ hψM i (mem_Icc.2 ⟨by omega, hi.2⟩))
    have hupd : ∀ z' ∈ Z, Function.update φ z ψ z' = φ z' := fun z' hz' =>
      Function.update_of_ne (ne_of_mem_of_not_mem hz' hz) _ _
    refine ⟨F ∪ M, π₂, Function.update φ z ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact disjoint_union_right.2 ⟨dF, dM.mono_left subset_union_left⟩
    · rw [hcZ, add_mul, one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add cF (card_image_le.trans (by simp)))
    · intro y hy
      rw [e2 y (mem_union_left _ hy), e1 y hy]
    · rwa [← union_assoc]
    · intro y hy
      rw [← union_assoc N F M] at hy ⊢
      exact hN2 y hy
    · intro y hy
      rcases mem_union.1 hy with hy | hy
      · rw [e2 y (mem_union_right _ hy)]
        rcases mem_union.1 (hF y hy) with h' | h'
        · exact mem_union_left _ (mem_insert_of_mem h')
        · exact mem_union_right _ (mem_union_left _ h')
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        rw [hπ i hi]
        rw [mem_Icc] at hi
        by_cases hp0 : hpar 0 D i = 0
        · rw [hp0, h0]
          exact mem_union_left _ (mem_insert_self z Z)
        · have := hpar_lt 0 D i hi.1
          exact mem_union_right _ (mem_union_right _ (hψM _ (mem_Icc.2 ⟨by omega, by omega⟩)))
    · intro z' hz'
      rcases mem_insert.1 hz' with rfl | hz'
      · rw [Function.update_self]
        exact ⟨h0, fun i hi => ⟨mem_union_right _ (hψM i hi), hπ i hi⟩, inj⟩
      · rw [hupd z' hz']
        refine ⟨(hφ z' hz').1, fun i hi => ?_, (hφ z' hz').2.2⟩
        obtain ⟨h1, h2⟩ := (hφ z' hz').2.1 i hi
        exact ⟨mem_union_left _ h1, by rw [e2 _ (mem_union_right _ h1), h2]⟩
    · intro z₁ hz₁ z₂ hz₂ h12 i hi j hj
      rcases mem_insert.1 hz₁ with rfl | g₁ <;> rcases mem_insert.1 hz₂ with rfl | g₂
      · exact absurd rfl h12
      · rw [Function.update_self, hupd z₂ g₂]
        exact hne z₂ g₂ i hi j hj
      · rw [Function.update_self, hupd z₁ g₁]
        exact fun h' => hne z₁ g₁ j hj i hi h'.symm
      · rw [hupd z₁ g₁, hupd z₂ g₂]
        exact hcross z₁ g₁ z₂ g₂ h12 i hi j hj

/-- Connecting some `z ∈ Z` to some `x ∈ X` by a path of length `2 * h + 1` through new vertices,
kept in pendant form: the edge `P h -- P (h + 1)` is the one missing from the working subgraph. -/
private theorem Pend.connect {G : SimpleGraph V} {m d D h : ℕ} {A N : Finset V} {r : V → ℕ}
    {π : V → V}
    (hP : Pend G m A N r π) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 0 < D)
    (hN : ∀ y ∈ N, π y ∈ A ∪ N) {Z X : Finset V} (hZ : Z ⊆ A ∪ N) (hX : X ⊆ A ∪ N)
    (hZX : Disjoint Z X) (hZm : m ≤ Z.card * D ^ h) (hXm : m ≤ X.card * D ^ h)
    (hZr : ∀ z ∈ Z ∪ X, D + (N.filter fun y => π y = z).card ≤ r z) (hr : ∀ x, x ∉ A → D ≤ r x)
    (hroom : (A ∪ N).card + (Z.card + X.card) * (lev D (h + 1) - 1) + 2 * d * m + 3 * m
      ≤ Fintype.card V) :
    ∃ z ∈ Z, ∃ x ∈ X, ∃ (P : ℕ → V) (π' : V → V), P 0 = z ∧ P (2 * h + 1) = x ∧
      Set.InjOn P (Icc 0 (2 * h + 1) : Finset ℕ) ∧
      (∀ k < 2 * h + 1, G.Adj (P k) (P (k + 1))) ∧
      (∀ k ∈ Ioo 0 (2 * h + 1), P k ∉ A ∪ N) ∧
      (∀ k, 1 ≤ k → k ≤ h → π' (P k) = P (k - 1)) ∧
      (∀ k, h < k → k < 2 * h + 1 → π' (P k) = P (k + 1)) ∧ (∀ y ∈ N, π' y = π y) ∧
      Pend G m A (N ∪ (Ioo 0 (2 * h + 1)).image P) r π' := by
  classical
  have hlev := lev_succ' D h
  have hpow : 0 < D ^ h := Nat.pow_pos hD
  obtain ⟨F, π', φ, dF, cF, e1, hP', hN', hF, hφ, hcross⟩ := hP.forest (h := h) hG hm hd hD hN
    (Z ∪ X) (union_subset hZ hX) hZr hr (by
      rw [card_union_of_disjoint hZX]
      exact hroom)
  set t := lev D (h + 1) - 1 with ht
  -- the set of vertices in level `h` below a root set
  have hleaf : ∀ W ⊆ Z ∪ X, m ≤ W.card * D ^ h →
      m ≤ ((W ×ˢ range (D ^ h)).image fun q => φ q.1 (lev D h + q.2)).card := by
    intro W hW hWm
    rw [card_image_of_injOn, card_product, card_range]
    · exact hWm
    · rintro ⟨z, c⟩ hq ⟨z', c'⟩ hq' hqq
      simp only [coe_product, coe_range, Set.mem_prod, mem_coe, Set.mem_Iio] at hq hq' hqq
      have hzz : z = z' := by
        by_contra hne
        exact hcross z (hW hq.1) z' (hW hq'.1) hne _ (mem_Icc.2 ⟨by omega, by omega⟩) _
          (mem_Icc.2 ⟨by omega, by omega⟩) hqq
      subst hzz
      have := (hφ z (hW hq.1)).2.2 (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hqq
      rw [show c = c' by omega]
  obtain ⟨u, hu, v, hv, huv⟩ := hG _ _ (hleaf Z subset_union_left hZm)
    (hleaf X subset_union_right hXm) (by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨⟨z, c⟩, hq, rfl⟩ := mem_image.1 hw
      obtain ⟨⟨z', c'⟩, hq', hqq⟩ := mem_image.1 hw'
      simp only [mem_product, mem_range] at hq hq'
      exact hcross z (mem_union_left _ hq.1) z' (mem_union_right _ hq'.1)
        (fun h' => disjoint_left.1 hZX hq.1 (h' ▸ hq'.1)) _ (mem_Icc.2 ⟨by omega, by omega⟩) _
        (mem_Icc.2 ⟨by omega, by omega⟩) hqq.symm)
  obtain ⟨⟨z, c⟩, hq, rfl⟩ := mem_image.1 hu
  obtain ⟨⟨x, c'⟩, hq', rfl⟩ := mem_image.1 hv
  simp only [mem_product, mem_range] at hq hq' huv
  have hzx : z ≠ x := fun h' => disjoint_left.1 hZX hq.1 (h' ▸ hq'.1)
  have hz := mem_union_left X hq.1
  have hx := mem_union_right Z hq'.1
  obtain ⟨f, f0, fh, hf⟩ := index_path (p := 0) hD h (lev D h + c) (by omega) (by omega)
  obtain ⟨g, g0, gh, hg⟩ := index_path (p := 0) hD h (lev D h + c') (by omega) (by omega)
  rw [zero_add] at fh gh hf hg
  rw [zero_add] at fh gh
  have mono : ∀ f : ℕ → ℕ, (∀ k < h, 1 ≤ f (k + 1) ∧ hpar 0 D (f (k + 1)) = f k) →
      ∀ j ≤ h, ∀ i < j, f i < f j := by
    intro f hf j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj i hi
      have h1 := hf j (by omega)
      have h2 := hpar_lt 0 D _ h1.1
      rcases Nat.lt_or_ge i j with hij | hij
      · have := ih (by omega) i hij
        omega
      · obtain rfl : i = j := by omega
        omega
  have fle : ∀ i ≤ h, f i ≤ t := by
    intro i hi
    rcases Nat.lt_or_ge i h with hi' | hi'
    · have := mono f hf _ le_rfl i hi'
      omega
    · obtain rfl : i = h := by omega
      omega
  have gle : ∀ i ≤ h, g i ≤ t := by
    intro i hi
    rcases Nat.lt_or_ge i h with hi' | hi'
    · have := mono g hg _ le_rfl i hi'
      omega
    · obtain rfl : i = h := by omega
      omega
  have fpos : ∀ i ≤ h, 1 ≤ i → 1 ≤ f i := fun i hi hi' => by
    have := mono f hf i hi 0 hi'
    omega
  have gpos : ∀ i ≤ h, 1 ≤ i → 1 ≤ g i := fun i hi hi' => by
    have := mono g hg i hi 0 hi'
    omega
  have inj : ∀ (w : V) (f : ℕ → ℕ), w ∈ Z ∪ X → (∀ i ≤ h, f i ≤ t) →
      (∀ k < h, 1 ≤ f (k + 1) ∧ hpar 0 D (f (k + 1)) = f k) →
      ∀ i ≤ h, ∀ j ≤ h, φ w (f i) = φ w (f j) → i = j := by
    intro w f hw hle hf i hi j hj hij
    have h1 := (hφ w hw).2.2 (by simpa using hle i hi) (by simpa using hle j hj) hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := mono f hf j hj i h2
      omega
    · exact h2
    · have := mono f hf i hi j h2
      omega
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → V, (∀ k ≤ h, P k = φ z (f k)) ∧
      ∀ k, h < k → P k = φ x (g (2 * h + 1 - k)) :=
    ⟨fun k => if k ≤ h then φ z (f k) else φ x (g (2 * h + 1 - k)),
      fun k hk => ite_eq_left (by simpa using hk), fun k hk => ite_eq_right (by omega)⟩
  have πa : ∀ k, 1 ≤ k → k ≤ h → π' (P k) = P (k - 1) := by
    intro k hk hk'
    rw [hP1 k hk', hP1 (k - 1) (by omega),
      ((hφ z hz).2.1 _ (mem_Icc.2 ⟨fpos k hk' hk, fle k hk'⟩)).2]
    have := (hf (k - 1) (by omega)).2
    rw [Nat.sub_add_cancel hk] at this
    rw [this]
  have πb : ∀ k, h < k → k < 2 * h + 1 → π' (P k) = P (k + 1) := by
    intro k hk hk'
    rw [hP2 k hk, hP2 (k + 1) (by omega),
      ((hφ x hx).2.1 _ (mem_Icc.2 ⟨gpos _ (by omega) (by omega), gle _ (by omega)⟩)).2]
    have := (hg (2 * h + 1 - (k + 1)) (by omega)).2
    rw [show 2 * h + 1 - (k + 1) + 1 = 2 * h + 1 - k by omega] at this
    rw [this]
  have hmem : ∀ k ∈ Ioo 0 (2 * h + 1), P k ∈ F := by
    intro k hk
    rw [mem_Ioo] at hk
    rcases Nat.lt_or_ge h k with hk' | hk'
    · rw [hP2 k hk']
      exact ((hφ x hx).2.1 _
        (mem_Icc.2 ⟨gpos _ (by omega) (by omega), gle _ (by omega)⟩)).1
    · rw [hP1 k hk']
      exact ((hφ z hz).2.1 _ (mem_Icc.2 ⟨fpos k hk' hk.1, fle k hk'⟩)).1
  refine ⟨z, hq.1, x, hq'.1, P, π', ?_, ?_, ?_, ?_, ?_, πa, πb, e1, ?_⟩
  · rw [hP1 0 (by omega), f0, (hφ z hz).1]
  · rw [hP2 _ (by omega), Nat.sub_self, g0, (hφ x hx).1]
  · intro i hi j hj hij
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_or_ge h i with hi' | hi' <;> rcases Nat.lt_or_ge h j with hj' | hj'
    · rw [hP2 i hi', hP2 j hj'] at hij
      have := inj x g hx gle hg _ (by omega) _ (by omega) hij
      omega
    · rw [hP2 i hi', hP1 j hj'] at hij
      exact absurd hij.symm (hcross z hz x hx hzx _ (mem_Icc.2 ⟨by omega, fle j hj'⟩) _
        (mem_Icc.2 ⟨by omega, gle _ (by omega)⟩))
    · rw [hP1 i hi', hP2 j hj'] at hij
      exact absurd hij (hcross z hz x hx hzx _ (mem_Icc.2 ⟨by omega, fle i hi'⟩) _
        (mem_Icc.2 ⟨by omega, gle _ (by omega)⟩))
    · rw [hP1 i hi', hP1 j hj'] at hij
      exact inj z f hz fle hf i hi' j hj' hij
  · intro k hk
    rcases lt_trichotomy k h with hk' | hk' | hk'
    · have h1 := hP'.2.1 _ (mem_union_right N (hmem (k + 1) (mem_Ioo.2 ⟨by omega, by omega⟩)))
      rwa [πa (k + 1) (by omega) (by omega), Nat.add_sub_cancel] at h1
    · subst hk'
      rw [hP1 _ le_rfl, hP2 _ (by omega), fh, show 2 * k + 1 - (k + 1) = k by omega, gh]
      exact huv
    · have h1 := hP'.2.1 _ (mem_union_right N (hmem k (mem_Ioo.2 ⟨by omega, by omega⟩)))
      rw [πb k hk' hk] at h1
      exact h1.symm
  · exact fun k hk => disjoint_right.1 dF (hmem k hk)
  · refine hP'.sub (union_subset_union_right fun y hy => ?_)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    exact hmem k hk
end MultiPart

/-! ### Matchings from expansion -/

section HallPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Vertices of `W` with a neighbour in `U`. -/
private noncomputable def nbIn (G : SimpleGraph V) (U W : Finset V) : Finset V :=
  W.filter fun y => ∃ x ∈ U, G.Adj x y

omit [Fintype V] [DecidableEq V] in
private lemma mem_nbIn {G : SimpleGraph V} {U W : Finset V} {y : V} :
    y ∈ nbIn G U W ↔ y ∈ W ∧ ∃ x ∈ U, G.Adj x y := by simp [nbIn]

omit [Fintype V] [DecidableEq V] in
/-- Lemma 3.32 for perfect matchings between two sets of equal size. -/
private theorem matching_of_expansion [Finite V] {G : SimpleGraph V} {m : ℕ} {M L : Finset V}
    (hcard : M.card = L.card)
    (h1 : ∀ U ⊆ M, U.card ≤ m → U.card ≤ (nbIn G U L).card)
    (h2 : ∀ U ⊆ L, U.card ≤ m → U.card ≤ (nbIn G U M).card)
    (h3 : ∀ U ⊆ M, ∀ W ⊆ L, m ≤ U.card → m ≤ W.card → ∃ x ∈ U, ∃ y ∈ W, G.Adj x y) :
    ∃ f : M → V, Function.Injective f ∧ (∀ x, f x ∈ L) ∧ ∀ x : M, G.Adj x (f x) := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ S : Finset M, S.card ≤ (S.biUnion fun x => nbIn G {x.1} L).card := by
    intro S
    set U : Finset V := S.map (Function.Embedding.subtype _) with hU
    have hUM : U ⊆ M := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.1 hx
      exact y.2
    have hUc : U.card = S.card := card_map _
    have hbi : S.biUnion (fun x => nbIn G {x.1} L) = nbIn G U L := by
      ext y
      simp only [mem_biUnion, mem_nbIn, mem_singleton, exists_eq_left, hU, mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨x, hx, hy, hxy⟩
        exact ⟨hy, x, ⟨x, hx, rfl⟩, hxy⟩
      · rintro ⟨hy, _, ⟨x, hx, rfl⟩, hxy⟩
        exact ⟨x, hx, hy, hxy⟩
    rw [hbi, ← hUc]
    rcases le_total U.card m with hs | hs
    · exact h1 U hUM hs
    -- the unmatched part of `L` is small, and expands back into `M \ U`
    set W := L \ nbIn G U L with hW
    have hWL : W ⊆ L := sdiff_subset
    have hno : ∀ x ∈ U, ∀ y ∈ W, ¬ G.Adj x y := by
      intro x hx y hy hxy
      rw [hW, mem_sdiff] at hy
      exact hy.2 (mem_nbIn.2 ⟨hy.1, x, hx, hxy⟩)
    have hWm : W.card ≤ m := by
      by_contra hc
      obtain ⟨x, hx, y, hy, hxy⟩ := h3 U hUM W hWL hs (by omega)
      exact hno x hx y hy hxy
    have h4 := h2 W hWL hWm
    have h5 : nbIn G W M ⊆ M \ U := by
      intro x hx
      obtain ⟨hxM, y, hy, hyx⟩ := mem_nbIn.1 hx
      exact mem_sdiff.2 ⟨hxM, fun hxU => hno x hxU y hy hyx.symm⟩
    have h6 := card_le_card h5
    rw [card_sdiff_of_subset hUM] at h6
    have h7 : W.card = L.card - (nbIn G U L).card :=
      card_sdiff_of_subset fun y hy => (mem_nbIn.1 hy).1
    have h8 := card_le_card hUM
    omega
  obtain ⟨f, hf, hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 key
  exact ⟨f, hf, fun x => (mem_nbIn.1 (hf' x)).1, fun x => by
    obtain ⟨_, y, hy, h⟩ := mem_nbIn.1 (hf' x)
    rw [mem_singleton] at hy
    exact hy ▸ h⟩

omit [Fintype V] in
/-- Proposition 3.33: after deleting at most `m` vertices, small sets expand into `W`. -/
private theorem exists_expanding [Finite V] {G : SimpleGraph V} {m d : ℕ}
    (hG : ∀ X Y : Finset V, m ≤ X.card → m ≤ Y.card → Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    {W : Finset V} (hW : (3 * d + 4) * m ≤ W.card) :
    ∃ B : Finset V, B.card ≤ m ∧ ∀ U : Finset V, Disjoint U B → U.card ≤ 2 * m →
      d * U.card ≤ (nbIn G U (W \ B)).card := by
  classical
  have := Fintype.ofFinite V
  let good : Finset (Finset V) := univ.filter fun B =>
    B.card ≤ m ∧ (nbIn G B (W \ B)).card ≤ d * B.card
  obtain ⟨B, hB, hmax⟩ := good.exists_max_image card ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by
    rw [card_eq_zero.2 (by ext y; simp [mem_nbIn])]
    exact Nat.zero_le _⟩⟩
  simp only [good, mem_filter, mem_univ, true_and] at hB hmax
  refine ⟨B, hB.1, fun U hUB hU => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hU0 : 0 < U.card := by
    by_contra h0
    simp [show U.card = 0 by omega] at hlt
  have hc : (B ∪ U).card = B.card + U.card := card_union_of_disjoint hUB.symm
  have hsub : nbIn G (B ∪ U) (W \ (B ∪ U)) ⊆ nbIn G B (W \ B) ∪ nbIn G U (W \ B) := by
    intro y hy
    obtain ⟨hyW, x, hx, hxy⟩ := mem_nbIn.1 hy
    rw [mem_sdiff, mem_union, not_or] at hyW
    have hyW' : y ∈ W \ B := mem_sdiff.2 ⟨hyW.1, hyW.2.1⟩
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_nbIn.2 ⟨hyW', x, hx, hxy⟩)
    · exact mem_union_right _ (mem_nbIn.2 ⟨hyW', x, hx, hxy⟩)
  have hN : (nbIn G (B ∪ U) (W \ (B ∪ U))).card ≤ d * (B ∪ U).card := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [hc, mul_add]
    omega
  have hbig : m < (B ∪ U).card := by
    by_contra hle
    have := hmax (B ∪ U) ⟨by omega, hN⟩
    omega
  -- the part of `W` outside `B ∪ U` that is not hit has fewer than `m` vertices
  have hmiss : ((W \ (B ∪ U)) \ nbIn G (B ∪ U) (W \ (B ∪ U))).card < m := by
    by_contra hge
    obtain ⟨x, hx, y, hy, hxy⟩ := hG (B ∪ U) _ hbig.le (not_lt.1 hge)
      (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx)
    rw [mem_sdiff] at hy
    exact hy.2 (mem_nbIn.2 ⟨hy.1, x, hx, hxy⟩)
  have e1 := le_card_sdiff (nbIn G (B ∪ U) (W \ (B ∪ U))) (W \ (B ∪ U))
  have e2 := le_card_sdiff (B ∪ U) W
  have e3 : d * (B ∪ U).card ≤ d * (3 * m) := Nat.mul_le_mul_left d (by omega)
  have e4 : (3 * d + 4) * m = 3 * (d * m) + 4 * m := by ring
  have e5 : d * (3 * m) = 3 * (d * m) := by ring
  omega
end HallPart

/-! ### Covering a set while embedding a tree -/

section CoverPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State of the embedding: vertices `0, …, u` are placed by `φ`, and `X ⊆ X₀` is not yet
covered. -/
private structure Conf (G : SimpleGraph V) (m d : ℕ) (A X₀ : Finset V) (s : V) (par : ℕ → ℕ)
    (Q : Set ℕ) (u : ℕ) (N X : Finset V) (π : V → V) (φ : ℕ → V) : Prop where
  pend : Pend G m A N (fun _ => d) π
  clos : ∀ y ∈ N, π y ∈ A ∪ N
  zero : φ 0 = s
  inj : Set.InjOn φ (Icc 0 u : Finset ℕ)
  adj : ∀ i ∈ Icc 1 u, G.Adj (φ (par i)) (φ i)
  sub : X ⊆ X₀
  im : ∀ i ∈ Icc 1 u, φ i ∈ N ∨ (φ i ∈ X₀ ∧ φ i ∉ X)
  cov : ∀ x ∈ X₀, x ∉ X → ∃ i ∈ Icc 1 u, i ∈ Q ∧ φ i = x
  nim : ∀ y ∈ N, ∃ i ∈ Icc 1 u, φ i = y ∧ ∃ j ∈ Icc 0 u, π y = φ j ∧ (par i = j ∨ par j = i)

section
variable {G : SimpleGraph V} {m d : ℕ} {A X₀ : Finset V} {s : V} {par : ℕ → ℕ} {Q : Set ℕ}
  {u : ℕ} {N X : Finset V} {π : V → V} {φ : ℕ → V}

private lemma Conf.mem (h : Conf G m d A X₀ s par Q u N X π φ) (hs : s ∈ A) (hX₀ : X₀ ⊆ A) {i : ℕ}
    (hi : i ≤ u) : φ i ∈ A ∪ N := by
  by_cases h0 : i = 0
  · subst h0
    rw [h.zero]
    exact mem_union_left _ hs
  · rcases h.im i (mem_Icc.2 ⟨by omega, hi⟩) with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (hX₀ h'.1)

private lemma Conf.notMem (h : Conf G m d A X₀ s par Q u N X π φ) (hs : s ∉ X₀) (hX₀ : X₀ ⊆ A)
    {i : ℕ}
    (hi : i ≤ u) : φ i ∉ X := by
  intro hx
  by_cases h0 : i = 0
  · subst h0
    rw [h.zero] at hx
    exact hs (h.sub hx)
  · rcases h.im i (mem_Icc.2 ⟨by omega, hi⟩) with h' | h'
    · exact disjoint_left.1 h.pend.1 (hX₀ (h.sub hx)) h'
    · exact h'.2 hx

private lemma Conf.card_le (h : Conf G m d A X₀ s par Q u N X π φ) : N.card ≤ u := by
  have : N ⊆ (Icc 1 u).image φ := fun y hy => by
    obtain ⟨i, hi, hy', _⟩ := h.nim y hy
    exact mem_image.2 ⟨i, hi, hy'⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

/-- Working degrees are bounded by degrees in the tree. -/
private lemma Conf.deg (h : Conf G m d A X₀ s par Q u N X π φ) {Δ : ℕ}
    (hΔ : ∀ j, ((Icc 1 u).filter fun i => par i = j).card + 1 ≤ Δ) (z : V) :
    (N.filter fun y => π y = z).card ≤ Δ := by
  classical
  by_cases hz : ∃ j ∈ Icc 0 u, φ j = z
  · obtain ⟨j, hj, rfl⟩ := hz
    have hsub : (N.filter fun y => π y = φ j) ⊆
        (insert (par j) ((Icc 1 u).filter fun i => par i = j)).image φ := by
      intro y hy
      rw [mem_filter] at hy
      obtain ⟨i, hi, hiy, j', hj', hyj', hpar⟩ := h.nim y hy.1
      have hjj : j' = j := h.inj (mem_coe.2 hj') (mem_coe.2 hj) (hyj'.symm.trans hy.2)
      subst hjj
      refine mem_image.2 ⟨i, ?_, hiy⟩
      rcases hpar with h' | h'
      · exact mem_insert_of_mem (mem_filter.2 ⟨hi, h'⟩)
      · exact mem_insert.2 (Or.inl h'.symm)
    exact (card_le_card hsub).trans (card_image_le.trans ((card_insert_le _ _).trans (hΔ j)))
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_)]
    · exact Nat.zero_le _
    · intro y hy hyz
      obtain ⟨_, _, _, j, hj, hyj, _⟩ := h.nim y hy
      exact hz ⟨j, hj, hyj.symm.trans hyz⟩

/-- Attaching a path of length `l` at vertex `w`; its last vertex is new or lies in `X`. -/
private lemma Conf.extend (h : Conf G m d A X₀ s par Q u N X π φ) (hs : s ∈ A) (hsX : s ∉ X₀)
    (hX₀ : X₀ ⊆ A) {w l : ℕ} (hw : w ≤ u) (hl : 1 ≤ l) (hp1 : par (u + 1) = w)
    (hp2 : ∀ k, 1 < k → k ≤ l → par (u + k) = u + k - 1) (hpar : ∀ i, 1 ≤ i → par i < i)
    {P : ℕ → V} {π' : V → V} {F X' : Finset V} (hP0 : P 0 = φ w)
    (hPinj : Set.InjOn P (Icc 0 l : Finset ℕ)) (hPadj : ∀ k < l, G.Adj (P k) (P (k + 1)))
    (hF : ∀ k, 1 ≤ k → k < l → P k ∈ F)
    (hend : (P l ∈ F ∧ X' = X) ∨ (P l ∈ X ∧ X' = X.erase (P l) ∧ u + l ∈ Q))
    (hFP : ∀ y ∈ F, ∃ k, 1 ≤ k ∧ k ≤ l ∧ P k = y ∧
      (π' y = P (k - 1) ∨ (k < l ∧ π' y = P (k + 1))))
    (hdis : Disjoint (A ∪ N) F) (hπ : ∀ y ∈ N, π' y = π y)
    (hP : Pend G m A (N ∪ F) (fun _ => d) π') :
    Conf G m d A X₀ s par Q (u + l) (N ∪ F) X' π' (fun i => if i ≤ u then φ i else P (i - u)) := by
  classical
  set φ' : ℕ → V := fun i => if i ≤ u then φ i else P (i - u) with hφ'
  have e1 : ∀ i ≤ u, φ' i = φ i := fun i hi => ite_eq_left (by simpa using hi)
  have e2 : ∀ k, 1 ≤ k → φ' (u + k) = P k := fun k hk => by
    have : ¬ (u + k ≤ u) := by omega
    simp only [hφ']
    rw [ite_eq_right this, Nat.add_sub_cancel_left]
  have e3 : ∀ k, 1 ≤ k → k ≤ l → φ' (par (u + k)) = P (k - 1) := by
    intro k hk hkl
    by_cases h1 : k = 1
    · subst h1
      rw [hp1, e1 w hw, ← hP0]
    · rw [hp2 k (by omega) hkl, show u + k - 1 = u + (k - 1) by omega, e2 _ (by omega)]
  have hX' : X' ⊆ X := by
    rcases hend with h' | h'
    · rw [h'.2]
    · rw [h'.2.1]
      exact erase_subset _ _
  have hnew : ∀ k, 1 ≤ k → k ≤ l → ∀ i ≤ u, φ i ≠ P k := by
    intro k hk hkl i hi hik
    have h1 := h.mem hs hX₀ hi
    rcases Nat.lt_or_ge k l with h2 | h2
    · exact disjoint_left.1 hdis h1 (hik ▸ hF k hk h2)
    · obtain rfl : k = l := by omega
      rcases hend with h' | h'
      · exact disjoint_left.1 hdis h1 (hik ▸ h'.1)
      · exact h.notMem hsX hX₀ hi (hik ▸ h'.1)
  have hsplit : ∀ i ∈ Icc 1 (u + l), i ∈ Icc 1 u ∨ ∃ k, 1 ≤ k ∧ k ≤ l ∧ i = u + k := by
    intro i hi
    rw [mem_Icc] at hi
    rcases Nat.lt_or_ge u i with h' | h'
    · exact Or.inr ⟨i - u, by omega, by omega, by omega⟩
    · exact Or.inl (mem_Icc.2 ⟨hi.1, h'⟩)
  have hPidx : ∀ k ≤ l, ∃ j ∈ Icc 0 (u + l), P k = φ' j ∧
      (∀ k', k' = k + 1 → k' ≤ l → par (u + k') = j) ∧ (1 ≤ k → j = u + k) := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      exact ⟨w, mem_Icc.2 ⟨by omega, by omega⟩, by rw [e1 w hw, hP0],
        fun k' hk' _ => by subst hk'; exact hp1, fun h' => absurd h' (by omega)⟩
    · refine ⟨u + k, mem_Icc.2 ⟨by omega, by omega⟩, (e2 k (by omega)).symm, ?_, fun _ => rfl⟩
      rintro k' rfl hk'
      rw [hp2 (k + 1) (by omega) hk']
      omega
  refine ⟨hP, ?_, ?_, ?_, ?_, hX'.trans h.sub, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_union.1 hy with hy | hy
    · rw [hπ y hy, ← union_assoc]
      exact mem_union_left _ (h.clos y hy)
    · have hPm : ∀ k ≤ l, P k ∈ A ∪ (N ∪ F) := by
        intro k hk
        by_cases h0 : k = 0
        · subst h0
          rw [hP0, ← union_assoc]
          exact mem_union_left _ (h.mem hs hX₀ hw)
        · rcases Nat.lt_or_ge k l with h2 | h2
          · exact mem_union_right _ (mem_union_right _ (hF k (by omega) h2))
          · obtain rfl : k = l := by omega
            rcases hend with h' | h'
            · exact mem_union_right _ (mem_union_right _ h'.1)
            · exact mem_union_left _ (hX₀ (h.sub h'.1))
      obtain ⟨k, hk, hkl, _, h' | h'⟩ := hFP y hy
      · rw [h']
        exact hPm _ (by omega)
      · rw [h'.2]
        exact hPm _ (by omega)
  · rw [e1 0 (by omega), h.zero]
  · intro i hi j hj hij
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    rcases Nat.lt_or_ge u i with hi' | hi' <;> rcases Nat.lt_or_ge u j with hj' | hj'
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hi'
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hj'
      rw [add_assoc, e2 _ (by omega), add_assoc, e2 _ (by omega)] at hij
      have := hPinj (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hij
      omega
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hi'
      rw [add_assoc, e2 _ (by omega), e1 j hj'] at hij
      exact absurd hij.symm (hnew _ (by omega) (by omega) j hj')
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hj'
      rw [add_assoc, e2 _ (by omega), e1 i hi'] at hij
      exact absurd hij (hnew _ (by omega) (by omega) i hi')
    · rw [e1 i hi', e1 j hj'] at hij
      exact h.inj (by simpa using hi') (by simpa using hj') hij
  · intro i hi
    rcases hsplit i hi with h' | ⟨k, hk, hkl, rfl⟩
    · have h1 := mem_Icc.1 h'
      have h2 := hpar i h1.1
      rw [e1 i h1.2, e1 _ (by omega)]
      exact h.adj i h'
    · rw [e3 k hk hkl, e2 k hk]
      have := hPadj (k - 1) (by omega)
      rwa [Nat.sub_add_cancel hk] at this
  · intro i hi
    rcases hsplit i hi with h' | ⟨k, hk, hkl, rfl⟩
    · rw [e1 i (mem_Icc.1 h').2]
      rcases h.im i h' with h2 | h2
      · exact Or.inl (mem_union_left _ h2)
      · exact Or.inr ⟨h2.1, fun h3 => h2.2 (hX' h3)⟩
    · rw [e2 k hk]
      rcases Nat.lt_or_ge k l with h2 | h2
      · exact Or.inl (mem_union_right _ (hF k hk h2))
      · obtain rfl : k = l := by omega
        rcases hend with h' | h'
        · exact Or.inl (mem_union_right _ h'.1)
        · exact Or.inr ⟨h.sub h'.1, by rw [h'.2.1]; exact notMem_erase _ _⟩
  · intro x hx hxX
    by_cases h1 : x ∈ X
    · rcases hend with h' | h'
      · exact absurd (h'.2 ▸ h1) hxX
      · have h2 : x = P l := by
          by_contra h3
          exact hxX (h'.2.1 ▸ mem_erase.2 ⟨h3, h1⟩)
        exact ⟨u + l, mem_Icc.2 ⟨by omega, le_rfl⟩, h'.2.2, by rw [e2 l hl, h2]⟩
    · obtain ⟨i, hi, hiQ, hix⟩ := h.cov x hx h1
      have := mem_Icc.1 hi
      exact ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, hiQ, by rw [e1 i this.2, hix]⟩
  · intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨i, hi, hiy, j, hj, hyj, hij⟩ := h.nim y hy
      rw [mem_Icc] at hi hj
      exact ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, by rw [e1 i hi.2, hiy], j,
        mem_Icc.2 ⟨by omega, by omega⟩, by rw [hπ y hy, hyj, e1 j hj.2], hij⟩
    · obtain ⟨k, hk, hkl, hky, h'⟩ := hFP y hy
      refine ⟨u + k, mem_Icc.2 ⟨by omega, by omega⟩, by rw [e2 k hk, hky], ?_⟩
      rcases h' with h' | h'
      · obtain ⟨j, hj, hj1, hj2, _⟩ := hPidx (k - 1) (by omega)
        exact ⟨j, hj, h'.trans hj1, Or.inl (hj2 k (by omega) hkl)⟩
      · obtain ⟨j, hj, hj1, _, hj3⟩ := hPidx (k + 1) (by omega)
        refine ⟨j, hj, h'.2.trans hj1, Or.inr ?_⟩
        rw [hj3 (by omega), hp2 (k + 1) (by omega) (by omega)]
        omega

end
end CoverPart

/-! ### One stage of the covering argument -/

section StagePart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A path of length `l` from `v` into `X` which can be added in pendant form. -/
private def Good (G : SimpleGraph V) (m d : ℕ) (A N : Finset V) (π : V → V) (v : V) (l : ℕ)
    (X : Finset V) : Prop :=
  ∃ (P : ℕ → V) (π' : V → V), P 0 = v ∧ P l ∈ X ∧ Set.InjOn P (Icc 0 l : Finset ℕ) ∧
    (∀ k < l, G.Adj (P k) (P (k + 1))) ∧ (∀ k, 1 ≤ k → k < l → P k ∉ A ∪ N) ∧
    (∀ k, 1 ≤ k → k < l → π' (P k) = P (k - 1) ∨ π' (P k) = P (k + 1)) ∧
    (∀ y ∈ N, π' y = π y) ∧ Pend G m A (N ∪ (Icc 1 (l - 1)).image P) (fun _ => d) π'

private lemma Good.mono {G : SimpleGraph V} {m d : ℕ} {A N : Finset V} {π π₁ : V → V} {v : V}
    {l : ℕ}
    {X X₁ : Finset V} (h : Good G m d A N π v l X) (hπ : ∀ y ∈ N, π y = π₁ y) (hX : X ⊆ X₁) :
    Good G m d A N π₁ v l X₁ := by
  obtain ⟨P, π', h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨P, π', h0, hX h1, h2, h3, h4, h5, fun y hy => (h6 y hy).trans (hπ y hy), h7⟩

variable {G : SimpleGraph V} {m d D Δ : ℕ} {A X₀ : Finset V} {s : V} {par : ℕ → ℕ} {Q : Set ℕ}

/-- One attachment, good if possible. -/
private lemma Conf.step (hG : Joined G m) (hm : 0 < m) (hs : s ∈ A) (hsX : s ∉ X₀) (hX₀ : X₀ ⊆ A)
    (hpar : ∀ i, 1 ≤ i → par i < i) (hd : D + Δ ≤ d) (hD : 0 < D) {u : ℕ} {N X : Finset V}
    {π : V → V} {φ : ℕ → V} (h : Conf G m d A X₀ s par Q u N X π φ)
    (hΔ : ∀ z, (N.filter fun y => π y = z).card ≤ Δ) {w l : ℕ} (hw : w ≤ u) (hl : 1 ≤ l)
    (hp1 : par (u + 1) = w) (hp2 : ∀ k, 1 < k → k ≤ l → par (u + k) = u + k - 1) (flag : Prop)
    (hflag : flag → u + l ∈ Q) (hroom : A.card + u + l + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ (N' X' : Finset V) (π' : V → V) (φ' : ℕ → V),
      Conf G m d A X₀ s par Q (u + l) N' X' π' φ' ∧ N ⊆ N' ∧ X' ⊆ X ∧ (∀ y ∈ N, π' y = π y) ∧
      (∀ i ≤ u, φ' i = φ i) ∧
      (X.card = X'.card + 1 ∨ (X' = X ∧ (flag → ¬ Good G m d A N π (φ w) l X) ∧
        ∀ k, 1 ≤ k → k ≤ l → φ' (u + k) ∈ N' ∧ φ' (u + k) ∉ A ∪ N ∧
          π' (φ' (u + k)) = φ' (par (u + k)))) := by
  classical
  by_cases hgood : flag ∧ Good G m d A N π (φ w) l X
  · obtain ⟨hf, P, π', h0, h1, h2, h3, h4, h5, h6, h7⟩ := hgood
    have hc := h.extend hs hsX hX₀ hw hl hp1 hp2 hpar (P := P) (π' := π')
      (F := (Icc 1 (l - 1)).image P) (X' := X.erase (P l)) h0 h2 h3
      (fun k hk hkl => mem_image_of_mem _ (mem_Icc.2 ⟨hk, by omega⟩))
      (Or.inr ⟨h1, rfl, hflag hf⟩)
      (fun y hy => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        rw [mem_Icc] at hk
        refine ⟨k, hk.1, by omega, rfl, ?_⟩
        rcases h5 k hk.1 (by omega) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨by omega, h'⟩)
      (disjoint_right.2 fun y hy => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        rw [mem_Icc] at hk
        exact h4 k hk.1 (by omega)) h6 h7
    exact ⟨_, _, _, _, hc, subset_union_left, erase_subset _ _, h6,
      fun i hi => ite_eq_left (by simpa using hi), Or.inl (card_erase_add_one h1).symm⟩
  · have hc1 : (A ∪ N).card ≤ A.card + u :=
      (card_union_le _ _).trans (Nat.add_le_add_left h.card_le _)
    have hone : ∀ j, ((Icc 1 l).filter fun i => i - 1 = j).card ≤ 1 := fun j =>
      card_le_one.2 fun a ha b hb => by
        rw [mem_filter, mem_Icc] at ha hb
        omega
    obtain ⟨P, π', h0, inj, dis, hπ, e1, hP, hclos⟩ := h.pend.grow hG hm (fun _ => le_rfl)
      (h.mem hs hX₀ hw) (fun i => i - 1) (fun i hi => by omega) l h.clos
      (by have := hone 0; have := hΔ (φ w); omega)
      (fun x _ j _ => (hone j).trans (by omega)) (by omega)
    have hc := h.extend hs hsX hX₀ hw hl hp1 hp2 hpar (P := P) (π' := π')
      (F := (Icc 1 l).image P) (X' := X) h0 inj
      (fun k hk => by
        have h1 := hP.2.1 (P (k + 1)) (mem_union_right _
          (mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩)))
        rwa [hπ (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩), Nat.add_sub_cancel] at h1)
      (fun k hk hkl => mem_image_of_mem _ (mem_Icc.2 ⟨hk, by omega⟩))
      (Or.inl ⟨mem_image_of_mem _ (mem_Icc.2 ⟨hl, le_rfl⟩), rfl⟩)
      (fun y hy => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        have hk' := mem_Icc.1 hk
        exact ⟨k, hk'.1, hk'.2, rfl, Or.inl (hπ k hk)⟩) dis e1 hP
    have e2 : ∀ k, 1 ≤ k → (if u + k ≤ u then φ (u + k) else P (u + k - u)) = P k :=
      fun k hk => by
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine ⟨_, _, _, _, hc, subset_union_left, subset_rfl, e1,
      fun i hi => ite_eq_left (by simpa using hi), Or.inr ⟨rfl, fun hf hg => hgood ⟨hf, hg⟩, ?_⟩⟩
    intro k hk hkl
    have hkm : k ∈ Icc 1 l := mem_Icc.2 ⟨hk, hkl⟩
    simp only [e2 k hk]
    refine ⟨mem_union_right _ (mem_image_of_mem _ hkm),
      disjoint_right.1 dis (mem_image_of_mem _ hkm), ?_⟩
    rw [hπ k hkm]
    by_cases h1 : k = 1
    · subst h1
      rw [hp1, ite_eq_left (by simpa using hw), h0]
    · rw [hp2 k (by omega) hkl, show u + k - 1 = u + (k - 1) by omega, e2 (k - 1) (by omega)]

/-- History of the neutral flagged steps. -/
private def Hist (G : SimpleGraph V) (m d : ℕ) (A : Finset V) (par e w : ℕ → ℕ) (N X : Finset V)
    (π : V → V) (φ : ℕ → V) (j : ℕ) : Prop :=
  ∃ N₁ ⊆ N, (∀ y ∈ N₁, π y ∈ A ∪ N₁) ∧ ¬ Good G m d A N₁ π (φ (w j)) (e (j + 1) - e j) X ∧
    ∀ k, 1 ≤ k → k ≤ e (j + 1) - e j → φ (e j + k) ∈ N ∧ φ (e j + k) ∉ A ∪ N₁ ∧
      π (φ (e j + k)) = φ (par (e j + k))

/-- One stage: all but fewer than `M` vertices of `X₁` get covered. -/
private theorem Conf.stage (hG : Joined G m) (hm : 0 < m) (hs : s ∈ A) (hsX : s ∉ X₀) (hX₀ : X₀ ⊆ A)
    (hpar : ∀ i, 1 ≤ i → par i < i) (hd : D + Δ ≤ d) (hD : 0 < D) (n : ℕ) {e w : ℕ → ℕ}
    (hΔ : ∀ j, ((Icc 1 (e n)).filter fun i => par i = j).card + 1 ≤ Δ)
    (he : ∀ j < n, e j < e (j + 1)) (hw : ∀ j < n, w j ≤ e j)
    (hp1 : ∀ j < n, par (e j + 1) = w j)
    (hp2 : ∀ j < n, ∀ k, 1 < k → k ≤ e (j + 1) - e j → par (e j + k) = e j + k - 1)
    (Fl : Finset ℕ) (hFl : ∀ j ∈ Fl, j < n) {k M : ℕ}
    (hFlQ : ∀ j ∈ Fl, e (j + 1) ∈ Q ∧ 2 * k + 2 ≤ e (j + 1) - e j) (hM : m ≤ M * D ^ k)
    (hroom : A.card + e n + 2 * M * (lev D (k + 1) - 1) + 2 * d * m + 3 * m ≤ Fintype.card V)
    {N₀ X₁ : Finset V} {π₀ : V → V} {φ₀ : ℕ → V}
    (h : Conf G m d A X₀ s par Q (e 0) N₀ X₁ π₀ φ₀) (hcard : X₁.card + M ≤ Fl.card) :
    ∃ (N X : Finset V) (π : V → V) (φ : ℕ → V),
      Conf G m d A X₀ s par Q (e n) N X π φ ∧ X ⊆ X₁ ∧ X.card < M := by
  classical
  have emono : ∀ j ≤ n, ∀ i ≤ j, e i ≤ e j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      have h1 := he j (by omega)
      rcases Nat.lt_or_ge j i with h2 | h2
      · rw [show i = j + 1 by omega]
      · exact (ih (by omega) i h2).trans h1.le
  have hdeg : ∀ u ≤ e n, ∀ {N X : Finset V} {π : V → V} {φ : ℕ → V},
      Conf G m d A X₀ s par Q u N X π φ → ∀ z, (N.filter fun y => π y = z).card ≤ Δ := by
    intro u hu N X π φ hC z
    refine hC.deg (fun j => (Nat.add_le_add_right (card_le_card ?_) 1).trans (hΔ j)) z
    intro i hi
    rw [mem_filter, mem_Icc] at hi ⊢
    exact ⟨⟨hi.1.1, hi.1.2.trans hu⟩, hi.2⟩
  -- run the process
  have run : ∀ t ≤ n, ∃ (N X : Finset V) (π : V → V) (φ : ℕ → V) (J : Finset ℕ),
      Conf G m d A X₀ s par Q (e t) N X π φ ∧ X ⊆ X₁ ∧ J ⊆ Fl.filter (· < t) ∧
      (∀ j ∈ J, Hist G m d A par e w N X π φ j) ∧
      (Fl.filter (· < t)).card + X.card ≤ J.card + X₁.card := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨N₀, X₁, π₀, φ₀, ∅, h, subset_rfl, by simp, by simp, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨N, X, π, φ, J, hC, hX, hJ, hH, hcnt⟩ := ih (by omega)
      have hte := he t (by omega)
      have htn := emono n le_rfl (t + 1) ht
      obtain ⟨N', X', π', φ', hC', hNN, hXX, hππ, hφφ, hor⟩ := hC.step hG hm hs hsX hX₀ hpar hd hD
        (hdeg _ (by omega) hC) (hw t (by omega)) (l := e (t + 1) - e t) (by omega)
        (hp1 t (by omega)) (hp2 t (by omega)) (t ∈ Fl)
        (fun hf => by rw [Nat.add_sub_cancel' hte.le]; exact (hFlQ t hf).1) (by omega)
      rw [Nat.add_sub_cancel' hte.le] at hC'
      have hold : ∀ j ∈ J, Hist G m d A par e w N' X' π' φ' j := by
        intro j hj
        have hjt := (mem_filter.1 (hJ hj)).2
        have hje := emono t (by omega) (j + 1) hjt
        have hj1 := he j (by omega)
        obtain ⟨N₁, hN₁, h1, h2, h3⟩ := hH j hj
        refine ⟨N₁, hN₁.trans hNN, fun y hy => by rw [hππ y (hN₁ hy)]; exact h1 y hy, ?_, ?_⟩
        · rw [hφφ _ ((hw j (by omega)).trans (by omega))]
          exact fun hg => h2 (hg.mono (fun y hy => hππ y (hN₁ hy)) hXX)
        · intro k' hk hk'
          obtain ⟨h4, h5, h6⟩ := h3 k' hk hk'
          have h7 := hpar (e j + k') (by omega)
          rw [hφφ _ (by omega), hφφ _ (by omega), hππ _ h4]
          exact ⟨hNN h4, h5, h6⟩
      have hfil : (Fl.filter (· < t + 1)) ⊆ insert t (Fl.filter (· < t)) := by
        intro j hj
        rw [mem_filter] at hj
        rw [mem_insert, mem_filter]
        rcases Nat.lt_or_ge j t with h' | h'
        · exact Or.inr ⟨hj.1, h'⟩
        · exact Or.inl (by omega)
      have hsubt : Fl.filter (· < t) ⊆ Fl.filter (· < t + 1) := fun j hj => by
        rw [mem_filter] at hj ⊢
        exact ⟨hj.1, by omega⟩
      have hcfil := (card_le_card hfil).trans (card_insert_le _ _)
      rcases hor with hgood | ⟨hX', hng, hblock⟩
      · exact ⟨N', X', π', φ', J, hC', hXX.trans hX, hJ.trans hsubt, hold, by omega⟩
      · by_cases hf : t ∈ Fl
        · have htJ : t ∉ J := fun h' => by
            have := (mem_filter.1 (hJ h')).2
            omega
          refine ⟨N', X', π', φ', insert t J, hC', hXX.trans hX, ?_, ?_, ?_⟩
          · exact insert_subset (mem_filter.2 ⟨hf, by omega⟩) (hJ.trans hsubt)
          · intro j hj
            rcases mem_insert.1 hj with rfl | hj
            · refine ⟨N, hNN, fun y hy => by rw [hππ y hy]; exact hC.clos y hy, ?_, hblock⟩
              rw [hφφ _ (hw j (by omega)), hX']
              exact fun hg => hng hf (hg.mono (fun y hy => hππ y hy) subset_rfl)
            · exact hold j hj
          · rw [card_insert_of_notMem htJ, hX']
            omega
        · have : Fl.filter (· < t + 1) = Fl.filter (· < t) := by
            ext j
            simp only [mem_filter]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              have : j ≠ t := fun h' => hf (h' ▸ h1)
              omega
            · rintro ⟨h1, h2⟩
              exact ⟨h1, by omega⟩
          exact ⟨N', X', π', φ', J, hC', hXX.trans hX, hJ.trans hsubt, hold, by
            rw [this, hX']
            exact hcnt⟩
  obtain ⟨N, X, π, φ, J, hC, hX, hJ, hH, hcnt⟩ := run n le_rfl
  refine ⟨N, X, π, φ, hC, hX, ?_⟩
  by_contra hbig
  have hall : Fl.filter (· < n) = Fl := filter_true_of_mem hFl
  rw [hall] at hcnt hJ
  obtain ⟨J', hJ', hJ'c⟩ := exists_subset_card_eq (show M ≤ J.card by omega)
  obtain ⟨X', hX', hX'c⟩ := exists_subset_card_eq (not_lt.1 hbig)
  -- the rollback vertices
  let c : ℕ → ℕ := fun j => e (j + 1) - e j - (2 * k + 1)
  have hc1 : ∀ j ∈ J', 1 ≤ c j ∧ c j + (2 * k + 1) = e (j + 1) - e j := fun j hj => by
    have := (hFlQ j (hJ (hJ' hj))).2
    simp only [c]
    omega
  have hjn : ∀ j ∈ J', e j + c j < e (j + 1) ∧ e (j + 1) ≤ e n := fun j hj => by
    have h1 := hc1 j hj
    have h2 := hFl j (hJ (hJ' hj))
    exact ⟨by omega, emono n le_rfl _ h2⟩
  have hzinj : Set.InjOn (fun j => φ (e j + c j)) (J' : Set ℕ) := by
    intro i hi j hj hij
    have h1 := hjn i hi
    have h2 := hjn j hj
    have h3 := hC.inj (by simp only [coe_Icc, Set.mem_Icc]; omega)
      (by simp only [coe_Icc, Set.mem_Icc]; omega) hij
    have h4 := hFl i (hJ (hJ' hi))
    have h5 := hFl j (hJ (hJ' hj))
    rcases lt_trichotomy i j with h' | h' | h'
    · have := emono j h5.le (i + 1) h'
      omega
    · exact h'
    · have := emono i h4.le (j + 1) h'
      omega
  have hZN : J'.image (fun j => φ (e j + c j)) ⊆ N := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    obtain ⟨_, _, _, _, h3⟩ := hH j (hJ' hj)
    have := hc1 j hj
    exact (h3 (c j) this.1 (by omega)).1
  have hXA : X ⊆ A := (hC.sub).trans hX₀
  obtain ⟨z, hz, x, hx, R, π', hR0, hRl, hRinj, hRadj, hRnew, hRa, hRb, hRπ, hRP⟩ :=
    hC.pend.connect (h := k) hG hm (fun _ => le_rfl) hD hC.clos
      (Z := J'.image fun j => φ (e j + c j)) (X := X') (hZN.trans subset_union_right)
      ((hX'.trans hXA).trans subset_union_left)
      (disjoint_left.2 fun y hy hy' => disjoint_left.1 hC.pend.1 (hXA (hX' hy')) (hZN hy))
      (by rwa [card_image_of_injOn hzinj, hJ'c]) (by rwa [hX'c])
      (fun z _ => (Nat.add_le_add_left (hdeg _ le_rfl hC z) D).trans hd) (fun _ _ => by omega)
      (by
        rw [card_image_of_injOn hzinj, hJ'c, hX'c, ← two_mul]
        have := card_union_le A N
        have := hC.card_le
        omega)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
  obtain ⟨N₁, hN₁, hclos, hng, hblock⟩ := hH j (hJ' hj)
  obtain ⟨hcj, hcl⟩ := hc1 j hj
  obtain ⟨hj1, hj2⟩ := hjn j hj
  have hjlt := hFl j (hJ (hJ' hj))
  have hwj := hw j hjlt
  apply hng
  -- the composite path
  obtain ⟨P, hP0, hP1, hP2⟩ : ∃ P : ℕ → V, P 0 = φ (w j) ∧
      (∀ i, 1 ≤ i → i ≤ c j → P i = φ (e j + i)) ∧ ∀ i, c j ≤ i → P i = R (i - c j) := by
    refine ⟨fun i => if i = 0 then φ (w j) else if i ≤ c j then φ (e j + i) else R (i - c j),
      by simp, fun i hi hi' => ?_, fun i hi => ?_⟩
    · simp only
      rw [ite_eq_right (by omega), ite_eq_left (by simpa using hi')]
    · simp only
      rw [ite_eq_right (by omega)]
      by_cases h1 : i = c j
      · subst h1
        rw [ite_eq_left (by simp), Nat.sub_self, hR0]
      · rw [ite_eq_right (by omega)]
  have hPmem : ∀ i ≤ c j, ∃ a ≤ e j + i, P i = φ a ∧ (i = 0 → a = w j) ∧ (1 ≤ i → a = e j + i) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact ⟨w j, by omega, hP0, fun _ => rfl, by omega⟩
    · exact ⟨e j + i, le_rfl, hP1 i (by omega) hi, fun h' => absurd h' h0, fun _ => rfl⟩
  have hpar1 : ∀ i, 1 ≤ i → i ≤ c j → φ (par (e j + i)) = P (i - 1) := by
    intro i hi hi'
    by_cases h1 : i = 1
    · subst h1
      rw [hp1 j hjlt, ← hP0]
    · rw [hp2 j hjlt i (by omega) (by omega), hP1 (i - 1) (by omega) (by omega),
        show e j + i - 1 = e j + (i - 1) by omega]
  have hsubP : N₁ ∪ (Icc 1 (e (j + 1) - e j - 1)).image P ⊆
      N ∪ (Ioo 0 (2 * k + 1)).image R := by
    refine union_subset (hN₁.trans subset_union_left) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [mem_Icc] at hi
    rcases Nat.lt_or_ge (c j) i with h' | h'
    · rw [hP2 i h'.le]
      exact mem_union_right _ (mem_image_of_mem _ (mem_Ioo.2 ⟨by omega, by omega⟩))
    · rw [hP1 i hi.1 h']
      exact mem_union_left _ (hblock i hi.1 (by omega)).1
  refine ⟨P, π', hP0, ?_, ?_, ?_, ?_, ?_, fun y hy => hRπ y (hN₁ hy), hRP.sub hsubP⟩
  · rw [hP2 _ (by omega), show e (j + 1) - e j - c j = 2 * k + 1 by omega, hRl]
    exact hX' hx
  · -- injectivity
    have hmix : ∀ i ≤ c j, ∀ i', c j < i' → i' ≤ e (j + 1) - e j → P i ≠ P i' := by
      intro i hi i' hi' hi'' hii
      obtain ⟨a, ha, hPa, _⟩ := hPmem i hi
      rw [hPa, hP2 i' hi'.le] at hii
      by_cases h1 : i' - c j = 2 * k + 1
      · rw [h1, hRl] at hii
        exact hC.notMem hsX hX₀ (by omega) (hii ▸ hX' hx)
      · exact hRnew (i' - c j) (mem_Ioo.2 ⟨by omega, by omega⟩)
          (hii ▸ hC.mem hs hX₀ (by omega))
    intro i hi i' hi' hii
    simp only [coe_Icc, Set.mem_Icc] at hi hi'
    rcases Nat.lt_or_ge (c j) i with h1 | h1 <;> rcases Nat.lt_or_ge (c j) i' with h2 | h2
    · rw [hP2 i h1.le, hP2 i' h2.le] at hii
      have := hRinj (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hii
      omega
    · exact absurd hii.symm (hmix i' h2 i h1 hi.2)
    · exact absurd hii (hmix i h1 i' h2 hi'.2)
    · obtain ⟨a, ha, hPa, ha0, ha1⟩ := hPmem i h1
      obtain ⟨b, hb, hPb, hb0, hb1⟩ := hPmem i' h2
      rw [hPa, hPb] at hii
      have := hC.inj (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) hii
      rcases Nat.eq_zero_or_pos i with g1 | g1 <;> rcases Nat.eq_zero_or_pos i' with g2 | g2
      · omega
      · have := ha0 g1
        have := hb1 g2
        omega
      · have := ha1 g1
        have := hb0 g2
        omega
      · have := ha1 g1
        have := hb1 g2
        omega
  · intro i hi
    rcases Nat.lt_or_ge i (c j) with h1 | h1
    · have h2 := hC.adj (e j + (i + 1)) (mem_Icc.2 ⟨by omega, by omega⟩)
      rwa [hpar1 (i + 1) (by omega) (by omega), ← hP1 (i + 1) (by omega) (by omega),
        Nat.add_sub_cancel] at h2
    · rw [hP2 i h1, hP2 (i + 1) (by omega), show i + 1 - c j = i - c j + 1 by omega]
      exact hRadj _ (by omega)
  · intro i hi hi'
    rcases Nat.lt_or_ge (c j) i with h1 | h1
    · rw [hP2 i h1.le]
      exact fun h' => hRnew (i - c j) (mem_Ioo.2 ⟨by omega, by omega⟩)
        (union_subset_union_right hN₁ h')
    · rw [hP1 i hi h1]
      exact (hblock i hi (by omega)).2.1
  · intro i hi hi'
    rcases Nat.lt_or_ge (c j) i with h1 | h1
    · rw [hP2 i h1.le, hP2 (i - 1) (by omega), hP2 (i + 1) (by omega)]
      rcases Nat.lt_or_ge k (i - c j) with h2 | h2
      · right
        rw [hRb _ h2 (by omega)]
        congr 1
        omega
      · left
        rw [hRa _ (by omega) h2]
        congr 1
        omega
    · left
      have h2 := hblock i hi (by omega)
      rw [hP1 i hi h1, hRπ _ h2.1, h2.2.2, hpar1 i hi h1]
end StagePart

/-! ### Covering a set completely -/

section CoverAllPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {m d D Δ : ℕ} {A X₀ : Finset V} {s : V} {par : ℕ → ℕ} {Q : Set ℕ}

/-- The initial state: only the root is placed. -/
private lemma Conf.init (hE : Ext G m A fun _ => d)
    : Conf G m d A X₀ s par Q 0 ∅ X₀ id fun _ => s where
  pend := ⟨disjoint_empty_right _, by simp, by simpa using hE⟩
  clos := by simp
  zero := rfl
  inj := by simp
  adj := by simp
  sub := subset_rfl
  im := by simp
  cov := fun x hx h => absurd hx h
  nim := by simp

/-- Covering `X₀` completely by vertices of `Q`, in `α` stages. Stage `i` consists of the steps
`ν i ≤ j < ν (i + 1)`, and leaves fewer than `M (i + 1)` vertices uncovered. -/
private theorem cover_all (hE : Ext G m A fun _ => d) (hG : Joined G m) (hm : 0 < m) (hs : s ∈ A)
    (hsX : s ∉ X₀) (hX₀ : X₀ ⊆ A) (hpar : ∀ i, 1 ≤ i → par i < i) (hd : D + Δ ≤ d) (hD : 0 < D)
    (n : ℕ) {e w : ℕ → ℕ} (he0 : e 0 = 0)
    (hΔ : ∀ j, ((Icc 1 (e n)).filter fun i => par i = j).card + 1 ≤ Δ)
    (he : ∀ j < n, e j < e (j + 1)) (hw : ∀ j < n, w j ≤ e j)
    (hp1 : ∀ j < n, par (e j + 1) = w j)
    (hp2 : ∀ j < n, ∀ k, 1 < k → k ≤ e (j + 1) - e j → par (e j + k) = e j + k - 1)
    (α : ℕ) {ν : ℕ → ℕ} (hν0 : ν 0 = 0) (hνn : ν α = n) (hν : ∀ i < α, ν i ≤ ν (i + 1))
    {Fl : ℕ → Finset ℕ} (hFl : ∀ i < α, ∀ j ∈ Fl i, ν i ≤ j ∧ j < ν (i + 1)) {k M : ℕ → ℕ}
    (hFlQ : ∀ i < α, ∀ j ∈ Fl i, e (j + 1) ∈ Q ∧ 2 * k i + 2 ≤ e (j + 1) - e j)
    (hM0 : X₀.card ≤ M 0) (hMα : M α ≤ 1) (hα : 0 < α)
    (hM : ∀ i < α, m ≤ M (i + 1) * D ^ k i) (hcard : ∀ i < α, M i + M (i + 1) ≤ (Fl i).card)
    (hroom : ∀ i < α, A.card + e n + 2 * M (i + 1) * (lev D (k i + 1) - 1) + 2 * d * m + 3 * m
      ≤ Fintype.card V) :
    ∃ (N : Finset V) (π : V → V) (φ : ℕ → V), Conf G m d A X₀ s par Q (e n) N ∅ π φ := by
  classical
  have νmono : ∀ j ≤ α, ∀ i ≤ j, ν i ≤ ν j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge j i with h2 | h2
      · rw [show i = j + 1 by omega]
      · exact (ih (by omega) i h2).trans (hν j (by omega))
  have emono : ∀ j ≤ n, ∀ i ≤ j, e i ≤ e j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge j i with h2 | h2
      · rw [show i = j + 1 by omega]
      · exact (ih (by omega) i h2).trans (he j (by omega)).le
  have run : ∀ i ≤ α, ∃ (N X : Finset V) (π : V → V) (φ : ℕ → V),
      Conf G m d A X₀ s par Q (e (ν i)) N X π φ ∧ X.card ≤ M i ∧ (0 < i → X.card < M i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, X₀, id, fun _ => s, ?_, hM0, by omega⟩
      rw [hν0, he0]
      exact Conf.init hE
    | succ i ih =>
      intro hi
      obtain ⟨N, X, π, φ, hC, hX, _⟩ := ih (by omega)
      have hi' : i < α := hi
      have hνi := hν i hi'
      have hνn' : ν (i + 1) ≤ n := hνn ▸ νmono α le_rfl (i + 1) hi
      have hlen : ν i + (ν (i + 1) - ν i) = ν (i + 1) := by omega
      have hcF : ((Fl i).image fun j => j - ν i).card = (Fl i).card :=
        card_image_of_injOn fun a ha b hb hab => by
          have := hFl i hi' a ha
          have := hFl i hi' b hb
          have hab' : a - ν i = b - ν i := hab
          omega
      have hen := emono n le_rfl _ hνn'
      obtain ⟨N', X', π', φ', hC', hX', hlt⟩ := Conf.stage (D := D) (Δ := Δ) hG hm hs hsX hX₀ hpar
        hd hD (ν (i + 1) - ν i) (e := fun j => e (ν i + j)) (w := fun j => w (ν i + j))
        (fun j => by
          refine le_trans (Nat.add_le_add_right (card_le_card fun a ha => ?_) 1) (hΔ j)
          simp only [hlen, mem_filter, mem_Icc] at ha ⊢
          exact ⟨⟨ha.1.1, ha.1.2.trans hen⟩, ha.2⟩)
        (fun j hj => he (ν i + j) (by omega)) (fun j hj => hw (ν i + j) (by omega))
        (fun j hj => hp1 (ν i + j) (by omega)) (fun j hj => hp2 (ν i + j) (by omega))
        ((Fl i).image fun j => j - ν i)
        (fun j hj => by
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
          have := hFl i hi' a ha
          omega)
        (k := k i) (M := M (i + 1))
        (fun j hj => by
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
          have h1 := hFl i hi' a ha
          have h2 := hFlQ i hi' a ha
          have h3 : ν i + (a - ν i) = a := by omega
          have h4 : ν i + (a - ν i + 1) = a + 1 := by omega
          simp only [h3, h4]
          exact h2)
        (hM i hi') (by
          have := hroom i hi'
          simp only [hlen]
          omega)
        (N₀ := N) (X₁ := X) (π₀ := π) (φ₀ := φ) (by simpa using hC)
        (by rw [hcF]; have := hcard i hi'; omega)
      simp only [hlen] at hC'
      exact ⟨N', X', π', φ', hC', hlt.le, fun _ => hlt⟩
  obtain ⟨N, X, π, φ, hC, _, hlt⟩ := run α le_rfl
  have : X = ∅ := by
    have := hlt hα
    rw [← card_eq_zero]
    omega
  rw [hνn, this] at hC
  exact ⟨N, π, φ, hC⟩
end CoverAllPart

/-! ### Routes, zones and tree shapes -/

section DefsPart
open Finset Filter unitInterval

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Probability that `G(V, p)` is not in `𝒜`. -/
private noncomputable def Fail (p : I) (𝒜 : Set (SimpleGraph V)) : ℝ :=
  (SimpleGraph.binomialRandom V p).real 𝒜ᶜ

/-- `mid` lists the internal vertices of a path of `G` from `u` to `v`. -/
private def Route (G : SimpleGraph V) (u v : V) (mid : List V) : Prop :=
  (u :: (mid ++ [v])).IsChain G.Adj

/-- All internal vertices of a family of routes. -/
private def cov {ι : Type*} [Fintype ι] (mid : ι → List V) : Finset V :=
  univ.biUnion fun i => (mid i).toFinset

/-- A family of routes with pairwise disjoint interiors. -/
private structure RouteSys (G : SimpleGraph V) {ι : Type*} (u v : ι → V) (mid : ι → List V)
    : Prop where
  route : ∀ i, Route G (u i) (v i) (mid i)
  nodup : ∀ i, (mid i).Nodup
  disj : ∀ i j, i ≠ j → (mid i).Disjoint (mid j)

/-- `Z` is spanned by a path of `G`. -/
private def HamOn (G : SimpleGraph V) (Z : Finset V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = Z ∧ l.IsChain G.Adj

/-- Sets of at most a quarter of `Z` double inside `Z`. -/
private def Expander (G : SimpleGraph V) (Z : Finset V) : Prop :=
  ∀ U ⊆ Z, 0 < U.card → 4 * U.card ≤ Z.card → 2 * U.card ≤ (nbIn G U (Z \ U)).card

/-- Any two disjoint subsets of `Ω` of size at least `m` span an edge. -/
private def JoinedOn (G : SimpleGraph V) (Ω : Finset V) (m : ℕ) : Prop :=
  ∀ X ⊆ Ω, ∀ Y ⊆ Ω, m ≤ X.card → m ≤ Y.card → Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

/-- The edges of `G` between different classes of `cls`. -/
private def cut (cls : V → V) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ cls x ≠ cls y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- What a zone `A` must satisfy for linking through it: endpoints lie in `S`, links have at least
`2 * h` internal vertices, and what is left over (at least `zmin` vertices) spans a path of `Gh`. -/
private structure LevelOK (G₀ Gh : SimpleGraph V) (A S : Finset V) (m d h zmin : ℕ) : Prop where
  disj : Disjoint A S
  joined : JoinedOn G₀ (A ∪ S) m
  expand : ∀ U ⊆ A ∪ S, U.card ≤ 2 * m → d * U.card ≤ (nbIn G₀ U A).card
  ham : ∀ Z ⊆ A, zmin ≤ Z.card → Expander G₀ Z → HamOn Gh Z
  hd : 4 ≤ d
  hm : 0 < m
  hh : m ≤ d ^ h
  hh' : d ^ h ≤ d * m

/-- Any `z` vertices of `A` with property `Ψ` can, together with `Res`, be split into routes from
`u i` to `v i` with `κ i` internal vertices and a set with property `Φ`. -/
private def Comp (G : SimpleGraph V) {ι : Type*} [Fintype ι] (A Res : Finset V) (z : ℕ)
    (u v : ι → V)
    (κ : ι → ℕ) (Ψ Φ : Finset V → Prop) : Prop :=
  ∀ Z ⊆ A, Z.card = z → Ψ Z → ∃ mid : ι → List V, RouteSys G u v mid ∧
    (∀ i, (mid i).length = κ i) ∧ cov mid ⊆ Z ∪ Res ∧ Φ ((Z ∪ Res) \ cov mid)

/-- `U` contains leaves matched to `M`, and a copy of the branches `D3` hanging at `s`. Here `t` is
the root of the tree, placed at `s`, and `D3` is a union of branches at `t`. -/
private def Fill (G : SimpleGraph V) {W : Type*} [DecidableEq W] (t : W) (par : W → W)
    (D3 : Finset W)
    (s : V) (M U : Finset V) : Prop :=
  ∃ (μ : V → V) (ψ : W → V), Set.InjOn μ M ∧ (∀ x ∈ M, μ x ∈ U ∧ G.Adj x (μ x)) ∧
    Set.InjOn ψ D3 ∧ (∀ x ∈ D3, ψ x ∈ U ∧ ∀ y ∈ M, ψ x ≠ μ y) ∧
    ∀ x ∈ D3, G.Adj (if par x = t then s else ψ (par x)) (ψ x)

/-- The rooted tree `(t, par)` embeds into `G`. -/
private def TreeIn (G : SimpleGraph V) {W : Type*} (t : W) (par : W → W) : Prop :=
  ∃ ψ : W → V, Function.Injective ψ ∧ ∀ x, x ≠ t → G.Adj (ψ (par x)) (ψ x)

/-- A union `D3` of branches at the root `t` of a rooted tree with at most `Δ` children per
vertex. -/
private structure Branches {W : Type*} [Fintype W] [DecidableEq W] (Δ : ℕ) (t : W) (par : W → W)
    (dep : W → ℕ) (D3 : Finset W) : Prop where
  dep_par : ∀ x, x ≠ t → dep x = dep (par x) + 1
  deg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ
  t_notMem : t ∉ D3
  down : ∀ x ∈ D3, par x = t ∨ par x ∈ D3
  up : ∀ x, x ∉ D3 → x ≠ t → par x ∉ D3

/-- A rooted tree with branches `D3`, disjoint bare vertical paths `β i 0, …, β i k` (`β i 0` on
top; every vertex on them has exactly one child), and a set `Q` of vertices with a leaf child
`lf q`. -/
private structure Shape {W : Type*} [Fintype W] [DecidableEq W] (Δ k : ℕ) (t : W) (par : W → W)
    (dep : W → ℕ) (D3 : Finset W) {ι : Type*} (β : ι → ℕ → W) (Q : Finset W) (lf : W → W) : Prop
    extends Branches Δ t par dep D3 where
  beta_inj : ∀ i j i' j', j ≤ k → j' ≤ k → β i j = β i' j' → i = i' ∧ j = j'
  beta_par : ∀ i j, j < k → par (β i (j + 1)) = β i j
  beta_child : ∀ i j, j < k → ∀ x, x ≠ t → par x = β i j → x = β i (j + 1)
  beta_notMem : ∀ i j, j ≤ k → β i j ≠ t ∧ β i j ∉ D3
  beta_last : ∀ i, ∃ x, x ≠ t ∧ par x = β i k
  lf_par : ∀ q ∈ Q, lf q ≠ t ∧ par (lf q) = q
  lf_leaf : ∀ q ∈ Q, ∀ x, x ≠ t → par x ≠ lf q
  Q_notMem : ∀ q ∈ Q, q ≠ t ∧ q ∉ D3 ∧ lf q ∉ D3

/-- The interface between the upper half (`levels_embed`) and the constructions below it. -/
private def BaseOK (Δ w m₀ : ℕ) (Gb : SimpleGraph V) (cls : V → V) (W₀ Res M : Finset V)
    {ι : Type} [Fintype ι] (u v : ι → V) (κ : ι → ℕ) : Prop :=
  ∀ G, Gb ≤ G → ∀ s, s ∉ W₀ → s ∉ Res → s ∉ M → (∀ i, u i ≠ s ∧ v i ≠ s) →
    ∀ Z ⊆ W₀, HamOn (cut cls G) Z →
    (∀ U ⊆ insert s Z, U.card ≤ 2 * m₀ → (Δ + 4) * U.card ≤ (nbIn G U Z).card) →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (t : W) (par : W → W) (dep : W → ℕ) (D3 : Finset W),
    Branches Δ t par dep D3 → w ≤ D3.card → D3.card ≤ Δ * w →
    Z.card + Res.card = D3.card + M.card + ∑ i, κ i →
    ∃ mid : ι → List V, RouteSys G u v mid ∧ (∀ i, (mid i).length = κ i) ∧ cov mid ⊆ Z ∪ Res ∧
      Fill G t par D3 s M ((Z ∪ Res) \ cov mid)

/-- Leaf layers `c i t`, `t < s`, of base points `i ∈ J`, and a symmetric set `M` of triples
`(i, j, t)`: edges `c i t -- c j t` of `G`, forming a matching in every layer, with at least `y`
triples between any two disjoint `X, Y ⊆ J` of at least `|J| / a` points. -/
private structure Gadget (G : SimpleGraph V) (J : Finset V) (c : V → ℕ → V) (s : ℕ)
    (M : Finset (V × V × ℕ)) (a y : ℕ) : Prop where
  mem : ∀ i j t, (i, j, t) ∈ M → i ∈ J ∧ j ∈ J ∧ i ≠ j ∧ t < s ∧ G.Adj (c i t) (c j t)
  symm : ∀ i j t, (i, j, t) ∈ M → (j, i, t) ∈ M
  matching : ∀ i j j' t, (i, j, t) ∈ M → (i, j', t) ∈ M → j = j'
  dense : ∀ X ⊆ J, ∀ Y ⊆ J, Disjoint X Y → J.card ≤ a * X.card → J.card ≤ a * Y.card →
    y ≤ (M.filter fun e => e.1 ∈ X ∧ e.2.1 ∈ Y).card

/-- An absorbing device for `R`: any `ρ` vertices of `R`, together with `Yr`, split into routes and
leaves matched to `M`. -/
private def DevOK (G : SimpleGraph V) (R Yr M : Finset V) (ρ : ℕ) {ι : Type} [Fintype ι]
    (u v : ι → V)
    (κ : ι → ℕ) : Prop :=
  ∀ U ⊆ R, U.card = ρ → ∃ (mid : ι → List V) (μ : V → V), RouteSys G u v mid ∧
    (∀ i, (mid i).length = κ i) ∧ cov mid ⊆ U ∪ Yr ∧ Set.InjOn μ M ∧
    ∀ x ∈ M, μ x ∈ (U ∪ Yr) \ cov mid ∧ G.Adj x (μ x)

end

/-- The graphs containing all trees of a given shape: `n / (b k)` bare paths of length `k`, at
least `qn` vertices with a leaf child, and branches at the root with between `w` and `Δ w`
vertices. -/
private def GoodT (n Δ b k w qn : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
    (β : Fin (n / (b * k)) → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
    Shape Δ k t par dep D3 β Q lf → qn ≤ Q.card → w ≤ D3.card → D3.card ≤ Δ * w → TreeIn G t par}

/-- The graphs containing all trees with many leaves (Case A). -/
private def GoodA (n Δ b k₀ : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
    (β : Fin 0 → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
    Shape Δ 2 t par dep D3 β Q lf → n ≤ b * k₀ * Q.card → n ≤ 3 * D3.card → TreeIn G t par}

/-- Branching number used in linking when the bare paths have length `k`. -/
private noncomputable def dOf (Δ n k : ℕ) : ℕ := ⌈10 * (Δ + 4) * Real.exp (1000 * Real.log n / k)⌉₊

/-- Smallest length of bare paths used: `10 ^ 4 log n / log log n`. -/
private noncomputable def kLo (n : ℕ) : ℕ := ⌈10 ^ 4 * Real.log n / Real.log (Real.log n)⌉₊

/-- Largest length of bare paths used: `log n ^ 2`. -/
private noncomputable def kHi (n : ℕ) : ℕ := ⌊Real.log n ^ 2⌋₊
end DefsPart

/-! ### Linking pairs of vertices by disjoint paths -/

section LinksAPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem nbIn_mono [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') {U U' W W' : Finset V}
    (hU : U ⊆ U')
    (hW : W ⊆ W') : nbIn G U W ⊆ nbIn G' U' W' := by
  classical
  have := Fintype.ofFinite V
  intro y hy
  obtain ⟨hyW, x, hx, hxy⟩ := mem_nbIn.1 hy
  exact mem_nbIn.2 ⟨hW hyW, x, hU hx, h hxy⟩

omit [Fintype V] [DecidableEq V] in
private theorem JoinedOn.mono {G G' : SimpleGraph V} {Ω Ω' : Finset V} {m m' : ℕ}
    (h : JoinedOn G Ω m)
    (hG : G ≤ G') (hΩ : Ω' ⊆ Ω) (hm : m ≤ m') : JoinedOn G' Ω' m' := by
  intro X hX Y hY hXm hYm hXY
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    h X (hX.trans hΩ) Y (hY.trans hΩ) (hm.trans hXm) (hm.trans hYm) hXY
  exact ⟨x, hx, y, hy, hG hxy⟩

omit [Fintype V] in
private theorem HamOn.mono {G G' : SimpleGraph V} {Z : Finset V} (h : HamOn G Z) (hG : G ≤ G') :
    HamOn G' Z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, h3.imp fun _ _ hab => hG hab⟩

omit [Fintype V] [DecidableEq V] in
private lemma lnk_route_mono {G G' : SimpleGraph V} {u v : V} {l : List V} (h : Route G u v l)
    (hG : G ≤ G') : Route G' u v l :=
  List.IsChain.imp (fun _ _ hab => hG hab) h

omit [Fintype V] [DecidableEq V] in
private theorem RouteSys.mono {G G' : SimpleGraph V} {ι : Type*} {u v : ι → V} {mid : ι → List V}
    (h : RouteSys G u v mid) (hG : G ≤ G') : RouteSys G' u v mid :=
  ⟨fun i => lnk_route_mono (h.route i) hG, h.nodup, h.disj⟩

omit [Fintype V] in
private lemma lnk_mem_cov {ι : Type*} [Fintype ι] {mid : ι → List V} {x : V} :
    x ∈ cov mid ↔ ∃ i, x ∈ mid i := by simp [cov]

omit [Fintype V] in
/-- The internal vertices of a path given as a function on indices. -/
private lemma lnk_path_list {G : SimpleGraph V} {P : ℕ → V} {n : ℕ}
    (hinj : Set.InjOn P (Icc 0 (n + 1) : Finset ℕ))
    (hadj : ∀ k < n + 1, G.Adj (P k) (P (k + 1))) :
    ∃ l : List V, l.length = n ∧ l.Nodup ∧ l.toFinset = (Ioo 0 (n + 1)).image P ∧
      Route G (P 0) (P (n + 1)) l := by
  refine ⟨(List.range n).map fun k => P (k + 1), by simp, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    have := hinj (by simp only [coe_Icc, Set.mem_Icc]; omega)
      (by simp only [coe_Icc, Set.mem_Icc]; omega) hij
    omega
  · ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, mem_image, mem_Ioo]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k + 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k - 1, by omega, by rw [Nat.sub_add_cancel hk.1]⟩
  · have h1 : P 0 :: ((List.range n).map (fun k => P (k + 1)) ++ [P (n + 1)]) =
        (List.range (n + 2)).map P := by
      rw [List.range_succ, List.range_succ_eq_map]
      simp [Function.comp_def]
    rw [Route, h1, List.isChain_map, List.isChain_range]
    exact fun k hk => hadj k (by omega)

private lemma lnk_lev_le {D : ℕ} (hD : 2 ≤ D) (h : ℕ) : lev D h ≤ D ^ h := by
  induction h with
  | zero => simp [lev]
  | succ h ih =>
    rw [lev_succ', pow_succ]
    nlinarith

/-- Linking many pairs of occupied vertices by disjoint paths of given lengths, keeping
extendability. The capacity of a vertex drops by at most one, and only if a path passes it. -/
private theorem Ext.link_all {G : SimpleGraph V} {m d D h N : ℕ} {A : Finset V} {r : V → ℕ}
    (hE : Ext G m A r) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 2 ≤ D)
    (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m) (hr : ∀ x, x ∉ A → D ≤ r x) (a b : Fin N → V)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : Function.Injective (Sum.elim a b))
    (hra : ∀ i, D ≤ r (a i)) (hrb : ∀ i, D ≤ r (b i)) (q : Fin N → ℕ) (hq : ∀ i, 2 * h ≤ q i)
    (hroom : A.card + ∑ i, q i + 12 * (d + D) * m ≤ Fintype.card V) :
    ∃ mid : Fin N → List V, RouteSys G a b mid ∧ (∀ i, (mid i).length = q i) ∧
      Disjoint (cov mid) A ∧ ∃ r' : V → ℕ, Ext G m (A ∪ cov mid) r' ∧ (∀ x, r' x ≤ r x) ∧
        (∀ x, r x - 1 ≤ r' x) ∧
        ∀ x, x ∉ cov mid → (∀ i, a i ≠ x ∧ b i ≠ x) → r' x = r x := by
  classical
  have hne : ∀ i j, a i ≠ b j := fun i j hij => by
    have := @hab (Sum.inl i) (Sum.inr j) hij
    simp at this
  have hainj : ∀ i j, a i = a j → i = j := fun i j hij => by
    simpa using @hab (Sum.inl i) (Sum.inl j) hij
  have hbinj : ∀ i j, b i = b j → i = j := fun i j hij => by
    simpa using @hab (Sum.inr i) (Sum.inr j) hij
  suffices H : ∀ k ≤ N, ∃ mid : Fin N → List V, (∀ i, k ≤ i.1 → mid i = []) ∧
      (∀ i, i.1 < k → Route G (a i) (b i) (mid i) ∧ (mid i).length = q i) ∧
      (∀ i, (mid i).Nodup) ∧ (∀ i j, i ≠ j → (mid i).Disjoint (mid j)) ∧
      Disjoint (cov mid) A ∧ ∃ r' : V → ℕ, Ext G m (A ∪ cov mid) r' ∧ (∀ x, r' x ≤ r x) ∧
        (∀ x, r x - 1 ≤ r' x) ∧
        ∀ x, x ∉ cov mid → (∀ i, i.1 < k → a i ≠ x ∧ b i ≠ x) → r' x = r x by
    obtain ⟨mid, _, h1, h2, h3, h4, r', h5, h6, h7, h8⟩ := H N le_rfl
    exact ⟨mid, ⟨fun i => (h1 i i.2).1, h2, h3⟩, fun i => (h1 i i.2).2, h4, r', h5, h6, h7,
      fun x hx hx' => h8 x hx fun i _ => hx' i⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => [], fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ => List.nodup_nil, fun _ _ _ => List.disjoint_nil_left _, ?_, r, ?_,
      fun _ => le_rfl, fun _ => Nat.sub_le _ _, fun _ _ _ => rfl⟩
    · rw [disjoint_left]
      intro x hx
      simp [lnk_mem_cov] at hx
    · have h0 : cov (fun _ : Fin N => ([] : List V)) = ∅ := by
        ext x
        simp [lnk_mem_cov]
      rwa [h0, union_empty]
  | succ k ih =>
    intro hk
    obtain ⟨mid, h1, h2, h3, h4, h5, r', h6, h7, h8, h9⟩ := ih (by omega)
    set i₀ : Fin N := ⟨k, hk⟩ with hi₀
    have hcovA : ∀ x ∈ A, x ∉ cov mid := fun x hx hx' => disjoint_left.1 h5 hx' hx
    have hra' : r' (a i₀) = r (a i₀) := h9 _ (hcovA _ (ha _)) fun i hi =>
      ⟨fun h' => by have := hainj _ _ h'; subst this; exact absurd hi (lt_irrefl _),
        fun h' => hne _ _ h'.symm⟩
    have hrb' : r' (b i₀) = r (b i₀) := h9 _ (hcovA _ (hb _)) fun i hi =>
      ⟨hne _ _, fun h' => by have := hbinj _ _ h'; subst this; exact absurd hi (lt_irrefl _)⟩
    have hcard : (A ∪ cov mid).card + q i₀ ≤ A.card + ∑ i, q i := by
      have e1 : (cov mid).card ≤ ∑ i, (mid i).length :=
        card_biUnion_le.trans (sum_le_sum fun i _ => List.toFinset_card_le _)
      have e2 : ∑ i, ((mid i).length + if i = i₀ then q i₀ else 0) ≤ ∑ i, q i := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with hi
        · subst hi
          simp [h1 i₀ le_rfl]
        · rcases Nat.lt_or_ge i.1 k with hik | hik
          · simp [(h2 i hik).2]
          · simp [h1 i hik]
      rw [sum_add_distrib, sum_ite_eq' univ i₀ fun _ => q i₀] at e2
      simp only [mem_univ, ite_true] at e2
      have e3 := card_union_le A (cov mid)
      omega
    have hlev := lnk_lev_le hD h
    obtain ⟨P, hP0, hP1, hP2, hP3, hP4, hP5⟩ := h6.connect (p := q i₀ - 2 * h) (h := h) (D := D)
      hG hm (fun x => (h7 x).trans (hd x)) (by omega) hh (mem_union_left _ (ha i₀))
      (mem_union_left _ (hb i₀)) (hne _ _) (hra'.symm ▸ hra i₀) (hrb'.symm ▸ hrb i₀)
      (fun x hx => by
        rw [mem_union, not_or] at hx
        rw [h9 x hx.2 fun i _ => ⟨fun h' => hx.1 (h' ▸ ha i), fun h' => hx.1 (h' ▸ hb i)⟩]
        exact hr x hx.1)
      (by
        have := hq i₀
        have e1 : 12 * (d + D) * m = 12 * (d * m) + 12 * (D * m) := by ring
        have e2 : 2 * d * m = 2 * (d * m) := by ring
        have e3 : 2 * m ≤ D * m := Nat.mul_le_mul_right m hD
        omega)
    have hqi : q i₀ - 2 * h + 2 * h = q i₀ := Nat.sub_add_cancel (hq i₀)
    rw [hqi] at hP1 hP2 hP3 hP4 hP5
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := lnk_path_list hP2 hP3
    rw [hP0, hP1] at hl4
    have hlA : ∀ x ∈ l, x ∉ A ∪ cov mid := by
      intro x hx
      rw [← List.mem_toFinset, hl3, mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact hP4 j hj
    have hlcov : ∀ x ∈ l, ∀ i, x ∉ mid i := fun x hx i hxi =>
      hlA x hx (mem_union_right _ (lnk_mem_cov.2 ⟨i, hxi⟩))
    have hcov' : cov (Function.update mid i₀ l) = cov mid ∪ l.toFinset := by
      ext x
      rw [mem_union, lnk_mem_cov, lnk_mem_cov, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hii : i = i₀
        · subst hii
          rw [Function.update_self] at hi
          exact Or.inr hi
        · rw [Function.update_of_ne hii] at hi
          exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | hx)
        · have hii : i ≠ i₀ := by
            rintro rfl
            simp [h1 i₀ le_rfl] at hi
          exact ⟨i, by rwa [Function.update_of_ne hii]⟩
        · exact ⟨i₀, by rwa [Function.update_self]⟩
    have himg : ∀ x, x ∈ (Icc 0 (q i₀ + 1)).image P ↔ x = a i₀ ∨ x = b i₀ ∨ x ∈ l := by
      intro x
      rw [← List.mem_toFinset, hl3, mem_image, mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [mem_Icc] at hj
        by_cases hj0 : j = 0
        · exact Or.inl (hj0 ▸ hP0)
        by_cases hj1 : j = q i₀ + 1
        · exact Or.inr (Or.inl (hj1 ▸ hP1))
        exact Or.inr (Or.inr ⟨j, mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
      · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, by simp, hP0⟩
        · exact ⟨q i₀ + 1, by simp, hP1⟩
        · rw [mem_Ioo] at hj
          exact ⟨j, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
    refine ⟨Function.update mid i₀ l, ?_, ?_, ?_, ?_, ?_,
      fun x => r' x - if x ∈ (Icc 0 (q i₀ + 1)).image P then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [Function.update_of_ne (by rintro rfl; simp [hi₀] at hi)]
      exact h1 i (by omega)
    · intro i hi
      by_cases hii : i = i₀
      · subst hii
        rw [Function.update_self]
        exact ⟨hl4, hl1⟩
      · rw [Function.update_of_ne hii]
        refine h2 i ?_
        have : i.1 ≠ k := fun h' => hii (Fin.ext h')
        omega
    · intro i
      by_cases hii : i = i₀
      · subst hii
        rwa [Function.update_self]
      · rw [Function.update_of_ne hii]
        exact h3 i
    · intro i j hij
      by_cases hii : i = i₀
      · subst hii
        rw [Function.update_self, Function.update_of_ne hij.symm]
        exact fun x hx hx' => hlcov x hx j hx'
      · by_cases hjj : j = i₀
        · subst hjj
          rw [Function.update_self, Function.update_of_ne hii]
          exact fun x hx hx' => hlcov x hx' i hx
        · rw [Function.update_of_ne hii, Function.update_of_ne hjj]
          exact h4 i j hij
    · rw [hcov', disjoint_union_left]
      exact ⟨h5, disjoint_left.2 fun x hx hx' =>
        hlA x (List.mem_toFinset.1 hx) (mem_union_left _ hx')⟩
    · rw [hcov', hl3, ← union_assoc]
      exact hP5
    · exact fun x => (Nat.sub_le _ _).trans (h7 x)
    · intro x
      simp only
      split_ifs with hx
      · refine Nat.sub_le_sub_right (le_of_eq ?_) 1
        rw [himg] at hx
        rcases hx with rfl | rfl | hx
        · exact hra'.symm
        · exact hrb'.symm
        · have := hlA x hx
          rw [mem_union, not_or] at this
          exact (h9 x this.2 fun i _ =>
            ⟨fun h' => this.1 (h' ▸ ha i), fun h' => this.1 (h' ▸ hb i)⟩).symm
      · exact h8 x
    · intro x hx hx'
      rw [hcov', mem_union, not_or, List.mem_toFinset] at hx
      have h0 := hx' i₀ (by simp [hi₀])
      have hn : x ∉ (Icc 0 (q i₀ + 1)).image P := by
        rw [himg]
        rintro (h' | h' | h')
        · exact h0.1 h'.symm
        · exact h0.2 h'.symm
        · exact hx.2 h'
      simp only [hn, ite_false, Nat.sub_zero]
      exact h9 x hx.1 fun i hi => hx' i (by omega)

omit [Fintype V] in
private theorem expander_of [Finite V] {G : SimpleGraph V} {Z : Finset V} {m : ℕ}
    (hJ : JoinedOn G Z m)
    (hE : ∀ U ⊆ Z, U.card ≤ 2 * m → 4 * U.card ≤ (nbIn G U Z).card) (hz : 8 * m ≤ Z.card) :
    Expander G Z := by
  have := Fintype.ofFinite V
  intro U hU h0 h4
  rcases Nat.lt_or_ge (2 * m) U.card with hlt | hge
  · by_contra hc
    have e1 : m ≤ ((Z \ U) \ nbIn G U (Z \ U)).card := by
      have h1 := le_card_sdiff (nbIn G U (Z \ U)) (Z \ U)
      have h2 := le_card_sdiff U Z
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := hJ U hU _ (sdiff_subset.trans sdiff_subset) (by omega) e1
      (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx)
    rw [mem_sdiff] at hy
    exact hy.2 (mem_nbIn.2 ⟨hy.1, x, hx, hxy⟩)
  · have h1 := hE U hU hge
    have h2 : nbIn G U Z ⊆ nbIn G U (Z \ U) ∪ U := by
      intro y hy
      obtain ⟨hyZ, hy'⟩ := mem_nbIn.1 hy
      by_cases hyU : y ∈ U
      · exact mem_union_right _ hyU
      · exact mem_union_left _ (mem_nbIn.2 ⟨mem_sdiff.2 ⟨hyZ, hyU⟩, hy'⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    omega

omit [Fintype V] [DecidableEq V] in
/-- Disjoint stars, in layers. -/
private theorem stars [Finite V] {G : SimpleGraph V} {J P : Finset V} {q : ℕ}
    (h : ∀ U ⊆ J, q * U.card ≤ (nbIn G U P).card) :
    ∃ c : V → ℕ → V, (∀ i ∈ J, ∀ t < q, c i t ∈ P ∧ G.Adj i (c i t)) ∧
      ∀ i ∈ J, ∀ i' ∈ J, ∀ t < q, ∀ t' < q, c i t = c i' t' → i = i' ∧ t = t' := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ S : Finset (J × Fin q),
      S.card ≤ (S.biUnion fun x => nbIn G {x.1.1} P).card := by
    intro S
    set U : Finset V := S.image fun x => x.1.1 with hU
    have hUJ : U ⊆ J := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.1 hx
      exact y.1.2
    have h1 : nbIn G U P ⊆ S.biUnion fun x => nbIn G {x.1.1} P := by
      intro y hy
      obtain ⟨hyP, x, hx, hxy⟩ := mem_nbIn.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
      exact mem_biUnion.2 ⟨z, hz, mem_nbIn.2 ⟨hyP, _, mem_singleton_self _, hxy⟩⟩
    refine le_trans ?_ ((h U hUJ).trans (card_le_card h1))
    have h2 := card_le_mul_card_image (s := S) (f := fun x => x.1.1) q (fun b _ => by
      refine (card_le_card_of_injOn (fun x => x.2) (fun _ _ => mem_coe.2 (mem_univ _))
        (fun x hx y hy hxy => ?_)).trans_eq (by simp : (univ : Finset (Fin q)).card = q)
      simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      exact Prod.ext (Subtype.ext (hx.2.trans hy.2.symm)) hxy)
    exact h2
  obtain ⟨f, hf, hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 key
  refine ⟨fun i t => if h' : i ∈ J ∧ t < q then f (⟨i, h'.1⟩, ⟨t, h'.2⟩) else i, ?_, ?_⟩
  · intro i hi t ht
    simp only [hi, ht, and_self, dite_true]
    obtain ⟨h1, x, hx, h2⟩ := mem_nbIn.1 (hf' (⟨i, hi⟩, ⟨t, ht⟩))
    obtain rfl := mem_singleton.1 hx
    exact ⟨h1, h2⟩
  · intro i hi i' hi' t ht t' ht' heq
    simp only [hi, ht, hi', ht', and_self, dite_true] at heq
    have := hf heq
    simpa using this

omit [Fintype V] in
/-- After removing few vertices, small sets expand into each of several targets. -/
private theorem exists_expanding_fam [Finite V] {G : SimpleGraph V} {Ω : Finset V} {m e : ℕ}
    (hm : 0 < m)
    (hJ : JoinedOn G Ω m) (W : Fin e → Finset V) (d : Fin e → ℕ) (hW : ∀ i, W i ⊆ Ω)
    (hWc : ∀ i, (3 * d i + 2 * e + 6) * m ≤ (W i).card) :
    ∃ B ⊆ Ω, B.card ≤ e * m ∧ ∀ i, ∀ U ⊆ Ω \ B, U.card ≤ 2 * m →
      d i * U.card ≤ (nbIn G U (W i \ B)).card := by
  classical
  have := Fintype.ofFinite V
  have _ := hm
  let good : Finset (Fin e → Finset V) := univ.filter fun B =>
    ∀ i, B i ⊆ Ω ∧ (B i).card ≤ m ∧
      (nbIn G (B i) (W i \ univ.biUnion B)).card ≤ d i * (B i).card
  obtain ⟨B, hB, hmax⟩ := good.exists_max_image (fun B => (univ.biUnion B).card)
    ⟨fun _ => ∅, mem_filter.2 ⟨mem_univ _, fun i => ⟨empty_subset _, by simp, by
      rw [card_eq_zero.2 (by ext y; simp [mem_nbIn])]
      exact Nat.zero_le _⟩⟩⟩
  simp only [good, mem_filter, mem_univ, true_and] at hB hmax
  set T := univ.biUnion B with hT
  have hTc : T.card ≤ e * m := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => (hB i).2.1).trans ?_)
    simp
  refine ⟨T, biUnion_subset.2 fun i _ => (hB i).1, hTc, fun i U hUB hU => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hU0 : 0 < U.card := by
    by_contra h0
    simp [show U.card = 0 by omega] at hlt
  have hUT : Disjoint U T := disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (hUB hx)).2 hx'
  have hBT : ∀ j, B j ⊆ T := fun j => subset_biUnion_of_mem B (mem_univ j)
  have hc : (B i ∪ U).card = (B i).card + U.card :=
    card_union_of_disjoint (hUT.mono_right (hBT i)).symm
  have hTU : univ.biUnion (Function.update B i (B i ∪ U)) = T ∪ U := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union, hT]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self, mem_union] at hj
        exact hj.imp (fun h' => ⟨j, h'⟩) id
      · rw [Function.update_of_ne hji] at hj
        exact Or.inl ⟨j, hj⟩
    · rintro (⟨j, hj⟩ | hx)
      · by_cases hji : j = i
        · subst hji
          exact ⟨j, by rw [Function.update_self]; exact mem_union_left _ hj⟩
        · exact ⟨j, by rwa [Function.update_of_ne hji]⟩
      · exact ⟨i, by rw [Function.update_self]; exact mem_union_right _ hx⟩
  have hsub : nbIn G (B i ∪ U) (W i \ (T ∪ U)) ⊆ nbIn G (B i) (W i \ T) ∪ nbIn G U (W i \ T) := by
    intro y hy
    obtain ⟨hyW, x, hx, hxy⟩ := mem_nbIn.1 hy
    rw [mem_sdiff, mem_union, not_or] at hyW
    have hyW' : y ∈ W i \ T := mem_sdiff.2 ⟨hyW.1, hyW.2.1⟩
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_nbIn.2 ⟨hyW', x, hx, hxy⟩)
    · exact mem_union_right _ (mem_nbIn.2 ⟨hyW', x, hx, hxy⟩)
  have hN : (nbIn G (B i ∪ U) (W i \ (T ∪ U))).card ≤ d i * (B i ∪ U).card := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [hc, mul_add]
    have := (hB i).2.2
    omega
  have hUΩ : U ⊆ Ω := hUB.trans sdiff_subset
  have hBU : B i ∪ U ⊆ Ω := union_subset (hB i).1 hUΩ
  have hbig : m < (B i ∪ U).card := by
    by_contra hle
    have h1 := hmax (Function.update B i (B i ∪ U)) (fun j => by
      rw [hTU]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact ⟨hBU, not_lt.1 hle, hN⟩
      · rw [Function.update_of_ne hji]
        exact ⟨(hB j).1, (hB j).2.1, (card_le_card (nbIn_mono le_rfl le_rfl
          (sdiff_subset_sdiff le_rfl subset_union_left))).trans (hB j).2.2⟩)
    rw [hTU, card_union_of_disjoint hUT.symm] at h1
    omega
  have hmiss : ((W i \ (T ∪ U)) \ nbIn G (B i ∪ U) (W i \ (T ∪ U))).card < m := by
    by_contra hge
    obtain ⟨x, hx, y, hy, hxy⟩ := hJ (B i ∪ U) hBU _
      (sdiff_subset.trans (sdiff_subset.trans (hW i))) hbig.le (not_lt.1 hge)
      (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (mem_sdiff.1 hx').1).2
        (union_subset_union_left (hBT i) hx))
    rw [mem_sdiff] at hy
    exact hy.2 (mem_nbIn.2 ⟨hy.1, x, hx, hxy⟩)
  have e1 := le_card_sdiff (nbIn G (B i ∪ U) (W i \ (T ∪ U))) (W i \ (T ∪ U))
  have e2 := le_card_sdiff (T ∪ U) (W i)
  have e0 := card_union_le T U
  have e6 := (hB i).2.1
  have e3 : d i * (B i ∪ U).card ≤ d i * (3 * m) := Nat.mul_le_mul_left _ (by omega)
  have e4 : (3 * d i + 2 * e + 6) * m = 3 * (d i * m) + 2 * (e * m) + 6 * m := by ring
  have e5 : d i * (3 * m) = 3 * (d i * m) := by ring
  have := hWc i
  omega
end LinksAPart

/-! ### Linking through a zone -/

section LinksBPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced graph on a set of vertices, as a graph on a subtype. -/
private abbrev lnk_ind (G : SimpleGraph V) (Ω : Finset V) : SimpleGraph {x // x ∈ Ω} :=
  G.comap Subtype.val

omit [Fintype V] [DecidableEq V] in
private lemma lnk_ind_joined {G : SimpleGraph V} {Ω : Finset V} {m : ℕ} (hJ : JoinedOn G Ω m) :
    Joined (lnk_ind G Ω) m := by
  intro X Y hX hY hXY
  have hsub : ∀ X : Finset {x // x ∈ Ω}, X.map (Function.Embedding.subtype _) ⊆ Ω := by
    intro X x hx
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ _ (hsub X) _ (hsub Y) (by rwa [card_map]) (by rwa [card_map])
    ((disjoint_map _).2 hXY)
  obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
  exact ⟨x', hx', y', hy', hxy⟩

omit [Fintype V] in
private lemma lnk_ind_nb [Finite V] (G : SimpleGraph V) (Ω : Finset V) (U X : Finset {x // x ∈ Ω}) :
    (nb (lnk_ind G Ω) U \ X).card = (nbIn G (U.map (Function.Embedding.subtype _))
      (Ω \ X.map (Function.Embedding.subtype _))).card := by
  have := Fintype.ofFinite V
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [mem_map, mem_sdiff, mem_nb, mem_nbIn, Function.Embedding.coe_subtype,
    SimpleGraph.comap_adj]
  constructor
  · rintro ⟨z, ⟨⟨x, hx, hxz⟩, hz⟩, rfl⟩
    refine ⟨⟨z.2, ?_⟩, x, ⟨x, hx, rfl⟩, hxz⟩
    rintro ⟨w, hw, hwz⟩
    exact hz (Subtype.ext hwz ▸ hw)
  · rintro ⟨⟨hy, hyX⟩, _, ⟨x, hx, rfl⟩, hxy⟩
    exact ⟨⟨y, hy⟩, ⟨⟨x, hx, hxy⟩, fun h => hyX ⟨_, h, rfl⟩⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma lnk_ind_route {G : SimpleGraph V} {Ω : Finset V} {u v : {x // x ∈ Ω}}
    {l : List {x // x ∈ Ω}} (h : Route (lnk_ind G Ω) u v l) :
    Route G u.1 v.1 (l.map Subtype.val) := by
  have h1 : (u.1 :: (l.map Subtype.val ++ [v.1])) = (u :: (l ++ [v])).map Subtype.val := by simp
  rw [Route, h1, List.isChain_map]
  exact h

omit [Fintype V] in
/-- Linking through a zone `A` between endpoints in `S`. The unused part of `A` still expands. -/
private theorem link_zone [Finite V] {G : SimpleGraph V} {A S : Finset V} {m d h N : ℕ}
    (hAS : Disjoint A S)
    (hJ : JoinedOn G (A ∪ S) m)
    (hE : ∀ U ⊆ A ∪ S, U.card ≤ 2 * m → d * U.card ≤ (nbIn G U A).card)
    (hd : 4 ≤ d) (hm : 0 < m) (hh : m ≤ d ^ h) (hh' : d ^ h ≤ d * m) (a b : Fin N → V)
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) (hab : Function.Injective (Sum.elim a b))
    (q : Fin N → ℕ) (hq : ∀ i, 2 * h ≤ q i) (hroom : ∑ i, q i + 24 * d * m ≤ A.card) :
    ∃ mid : Fin N → List V, RouteSys G a b mid ∧ (∀ i, (mid i).length = q i) ∧ cov mid ⊆ A ∧
      ∀ U ⊆ (A \ cov mid) ∪ (S \ (univ.image a ∪ univ.image b)), U.card ≤ 2 * m →
        d * U.card ≤ (nbIn G U (A \ cov mid)).card := by
  classical
  have := Fintype.ofFinite V
  set Ω := A ∪ S with hΩ
  let e : {x // x ∈ Ω} ↪ V := Function.Embedding.subtype _
  have hsub : ∀ X : Finset {x // x ∈ Ω}, X.map e ⊆ Ω := by
    intro X x hx
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  let S' : Finset {x // x ∈ Ω} := univ.filter fun x => x.1 ∈ S
  have hS'map : S'.map e = S := by
    ext x
    simp only [mem_map, S', mem_filter, mem_univ, true_and, e, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, mem_union_right _ hx⟩, hx, rfl⟩
  have hS'c : S'.card = S.card := by rw [← card_map e, hS'map]
  have hΩS : Ω \ S = A := by
    rw [hΩ, union_sdiff_right, sdiff_eq_self_of_disjoint hAS]
  have hE' : Ext (lnk_ind G Ω) m S' fun _ => d := by
    intro U hU
    rw [sum_const, smul_eq_mul, mul_comm, lnk_ind_nb]
    have := hE (U.map e) (hsub U) (by rwa [card_map])
    rw [card_map] at this
    rw [show S'.map (Function.Embedding.subtype _) = S from hS'map, hΩS]
    exact this
  let a' : Fin N → {x // x ∈ Ω} := fun i => ⟨a i, mem_union_right _ (ha i)⟩
  let b' : Fin N → {x // x ∈ Ω} := fun i => ⟨b i, mem_union_right _ (hb i)⟩
  have hab' : Function.Injective (Sum.elim a' b') := by
    refine Function.Injective.of_comp (f := Subtype.val) ?_
    convert hab using 1
    ext (i | i) <;> rfl
  obtain ⟨mid, h1, h2, h3, r', h4, h5, h6, h7⟩ := hE'.link_all (lnk_ind_joined hJ) hm
    (d := d) (D := d) (h := h) (fun _ => le_rfl) (by omega) hh hh' (fun _ _ => le_rfl) a' b'
    (fun i => mem_filter.2 ⟨mem_univ _, ha i⟩) (fun i => mem_filter.2 ⟨mem_univ _, hb i⟩) hab'
    (fun _ => le_rfl) (fun _ => le_rfl) q hq (by
      rw [hS'c, Fintype.card_coe, hΩ, card_union_of_disjoint hAS]
      have e1 : 12 * (d + d) * m = 24 * d * m := by ring
      omega)
  have hcov : cov (fun i => (mid i).map Subtype.val) = (cov mid).map e := by
    ext x
    simp only [lnk_mem_cov, mem_map, List.mem_map, e, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨y, ⟨i, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hy⟩, rfl⟩
      exact ⟨i, y, hy, rfl⟩
  have hcovA : (cov mid).map e ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    rcases mem_union.1 y.2 with h | h
    · exact h
    · exact absurd (mem_filter.2 ⟨mem_univ y, h⟩ : y ∈ S') (disjoint_left.1 h3 hy)
  refine ⟨fun i => (mid i).map Subtype.val, ⟨fun i => lnk_ind_route (h1.route i),
    fun i => (h1.nodup i).map Subtype.val_injective,
    fun i j hij => List.disjoint_map Subtype.val_injective (h1.disj i j hij)⟩,
    fun i => by rw [List.length_map, h2], hcov ▸ hcovA, ?_⟩
  rw [hcov]
  intro U hU hUm
  have hUΩ : U ⊆ Ω := hU.trans (union_subset_union sdiff_subset sdiff_subset)
  obtain ⟨U', hU'⟩ : ∃ U' : Finset {x // x ∈ Ω}, U'.map e = U := by
    refine ⟨univ.filter fun x => x.1 ∈ U, ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, e, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, hUΩ hx⟩, hx, rfl⟩
  have hU'c : U'.card = U.card := by rw [← hU', card_map]
  have h8 := h4 U' (by omega)
  rw [lnk_ind_nb, map_union, show S'.map (Function.Embedding.subtype _) = S from hS'map,
    ← sdiff_sdiff_left, hΩS] at h8
  rw [show U'.map (Function.Embedding.subtype _) = U from hU'] at h8
  refine le_trans (le_of_eq ?_) h8
  rw [← hU'c, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => (h7 x ?_ fun i => ?_).symm
  · intro hx'
    have hxU : x.1 ∈ U := hU' ▸ mem_map_of_mem e hx
    have hxc : x.1 ∈ (cov mid).map e := mem_map_of_mem e hx'
    rcases mem_union.1 (hU hxU) with h | h
    · exact (mem_sdiff.1 h).2 hxc
    · exact disjoint_left.1 hAS (hcovA hxc) (mem_sdiff.1 h).1
  · have hxU : x.1 ∈ U := hU' ▸ mem_map_of_mem e hx
    have hxn : x.1 ∉ univ.image a ∪ univ.image b := by
      rcases mem_union.1 (hU hxU) with h | h
      · intro h'
        have : x.1 ∈ S := by
          rcases mem_union.1 h' with h' | h'
          · obtain ⟨j, _, hj⟩ := mem_image.1 h'
            exact hj ▸ ha j
          · obtain ⟨j, _, hj⟩ := mem_image.1 h'
            exact hj ▸ hb j
        exact disjoint_left.1 hAS (mem_sdiff.1 h).1 this
      · exact (mem_sdiff.1 h).2
    rw [mem_union, not_or] at hxn
    exact ⟨fun h => hxn.1 (h ▸ mem_image_of_mem a (mem_univ i)),
      fun h => hxn.2 (h ▸ mem_image_of_mem b (mem_univ i))⟩

omit [Fintype V] in
/-- `link_zone` for any finite index type. -/
private lemma lnk_link_zone [Finite V] {G : SimpleGraph V} {A S : Finset V} {m d h : ℕ} {ι : Type*}
    [Fintype ι]
    (hAS : Disjoint A S) (hJ : JoinedOn G (A ∪ S) m)
    (hE : ∀ U ⊆ A ∪ S, U.card ≤ 2 * m → d * U.card ≤ (nbIn G U A).card)
    (hd : 4 ≤ d) (hm : 0 < m) (hh : m ≤ d ^ h) (hh' : d ^ h ≤ d * m) (a b : ι → V)
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) (hab : Function.Injective (Sum.elim a b))
    (q : ι → ℕ) (hq : ∀ i, 2 * h ≤ q i) (hroom : ∑ i, q i + 24 * d * m ≤ A.card) :
    ∃ mid : ι → List V, RouteSys G a b mid ∧ (∀ i, (mid i).length = q i) ∧ cov mid ⊆ A ∧
      ∀ U ⊆ (A \ cov mid) ∪ (S \ (univ.image a ∪ univ.image b)), U.card ≤ 2 * m →
        d * U.card ≤ (nbIn G U (A \ cov mid)).card := by
  classical
  have := Fintype.ofFinite V
  let e := Fintype.equivFin ι
  obtain ⟨mid, h1, h2, h3, h4⟩ := link_zone hAS hJ hE hd hm hh hh' (a ∘ e.symm) (b ∘ e.symm)
    (fun i => ha _) (fun i => hb _) (by
      have : Sum.elim (a ∘ e.symm) (b ∘ e.symm) =
          Sum.elim a b ∘ Sum.map e.symm e.symm := by
        ext (i | i) <;> rfl
      rw [this]
      exact hab.comp (Sum.map_injective.2 ⟨e.symm.injective, e.symm.injective⟩))
    (q ∘ e.symm) (fun i => hq _) (by
      rw [show ∑ i, (q ∘ e.symm) i = ∑ i, q i from e.symm.sum_comp q]
      exact hroom)
  have hcov : cov (mid ∘ e) = cov mid := by
    ext x
    rw [lnk_mem_cov, lnk_mem_cov]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  have himg : ∀ f : ι → V, univ.image (f ∘ e.symm) = univ.image f := by
    intro f
    ext x
    simp only [mem_image, mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩
  refine ⟨mid ∘ e, ⟨fun i => ?_, fun i => h1.nodup _, fun i j hij =>
    h1.disj _ _ fun h => hij (e.injective h)⟩, fun i => ?_, by rwa [hcov], ?_⟩
  · have := h1.route (e i)
    simpa using this
  · have := h2 (e i)
    simpa using this
  · rw [himg, himg] at h4
    rwa [hcov]

omit [Fintype V] [DecidableEq V] in
/-- Cutting a list into consecutive pieces of given lengths. -/
private lemma lnk_cut {N : ℕ} (s : Fin N → ℕ) (l : List V) (h : l.length = ∑ i, s i) :
    ∃ p : Fin N → List V, (∀ i, (p i).length = s i) ∧ (List.ofFn p).flatten = l := by
  induction N generalizing l with
  | zero =>
    refine ⟨fun _ => [], fun i => i.elim0, ?_⟩
    rw [Fin.sum_univ_zero, List.length_eq_zero_iff] at h
    simp [h]
  | succ N ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨p, h1, h2⟩ := ih (fun i => s i.succ) (l.drop (s 0)) (by
      rw [List.length_drop]
      omega)
    refine ⟨Fin.cons (l.take (s 0)) p, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, List.length_take]
        omega
      · rw [Fin.cons_succ]
        exact h1 j
    · simp [List.ofFn_succ, h2]

omit [Fintype V] [DecidableEq V] in
private lemma lnk_route_join {G : SimpleGraph V} {u v : V} {l₁ p l₂ : List V} (hp : p ≠ [])
    (h1 : Route G u (p.head hp) l₁) (h2 : p.IsChain G.Adj) (h3 : Route G (p.getLast hp) v l₂) :
    Route G u v (l₁ ++ p ++ l₂) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hp
  have e1 : u :: (l₁ ++ x :: t ++ l₂ ++ [v]) = (u :: l₁) ++ x :: (t ++ (l₂ ++ [v])) := by simp
  have e2 := congrArg (· ++ (l₂ ++ [v])) (List.dropLast_append_getLast (l := x :: t) hp)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
  rw [Route, e1, List.isChain_split, ← e2]
  exact ⟨h1, List.isChain_split.2 ⟨by rwa [List.dropLast_append_getLast hp], h3⟩⟩
end LinksBPart

/-! ### Passing from one zone to the next -/

section LinksCPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma lnk_card_cov {G : SimpleGraph V} {ι : Type*} [Fintype ι] {u v : ι → V}
    {mid : ι → List V}
    (h : RouteSys G u v mid) : (cov mid).card = ∑ i, (mid i).length := by
  classical
  rw [cov, card_biUnion fun i _ j _ hij => disjoint_left.2 fun x hx hx' =>
    h.disj i j hij (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')]
  exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (h.nodup i)

omit [Fintype V] [DecidableEq V] in
private lemma lnk_head_ne_last {l : List V} (hn : l.Nodup) (h2 : 2 ≤ l.length) (h : l ≠ []) :
    l.head h ≠ l.getLast h := by
  rw [List.head_eq_getElem, List.getLast_eq_getElem]
  intro h'
  have := (hn.getElem_inj_iff).1 h'
  omega

/-- Sizes of `N` nearly equal pieces. -/
private lemma lnk_sum_sizes {N : ℕ} (hN : 0 < N) (z : ℕ) :
    ∑ i : Fin N, (z / N + if i.1 < z % N then 1 else 0) = z := by
  have h1 : ∑ i : Fin N, (if i.1 < z % N then 1 else 0) = z % N := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < z % N then 1 else 0) N, sum_boole]
    have : (range N).filter (fun i => i < z % N) = range (z % N) := by
      ext i
      have := Nat.mod_lt z hN
      simp only [mem_filter, mem_range]
      omega
    rw [this]
    simp
  rw [sum_add_distrib, h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.div_add_mod z N

omit [Fintype V] in
/-- One level: a path spanning `z'` vertices of the zone `A'` is cut into `N` pieces, which are
linked to the new tasks `u' i, v' i` through the zone `A`, leaving `z` vertices of `A`. -/
private theorem Comp.step [Finite V] {G G₀ Gh : SimpleGraph V} {ι : Type} [Fintype ι]
    {A S Res A' : Finset V}
    {m d h zmin z z' N : ℕ} {u v : ι → V} {κ : ι → ℕ} {Ψ Φ : Finset V → Prop}
    (hC : Comp G A Res z u v κ Ψ Φ) (hL : LevelOK G₀ Gh A S m d h zmin) (hG₀ : G₀ ≤ G)
    (u' v' : Fin N → V) (κ' : Fin N → ℕ) (hN : 0 < N) (hNz : 2 * N ≤ z')
    (hu' : ∀ i, u' i ∈ S \ A') (hv' : ∀ i, v' i ∈ S \ A')
    (huv : Function.Injective (Sum.elim u' v'))
    (hA' : A' ⊆ S) (hRes : Disjoint Res (A ∪ A'))
    (hΨ : ∀ Z ⊆ A, Z.card = z → HamOn Gh Z →
      (∀ U ⊆ Z ∪ (S \ (A' ∪ univ.image u' ∪ univ.image v')), U.card ≤ 2 * m →
        d * U.card ≤ (nbIn G₀ U Z).card) → Ψ Z)
    (hsum : ∑ i, κ' i + z = z' + A.card) (hκ : ∀ i, z' / N + 4 * h + 4 ≤ κ' i)
    (hz : zmin ≤ z) (hz' : 24 * d * m ≤ z) :
    Comp G A' (Res ∪ A) z' (Sum.elim u u') (Sum.elim v v') (Sum.elim κ κ') (HamOn G) Φ := by
  classical
  have := Fintype.ofFinite V
  intro Z' hZ' hZ'c hHam
  obtain ⟨l, hl1, hl2, hl3⟩ := hHam
  have hlc : l.length = z' := by rw [← hZ'c, ← hl2, List.toFinset_card_of_nodup hl1]
  -- cut the path
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℕ, s = fun i => z' / N + if i.1 < z' % N then 1 else 0 :=
    ⟨_, rfl⟩
  have hssum : ∑ i, s i = z' := by rw [hs]; exact lnk_sum_sizes hN z'
  have hs1 : ∀ i, s i ≤ z' / N + 1 := fun i => by
    rw [hs]
    simp only
    split_ifs <;> omega
  have hs2 : ∀ i, 2 ≤ s i := fun i => by
    have : 2 ≤ z' / N := (Nat.le_div_iff_mul_le hN).2 hNz
    rw [hs]
    simp only
    omega
  obtain ⟨p, hp1, hp2⟩ := lnk_cut s l (hlc.trans hssum.symm)
  have hpne : ∀ i, p i ≠ [] := fun i h0 => by
    have h1 := hp1 i
    have h2 := hs2 i
    rw [h0, List.length_nil] at h1
    omega
  have hpn := hl1
  rw [← hp2, List.nodup_flatten, List.pairwise_ofFn] at hpn
  have hpnd : ∀ i, (p i).Nodup := fun i => hpn.1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  have hpdis : ∀ i j, i ≠ j → (p i).Disjoint (p j) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hpn.2 h1
    · exact (hpn.2 h1).symm
  have hpch : ∀ i, (p i).IsChain G.Adj := fun i => by
    refine hl3.infix ?_
    rw [← hp2]
    exact List.infix_of_mem_flatten (List.mem_ofFn.2 ⟨i, rfl⟩)
  have hpZ : ∀ x, x ∈ Z' ↔ ∃ i, x ∈ p i := fun x => by
    rw [← hl2, List.mem_toFinset, ← hp2, List.mem_flatten]
    constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h1
      exact ⟨i, h2⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
  have hpeq : ∀ i j x, x ∈ p i → x ∈ p j → i = j := fun i j x hi hj => by
    by_contra hij
    exact hpdis i j hij hi hj
  -- the links
  obtain ⟨hd, hhd⟩ : ∃ hd : Fin N → V, ∀ i, hd i = (p i).head (hpne i) := ⟨_, fun _ => rfl⟩
  obtain ⟨la, hla⟩ : ∃ la : Fin N → V, ∀ i, la i = (p i).getLast (hpne i) := ⟨_, fun _ => rfl⟩
  have hdp : ∀ i, hd i ∈ p i := fun i => hhd i ▸ List.head_mem _
  have hlp : ∀ i, la i ∈ p i := fun i => hla i ▸ List.getLast_mem _
  have hdZ : ∀ i, hd i ∈ Z' := fun i => (hpZ _).2 ⟨i, hdp i⟩
  have hlZ : ∀ i, la i ∈ Z' := fun i => (hpZ _).2 ⟨i, hlp i⟩
  have huZ : ∀ i, ∀ x ∈ Z', u' i ≠ x := fun i x hx h' =>
    (mem_sdiff.1 (hu' i)).2 (h' ▸ hZ' hx)
  have hvZ : ∀ i, ∀ x ∈ Z', v' i ≠ x := fun i x hx h' =>
    (mem_sdiff.1 (hv' i)).2 (h' ▸ hZ' hx)
  have huu : ∀ i j, u' i = u' j → i = j := fun i j hij => by
    simpa using @huv (Sum.inl i) (Sum.inl j) hij
  have hvv : ∀ i j, v' i = v' j → i = j := fun i j hij => by
    simpa using @huv (Sum.inr i) (Sum.inr j) hij
  have huv' : ∀ i j, u' i ≠ v' j := fun i j hij => by
    have := @huv (Sum.inl i) (Sum.inr j) hij
    simp at this
  have hlh : ∀ i j, la i ≠ hd j := fun i j hij => by
    obtain rfl := hpeq i j _ (hlp i) (hij ▸ hdp j)
    rw [hhd, hla] at hij
    exact lnk_head_ne_last (hpnd i) (by rw [hp1]; exact hs2 i) (hpne i) hij.symm
  have hinj : Function.Injective (Sum.elim (Sum.elim u' la) (Sum.elim hd v')) := by
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;> simp only [Sum.elim_inl, Sum.elim_inr]
      at hij
    · rw [huu i j hij]
    · exact absurd hij (huZ _ _ (hlZ _))
    · exact absurd hij (huZ _ _ (hdZ _))
    · exact absurd hij (huv' _ _)
    · exact absurd hij.symm (huZ _ _ (hlZ _))
    · rw [hpeq i j _ (hlp i) (hij ▸ hlp j)]
    · exact absurd hij (hlh _ _)
    · exact absurd hij.symm (hvZ _ _ (hlZ _))
    · exact absurd hij.symm (huZ _ _ (hdZ _))
    · exact absurd hij.symm (hlh _ _)
    · rw [hpeq i j _ (hdp i) (hij ▸ hdp j)]
    · exact absurd hij.symm (hvZ _ _ (hdZ _))
    · exact absurd hij.symm (huv' _ _)
    · exact absurd hij (hvZ _ _ (hlZ _))
    · exact absurd hij (hvZ _ _ (hdZ _))
    · rw [hvv i j hij]
  obtain ⟨q', hq1, hq2⟩ : ∃ q' : Fin N ⊕ Fin N → ℕ, (∀ i, q' (Sum.inl i) = 2 * h) ∧
      ∀ i, q' (Sum.inr i) = κ' i - s i - 2 * h :=
    ⟨Sum.elim (fun _ => 2 * h) fun i => κ' i - s i - 2 * h, fun _ => rfl, fun _ => rfl⟩
  have hqs : ∑ i, q' i + z' = ∑ i, κ' i := by
    rw [Fintype.sum_sum_type, ← hssum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hq1, hq2]
    have := hκ i
    have := hs1 i
    omega
  obtain ⟨lk, k1, k2, k3, k4⟩ := lnk_link_zone hL.disj hL.joined hL.expand hL.hd hL.hm hL.hh hL.hh'
    (Sum.elim u' la) (Sum.elim hd v')
    (by
      rintro (i | i)
      · exact (mem_sdiff.1 (hu' i)).1
      · exact hA' (hZ' (hlZ i)))
    (by
      rintro (i | i)
      · exact hA' (hZ' (hdZ i))
      · exact (mem_sdiff.1 (hv' i)).1) hinj
    q'
    (by
      rintro (i | i)
      · exact (hq1 i).ge
      · rw [hq2]
        have := hκ i
        have := hs1 i
        omega)
    (by omega)
  have hcard : (A \ cov lk).card = z := by
    have hc : (cov lk).card = ∑ i, q' i := (lnk_card_cov k1).trans (sum_congr rfl fun i _ => k2 i)
    rw [card_sdiff_of_subset k3, hc]
    omega
  -- the unused part of the zone
  have hexp : ∀ U ⊆ A \ cov lk, U.card ≤ 2 * m → d * U.card ≤ (nbIn G₀ U (A \ cov lk)).card :=
    fun U hU => k4 U (hU.trans subset_union_left)
  have hdm : 4 * m ≤ d * m := Nat.mul_le_mul_right m hL.hd
  have hHam' : HamOn Gh (A \ cov lk) := by
    refine hL.ham _ sdiff_subset (hz.trans hcard.ge) (expander_of (m := m)
      (hL.joined.mono le_rfl (sdiff_subset.trans subset_union_left) le_rfl) (fun U hU hUm =>
        (Nat.mul_le_mul_right _ hL.hd).trans (hexp U hU hUm)) ?_)
    rw [hcard]
    have : 24 * d * m = 24 * (d * m) := by ring
    omega
  have himg1 : univ.image (Sum.elim u' la) ⊆ A' ∪ univ.image u' ∪ univ.image v' := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    rcases i with i | i
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem u' (mem_univ i)))
    · exact mem_union_left _ (mem_union_left _ (hZ' (hlZ i)))
  have himg2 : univ.image (Sum.elim hd v') ⊆ A' ∪ univ.image u' ∪ univ.image v' := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    rcases i with i | i
    · exact mem_union_left _ (mem_union_left _ (hZ' (hdZ i)))
    · exact mem_union_right _ (mem_image_of_mem v' (mem_univ i))
  obtain ⟨mid, h1, h2, h3, h4⟩ := hC _ sdiff_subset hcard (hΨ _ sdiff_subset hcard hHam'
    fun U hU hUm => k4 U (hU.trans (union_subset_union le_rfl
      (sdiff_subset_sdiff le_rfl (union_subset himg1 himg2)))) hUm)
  -- the new routes
  obtain ⟨nw, hnw⟩ : ∃ nw : Fin N → List V,
      ∀ i, nw i = lk (Sum.inl i) ++ p i ++ lk (Sum.inr i) := ⟨_, fun _ => rfl⟩
  have hnwmem : ∀ i x, x ∈ nw i ↔ (x ∈ lk (Sum.inl i) ∨ x ∈ p i) ∨ x ∈ lk (Sum.inr i) := by
    intro i x
    rw [hnw, List.mem_append, List.mem_append]
  have hlkA : ∀ i, ∀ x ∈ lk i, x ∈ A := fun i x hx => k3 (lnk_mem_cov.2 ⟨i, hx⟩)
  have hpA : ∀ i, ∀ x ∈ p i, x ∉ A := fun i x hx hxA =>
    disjoint_left.1 hL.disj hxA (hA' (hZ' ((hpZ x).2 ⟨i, hx⟩)))
  have hcovnw : ∀ x, x ∈ cov nw ↔ x ∈ cov lk ∨ x ∈ Z' := by
    intro x
    rw [lnk_mem_cov, lnk_mem_cov, hpZ]
    constructor
    · rintro ⟨i, hi⟩
      rcases (hnwmem i x).1 hi with (hi | hi) | hi
      · exact Or.inl ⟨_, hi⟩
      · exact Or.inr ⟨_, hi⟩
      · exact Or.inl ⟨_, hi⟩
    · rintro (⟨i | i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, (hnwmem i x).2 (Or.inl (Or.inl hi))⟩
      · exact ⟨i, (hnwmem i x).2 (Or.inr hi)⟩
      · exact ⟨i, (hnwmem i x).2 (Or.inl (Or.inr hi))⟩
  have hlkeq : ∀ i j x, x ∈ lk i → x ∈ lk j → i = j := fun i j x hi hj => by
    by_contra hij
    exact k1.disj i j hij hi hj
  have hnwsys : RouteSys G u' v' nw := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij x hx hx' => ?_⟩
    · rw [hnw]
      have r1 := lnk_route_mono (k1.route (Sum.inl i)) hG₀
      have r2 := lnk_route_mono (k1.route (Sum.inr i)) hG₀
      simp only [Sum.elim_inl, Sum.elim_inr, hhd, hla] at r1 r2
      exact lnk_route_join (hpne i) r1 (hpch i) r2
    · rw [hnw, List.nodup_append', List.nodup_append']
      refine ⟨⟨k1.nodup _, hpnd i, fun x hx hx' => hpA i x hx' (hlkA _ x hx)⟩, k1.nodup _,
        fun x hx hx' => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · have := hlkeq _ _ x hx hx'
        simp at this
      · exact hpA i x hx (hlkA _ x hx')
    · apply hij
      rcases (hnwmem i x).1 hx with (hx | hx) | hx <;>
        rcases (hnwmem j x).1 hx' with (hx' | hx') | hx'
      · simpa using hlkeq _ _ x hx hx'
      · exact absurd (hlkA _ x hx) (hpA j x hx')
      · simpa using hlkeq _ _ x hx hx'
      · exact absurd (hlkA _ x hx') (hpA i x hx)
      · exact hpeq i j x hx hx'
      · exact absurd (hlkA _ x hx') (hpA i x hx)
      · simpa using hlkeq _ _ x hx hx'
      · exact absurd (hlkA _ x hx) (hpA j x hx')
      · simpa using hlkeq _ _ x hx hx'
  have hZ'A : ∀ x ∈ Z', x ∉ A := fun x hx hxA => disjoint_left.1 hL.disj hxA (hA' (hZ' hx))
  have hResA : ∀ x ∈ Res, x ∉ A := fun x hx hxA =>
    disjoint_left.1 hRes hx (mem_union_left _ hxA)
  have hResZ : ∀ x ∈ Res, x ∉ Z' := fun x hx hxA =>
    disjoint_left.1 hRes hx (mem_union_right _ (hZ' hxA))
  have hmidnw : ∀ x, x ∈ cov mid → x ∉ cov nw := by
    intro x hx hx'
    rcases mem_union.1 (h3 hx) with hx | hx
    · rw [mem_sdiff] at hx
      rcases (hcovnw x).1 hx' with hx' | hx'
      · exact hx.2 hx'
      · exact hZ'A x hx' hx.1
    · rcases (hcovnw x).1 hx' with hx' | hx'
      · exact hResA x hx (k3 hx')
      · exact hResZ x hx hx'
  have hcovall : cov (Sum.elim mid nw) = cov mid ∪ cov nw := by
    ext x
    simp only [mem_union, lnk_mem_cov, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  refine ⟨Sum.elim mid nw, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact h1.route i
    · exact hnwsys.route i
  · rintro (i | i)
    · exact h1.nodup i
    · exact hnwsys.nodup i
  · rintro (i | i) (j | j) hij
    · exact h1.disj i j fun h' => hij (h' ▸ rfl)
    · exact fun x hx hx' => hmidnw x (lnk_mem_cov.2 ⟨i, hx⟩) (lnk_mem_cov.2 ⟨j, hx'⟩)
    · exact fun x hx hx' => hmidnw x (lnk_mem_cov.2 ⟨j, hx'⟩) (lnk_mem_cov.2 ⟨i, hx⟩)
    · exact hnwsys.disj i j fun h' => hij (h' ▸ rfl)
  · rintro (i | i)
    · exact h2 i
    · simp only [Sum.elim_inr]
      rw [hnw, List.length_append, List.length_append, k2, k2, hp1, hq1, hq2]
      have := hκ i
      have := hs1 i
      omega
  · rw [hcovall]
    refine union_subset (h3.trans fun x hx => ?_) fun x hx => ?_
    · rcases mem_union.1 hx with hx | hx
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.1 hx).1)
      · exact mem_union_right _ (mem_union_left _ hx)
    · rcases (hcovnw x).1 hx with hx | hx
      · exact mem_union_right _ (mem_union_right _ (k3 hx))
      · exact mem_union_left _ hx
  · have heq : (Z' ∪ (Res ∪ A)) \ cov (Sum.elim mid nw) = (A \ cov lk ∪ Res) \ cov mid := by
      ext x
      rw [hcovall]
      simp only [mem_sdiff, mem_union, hcovnw, not_or]
      constructor
      · rintro ⟨hx | hx | hx, hx1, hx2, hx3⟩
        · exact absurd hx hx3
        · exact ⟨Or.inr hx, hx1⟩
        · exact ⟨Or.inl ⟨hx, hx2⟩, hx1⟩
      · rintro ⟨⟨hx, hx2⟩ | hx, hx1⟩
        · exact ⟨Or.inr (Or.inr hx), hx1, hx2, fun h' => hZ'A x h' hx⟩
        · exact ⟨Or.inr (Or.inl hx), hx1, fun h' => hResA x hx (k3 h'), hResZ x hx⟩
    rw [heq]
    exact h4
end LinksCPart

/-! ### Growing branches and matching the remaining vertices -/

section LinksDPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Ext.grow'` for branches at the root of a rooted tree. -/
private lemma lnk_grow_branches {G : SimpleGraph V} {m d Δ : ℕ} {A : Finset V} {r : V → ℕ}
    (h : Ext G m A r) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hr : ∀ x, Δ ≤ r x)
    {s : V} (hs : s ∈ A) {W : Type*} [Fintype W] [DecidableEq W] {t : W} {par : W → W}
    {dep : W → ℕ} {D3 : Finset W} (hT : Branches Δ t par dep D3)
    (hroom : A.card + D3.card + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ ψ : W → V, Set.InjOn ψ D3 ∧ (∀ x ∈ D3, ψ x ∉ A) ∧
      ∀ x ∈ D3, G.Adj (if par x = t then s else ψ (par x)) (ψ x) := by
  classical
  -- order `D3` by depth
  obtain ⟨n, hn⟩ : ∃ n, n = D3.card := ⟨_, rfl⟩
  let e₀ : Fin n ≃ D3 := (finCongr hn).trans D3.equivFin.symm
  let e : Fin n ≃ D3 := (Tuple.sort fun i => dep (e₀ i)).trans e₀
  have hmono : ∀ i j : Fin n, dep (e i) < dep (e j) → i < j := by
    intro i j hij
    by_contra hc
    exact absurd (Tuple.monotone_sort (fun i => dep (e₀ i)) (not_lt.1 hc)) (not_le.2 hij)
  -- `idx x` is the position of `x`, starting with `1`
  let idx : W → ℕ := fun x => if hx : x ∈ D3 then (e.symm ⟨x, hx⟩).1 + 1 else 0
  let vtx : ℕ → W := fun i => if hi : i - 1 < n then (e ⟨i - 1, hi⟩).1 else t
  have hidx : ∀ x ∈ D3, idx x ∈ Icc 1 n := fun x hx => by
    simp only [idx, hx, dite_true, mem_Icc]
    have := (e.symm ⟨x, hx⟩).2
    omega
  have hidx0 : ∀ x, x ∉ D3 → idx x = 0 := fun x hx => by simp only [idx, hx, dite_false]
  have hvi : ∀ x ∈ D3, vtx (idx x) = x := fun x hx => by
    have h1 := (e.symm ⟨x, hx⟩).2
    simp only [idx, hx, dite_true, vtx, Nat.add_sub_cancel, h1, Fin.eta,
      Equiv.apply_symm_apply]
  have hvm : ∀ i ∈ Icc 1 n, vtx i ∈ D3 := fun i hi => by
    rw [mem_Icc] at hi
    have h1 : i - 1 < n := by omega
    simp only [vtx, h1, dite_true]
    exact (e ⟨i - 1, h1⟩).2
  have hiv : ∀ i ∈ Icc 1 n, idx (vtx i) = i := fun i hi => by
    have h2 := hvm i hi
    rw [mem_Icc] at hi
    have h1 : i - 1 < n := by omega
    have h3 : (⟨vtx i, h2⟩ : D3) = e ⟨i - 1, h1⟩ := Subtype.ext (by simp only [vtx, h1, dite_true])
    simp only [idx, h2, dite_true, h3, Equiv.symm_apply_apply]
    omega
  have hlt : ∀ x ∈ D3, idx (par x) < idx x := fun x hx => by
    by_cases hp : par x ∈ D3
    · have h1 : dep x = dep (par x) + 1 := hT.dep_par x fun h' => hT.t_notMem (h' ▸ hx)
      simp only [idx, hx, hp, dite_true, Nat.add_lt_add_iff_right, Fin.val_fin_lt]
      refine hmono _ _ ?_
      simp only [Equiv.apply_symm_apply]
      omega
    · rw [hidx0 _ hp]
      exact (mem_Icc.1 (hidx x hx)).1
  let par' : ℕ → ℕ := fun i => if i ∈ Icc 1 n then idx (par (vtx i)) else 0
  have hpar' : ∀ i, 1 ≤ i → par' i < i := fun i hi => by
    simp only [par']
    split_ifs with h1
    · have := hlt _ (hvm i h1)
      rwa [hiv i h1] at this
    · exact hi
  have hcount : ∀ j, ((Icc 1 n).filter fun i => par' i = j).card ≤ Δ := by
    intro j
    by_cases hj : j ∈ insert 0 (Icc 1 n)
    · refine le_trans ?_ (hT.deg (if j = 0 then t else vtx j))
      refine card_le_card_of_injOn vtx (fun i hi => ?_) fun i hi i' hi' hii => ?_
      · rw [mem_coe, mem_filter] at hi
        have h1 := hvm i hi.1
        have h2 : vtx i ≠ t := fun h' => hT.t_notMem (h' ▸ h1)
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, h2, ?_⟩
        have h3 := hi.2
        simp only [par', hi.1, ite_true] at h3
        rcases hT.down _ h1 with h4 | h4
        · rw [h4, hidx0 _ hT.t_notMem] at h3
          rw [h4]
          simp [← h3]
        · have h5 := (mem_Icc.1 (hidx _ h4)).1
          have h6 : j ≠ 0 := by omega
          simp only [h6, ite_false]
          rw [← h3, hvi _ h4]
      · rw [mem_coe, mem_filter] at hi hi'
        rw [← hiv i hi.1, ← hiv i' hi'.1, hii]
    · rw [mem_insert, not_or] at hj
      rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]
        intro i hi h'
        simp only [par', hi, ite_true] at h'
        rcases hT.down _ (hvm i hi) with h4 | h4
        · rw [h4, hidx0 _ hT.t_notMem] at h'
          exact hj.1 h'.symm
        · exact hj.2 (h' ▸ hidx _ h4)
  obtain ⟨φ, h0, h1, h2, h3, _⟩ := h.grow hG hm hd hs par' hpar' n ((hcount 0).trans (hr s))
    (fun x _ j _ => (hcount j).trans (hr x)) (by omega)
  refine ⟨fun x => φ (idx x), fun x hx y hy hxy => ?_, fun x hx => h1 _ (hidx x hx),
    fun x hx => ?_⟩
  · have hmem : ∀ x ∈ D3, idx x ∈ ((Icc 0 n : Finset ℕ) : Set ℕ) := fun x hx => by
      have := mem_Icc.1 (hidx x hx)
      simp only [coe_Icc, Set.mem_Icc]
      omega
    have := h2 (hmem x hx) (hmem y hy) hxy
    rw [← hvi x hx, ← hvi y hy, this]
  · have h4 := h3 _ (hidx x hx)
    simp only [par', hidx x hx, ite_true, hvi x hx] at h4
    split_ifs with hp
    · rwa [hp, hidx0 _ hT.t_notMem, h0] at h4
    · exact h4

omit [Fintype V] in
/-- The last step in Cases A and B: grow the branches `D3` in `Z`, then match the rest. -/
private theorem finish3 [Finite V] {G : SimpleGraph V} {m Δ : ℕ} {Z L M : Finset V} {s : V}
    (hJ : JoinedOn G (insert s (Z ∪ L ∪ M)) m) (hm : 0 < m) (hZL : Disjoint Z L)
    (hZM : Disjoint Z M) (hLM : Disjoint L M) (hsZ : s ∉ Z) (hsL : s ∉ L) (hsM : s ∉ M)
    (hZ : ∀ U ⊆ insert s Z, U.card ≤ 2 * m → (Δ + 4) * U.card ≤ (nbIn G U Z).card)
    (hM : ∀ U ⊆ Z ∪ L, U.card ≤ m → U.card ≤ (nbIn G U M).card)
    (hL : ∀ U ⊆ M, U.card ≤ m → U.card ≤ (nbIn G U L).card)
    {W : Type} [Fintype W] [DecidableEq W] {t : W} {par : W → W} {dep : W → ℕ} {D3 : Finset W}
    (hT : Branches Δ t par dep D3) (hc : Z.card + L.card = D3.card + M.card)
    (hr : L.card + (2 * (Δ + 4) + 4) * m ≤ M.card) : Fill G t par D3 s M (Z ∪ L) := by
  classical
  have := Fintype.ofFinite V
  have _ := hsL
  have _ := hsM
  set Ω := insert s Z with hΩ
  let e : {x // x ∈ Ω} ↪ V := Function.Embedding.subtype _
  let s' : {x // x ∈ Ω} := ⟨s, mem_insert_self _ _⟩
  have hsub : ∀ X : Finset {x // x ∈ Ω}, X.map e ⊆ Ω := by
    intro X x hx
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  have hΩs : Ω \ {s} = Z := by
    rw [hΩ, sdiff_singleton_eq_erase, erase_insert hsZ]
  have hE : Ext (lnk_ind G Ω) m {s'} fun _ => Δ + 4 := by
    intro U hU
    rw [sum_const, smul_eq_mul, mul_comm, lnk_ind_nb]
    have := hZ (U.map e) (hsub U) (by rwa [card_map])
    rw [card_map] at this
    rw [map_singleton, show (Function.Embedding.subtype _) s' = s from rfl, hΩs]
    exact this
  have hJΩ : JoinedOn G Ω m := hJ.mono le_rfl
    (insert_subset_insert _ (subset_union_left.trans subset_union_left)) le_rfl
  have hroom : ({s'} : Finset {x // x ∈ Ω}).card + D3.card + 2 * (Δ + 4) * m + 3 * m ≤
      Fintype.card {x // x ∈ Ω} := by
    have e0 : Ω.card = Z.card + 1 := card_insert_of_notMem hsZ
    rw [Fintype.card_coe, card_singleton, e0]
    have e1 : (2 * (Δ + 4) + 4) * m = 2 * (Δ + 4) * m + 4 * m := by ring
    omega
  obtain ⟨ψ, h1, h2, h3⟩ := lnk_grow_branches hE (lnk_ind_joined hJΩ) hm (fun _ => le_rfl)
    (fun _ => Nat.le_add_right Δ 4) (mem_singleton_self s') hT hroom
  have hψZ : ∀ x ∈ D3, (ψ x).1 ∈ Z := fun x hx => by
    rcases mem_insert.1 (ψ x).2 with h | h
    · exact absurd (mem_singleton.2 (Subtype.ext h)) (h2 x hx)
    · exact h
  -- match `M` into the rest
  set I : Finset V := D3.image fun x => (ψ x).1 with hI
  have hIZ : I ⊆ Z := image_subset_iff.2 hψZ
  have hIc : I.card = D3.card := card_image_of_injOn fun x hx y hy hxy =>
    h1 hx hy (Subtype.ext hxy)
  have hZIL : Disjoint (Z \ I) L := hZL.mono_left sdiff_subset
  have hsubL : (Z \ I) ∪ L ⊆ Z ∪ L := union_subset_union sdiff_subset le_rfl
  have hML : Disjoint M ((Z \ I) ∪ L) :=
    disjoint_union_right.2 ⟨(hZM.mono_left sdiff_subset).symm, hLM.symm⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := matching_of_expansion (G := G) (m := m) (M := M)
    (L := (Z \ I) ∪ L) (by
      rw [card_union_of_disjoint hZIL, card_sdiff_of_subset hIZ, hIc]
      have := card_le_card hIZ
      omega)
    (fun U hU hUm => (hL U hU hUm).trans (card_le_card (nbIn_mono le_rfl le_rfl
      subset_union_right)))
    (fun U hU hUm => hM U (hU.trans hsubL) hUm)
    (fun U hU Y hY hUm hYm => hJ U (hU.trans (subset_union_right.trans (subset_insert _ _))) Y
      (hY.trans (hsubL.trans (subset_union_left.trans (subset_insert _ _)))) hUm hYm
      (hML.mono hU hY))
  refine ⟨fun x => if hx : x ∈ M then f ⟨x, hx⟩ else x, fun x => (ψ x).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [mem_coe] at hx hy
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hf1 hxy)
  · intro x hx
    simp only [hx, dite_true]
    exact ⟨hsubL (hf2 _), hf3 ⟨x, hx⟩⟩
  · exact fun x hx y hy hxy => h1 hx hy (Subtype.ext hxy)
  · intro x hx
    refine ⟨mem_union_left _ (hψZ x hx), fun y hy => ?_⟩
    simp only [hy, dite_true]
    intro h'
    rcases mem_union.1 (h' ▸ hf2 ⟨y, hy⟩ : (ψ x).1 ∈ (Z \ I) ∪ L) with h4 | h4
    · exact (mem_sdiff.1 h4).2 (mem_image_of_mem _ hx)
    · exact disjoint_left.1 hZL (hψZ x hx) h4
  · intro x hx
    have h4 := h3 x hx
    rw [SimpleGraph.comap_adj] at h4
    split_ifs at h4 ⊢ with hp
    · exact h4
    · exact h4
end LinksDPart

/-! ### The binomial random graph: two rounds of exposure -/

section ProbAPart
open Finset Filter unitInterval

section prbgen
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The weight of a subset of `E` in which each point is present with probability `p`. -/
private noncomputable def prb_w (p : ℝ) (x : E → Bool) : ℝ := ∏ e, if x e = true then p else 1 - p

omit [DecidableEq E] in
private lemma prb_w_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : E → Bool) : 0 ≤ prb_w p x :=
  prod_nonneg fun e _ => by split_ifs <;> linarith

private lemma prb_sum_prod (f : E → Bool → ℝ) :
    ∑ x : E → Bool, ∏ e, f e (x e) = ∏ e, (f e true + f e false) := by
  have h := Finset.prod_univ_sum (fun _ : E => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact prod_congr rfl fun e _ => by simp

private lemma prb_w_sum (p : ℝ) : ∑ x : E → Bool, prb_w p x = 1 := by
  unfold prb_w
  rw [prb_sum_prod fun _ b => if b = true then p else 1 - p]
  exact prod_eq_one fun e _ => by simp

private lemma prb_conv (p q : ℝ) (F : (E → Bool) → ℝ) :
    ∑ x : E → Bool, prb_w p x * ∑ y : E → Bool, prb_w q y * F (fun e => x e || y e) =
      ∑ z : E → Bool, prb_w (1 - (1 - p) * (1 - q)) z * F z := by
  have key (z : E → Bool) : ∑ x : E → Bool, ∑ y : E → Bool,
      (if (fun e => x e || y e) = z then prb_w p x * prb_w q y else 0) =
        prb_w (1 - (1 - p) * (1 - q)) z := by
    let g (e : E) (a b : Bool) : ℝ := if (a || b) = z e then
      (if a = true then p else 1 - p) * (if b = true then q else 1 - q) else 0
    have h1 (x y : E → Bool) : (if (fun e => x e || y e) = z then prb_w p x * prb_w q y else 0) =
        ∏ e, g e (x e) (y e) := by
      by_cases h : (fun e => x e || y e) = z
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), prb_w, prb_w, ← prod_mul_distrib]
        refine prod_congr rfl fun e _ => ?_
        have := congrFun h e
        simp only [g, this, ↓reduceIte]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
        obtain ⟨e, he⟩ := Function.ne_iff.1 h
        refine (prod_eq_zero (mem_univ e) ?_).symm
        simp only [g]
        exact ite_eq_right_iff.2 fun h' => absurd h' he
    simp_rw [h1]
    have h2 (x : E → Bool) : ∑ y : E → Bool, ∏ e, g e (x e) (y e) =
        ∏ e, (g e (x e) true + g e (x e) false) := prb_sum_prod fun e b => g e (x e) b
    simp_rw [h2]
    rw [prb_sum_prod fun e a => g e a true + g e a false, prb_w]
    refine prod_congr rfl fun e _ => ?_
    simp only [g]
    cases z e
    · simp
    · simp
      ring
  calc _ = ∑ x : E → Bool, ∑ y : E → Bool, ∑ z : E → Bool,
        (if (fun e => x e || y e) = z then prb_w p x * prb_w q y else 0) * F z := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        ring
    _ = ∑ z : E → Bool, (∑ x : E → Bool, ∑ y : E → Bool,
        (if (fun e => x e || y e) = z then prb_w p x * prb_w q y else 0)) * F z := by
        simp_rw [sum_mul]
        rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
        rw [sum_congr rfl fun y _ => sum_comm]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_comm
    _ = _ := by simp_rw [key]

private lemma prb_w_present_absent (p : ℝ) (A B : Finset E) (h : Disjoint A B) :
    ∑ x : E → Bool, (if (∀ e ∈ A, x e = true) ∧ ∀ e ∈ B, x e = false then prb_w p x else 0) =
      p ^ A.card * (1 - p) ^ B.card := by
  let g (e : E) (b : Bool) : ℝ := if (e ∈ A → b = true) ∧ (e ∈ B → b = false) then
    (if b = true then p else 1 - p) else 0
  have h1 (x : E → Bool) : (if (∀ e ∈ A, x e = true) ∧ ∀ e ∈ B, x e = false then prb_w p x
      else 0) = ∏ e, g e (x e) := by
    by_cases h : (∀ e ∈ A, x e = true) ∧ ∀ e ∈ B, x e = false
    · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), prb_w]
      refine prod_congr rfl fun e _ => ?_
      exact (ite_eq_left_iff.2 fun h' => absurd ⟨h.1 e, h.2 e⟩ h').symm
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
      have : ∃ e, ¬ ((e ∈ A → x e = true) ∧ (e ∈ B → x e = false)) := by
        by_contra! h'
        exact h ⟨fun e => (h' e).1, fun e => (h' e).2⟩
      obtain ⟨e, he⟩ := this
      refine (prod_eq_zero (mem_univ e) ?_).symm
      exact ite_eq_right_iff.2 fun h' => absurd h' he
  simp_rw [h1]
  rw [prb_sum_prod]
  have h2 (e : E) : g e true + g e false =
      (if e ∈ A then p else 1) * (if e ∈ B then 1 - p else 1) := by
    by_cases hA : e ∈ A
    · have hB : e ∉ B := disjoint_left.1 h hA
      simp [g, hA, hB]
    · by_cases hB : e ∈ B <;> simp [g, hA, hB]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem]
  simp

end prbgen

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph with a prescribed set of edges. -/
private def prb_gr (x : {e : Sym2 V // ¬ e.IsDiag} → Bool) : SimpleGraph V where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, x ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, h'⟩ => by
    have : s(v, u) = s(u, v) := Sym2.eq_swap
    simp only [this]
    exact ⟨h, h'⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma prb_mem_gr (x : {e : Sym2 V // ¬ e.IsDiag} → Bool) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e.1 ∈ (prb_gr x).edgeSet ↔ x e = true := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

open scoped Classical in
/-- Graphs as sets of edges. -/
private noncomputable def prb_equiv : ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ SimpleGraph V where
  toFun := prb_gr
  invFun G e := decide (e.1 ∈ G.edgeSet)
  left_inv x := by
    funext e
    simp only [prb_mem_gr, Bool.decide_eq_true]
  right_inv G := by
    ext u v
    constructor
    · rintro ⟨_, h⟩
      exact of_decide_eq_true h
    · intro h
      exact ⟨fun h' => h.ne h', decide_eq_true h⟩

omit [Fintype V] [DecidableEq V] in
private lemma prb_sup (x y : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    prb_gr x ⊔ prb_gr y = prb_gr fun e => x e || y e := by
  ext u v
  simp only [SimpleGraph.sup_adj, prb_gr, Bool.or_eq_true]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨h, Or.inl h'⟩, ⟨h, Or.inr h'⟩]
  · rintro ⟨h, h' | h'⟩
    exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]

omit [Fintype V] [DecidableEq V] in
private lemma prb_meas [Finite V] (D : Set (SimpleGraph V)) : MeasurableSet D := by
  rw [← SimpleGraph.edgeSet_injective.preimage_image D]
  exact (Set.toFinite _).measurableSet.preimage SimpleGraph.measurable_edgeSet

private lemma prb_singleton (p : I) (x : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    (SimpleGraph.binomialRandom V p).real {prb_gr x} = prb_w (p : ℝ) x := by
  have hc : (prb_gr x).edgeSet.ncard = (univ.filter fun e => x e = true).card := by
    have : (prb_gr x).edgeSet =
        ((univ.filter fun e => x e = true).map (Function.Embedding.subtype _) :
          Finset (Sym2 V)) := by
      ext e
      simp only [coe_map, Function.Embedding.coe_subtype, coe_filter, mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · intro h
        have h' : ¬ e.IsDiag := (prb_gr x).not_isDiag_of_mem_edgeSet h
        exact ⟨h', (prb_mem_gr x ⟨e, h'⟩).1 h⟩
      · rintro ⟨h', h⟩
        exact (prb_mem_gr x ⟨e, h'⟩).2 h
    rw [this, Set.ncard_coe_finset, card_map]
  have hn : (Nat.card V).choose 2 - (prb_gr x).edgeSet.ncard =
      (univ.filter fun e => ¬ x e = true).card := by
    rw [hc, Nat.card_eq_fintype_card, ← Sym2.card_subtype_not_diag, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) fun e => x e = true]
    omega
  rw [MeasureTheory.measureReal_def, SimpleGraph.binomialRandom_singleton, hn, hc, prb_w,
    prod_ite, prod_const, prod_const]
  simp

open scoped Classical in
private lemma prb_real (p : I) (𝒜 : Set (SimpleGraph V)) :
    (SimpleGraph.binomialRandom V p).real 𝒜 =
      ∑ x : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        prb_w (p : ℝ) x * (if prb_gr x ∈ 𝒜 then 1 else 0) := by
  have : MeasurableSingletonClass (SimpleGraph V) := ⟨fun _ => prb_meas _⟩
  let : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (prb_equiv (V := V))
  have h : 𝒜 = ((univ.filter fun G => G ∈ 𝒜 : Finset (SimpleGraph V)) : Set _) := by simp
  conv_lhs => rw [h]
  rw [← MeasureTheory.sum_measureReal_singleton, sum_filter, ← Equiv.sum_comp prb_equiv]
  refine sum_congr rfl fun x _ => ?_
  change (if prb_gr x ∈ 𝒜 then (SimpleGraph.binomialRandom V p).real {prb_gr x} else 0) = _
  rw [prb_singleton]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
private theorem prb_present_absent_eq [Finite V] (p : I) (E F : Finset (Sym2 V))
    (hEF : Disjoint E F)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (SimpleGraph.binomialRandom V p).real
      {G | (∀ e ∈ E, e ∈ G.edgeSet) ∧ ∀ e ∈ F, e ∉ G.edgeSet} =
        (p : ℝ) ^ E.card * (1 - (p : ℝ)) ^ F.card := by
  classical
  have := Fintype.ofFinite V
  have h1 := prb_w_present_absent (E := {e : Sym2 V // ¬ e.IsDiag}) (p : ℝ)
    (E.subtype _) (F.subtype _) (by
      rw [disjoint_left]
      intro e he hf
      exact disjoint_left.1 hEF (mem_subtype.1 he) (mem_subtype.1 hf))
  rw [card_subtype, card_subtype, filter_true_of_mem hE, filter_true_of_mem hF] at h1
  rw [prb_real, ← h1]
  refine sum_congr rfl fun x _ => ?_
  have : (prb_gr x ∈ ({G | (∀ e ∈ E, e ∈ G.edgeSet) ∧ ∀ e ∈ F, e ∉ G.edgeSet} :
      Set (SimpleGraph V))) ↔ (∀ e ∈ E.subtype (fun e : Sym2 V => ¬ e.IsDiag), x e = true) ∧
        ∀ e ∈ F.subtype (fun e : Sym2 V => ¬ e.IsDiag), x e = false := by
    simp only [Set.mem_ofPred_eq, mem_subtype, ← prb_mem_gr, ← Bool.not_eq_true]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun e he => h _ he, fun e he => h' _ he⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun e he => h ⟨e, hE e he⟩ he, fun e he => h' ⟨e, hF e he⟩ he⟩
  simp only [this]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- Prescribed edges present and prescribed edges absent. -/
private theorem pr_present_absent [Finite V] (p : I) (E F : Finset (Sym2 V)) (hEF : Disjoint E F)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (SimpleGraph.binomialRandom V p).real
      {G | (∀ e ∈ E, e ∈ G.edgeSet) ∧ ∀ e ∈ F, e ∉ G.edgeSet} ≤
        (p : ℝ) ^ E.card * (1 - (p : ℝ)) ^ F.card :=
  (prb_present_absent_eq p E F hEF hE hF).le

omit [Fintype V] [DecidableEq V] in
private theorem fail_nonneg (p : I) (𝒜 : Set (SimpleGraph V)) : 0 ≤ Fail p 𝒜 :=
  MeasureTheory.measureReal_nonneg

omit [Fintype V] [DecidableEq V] in
private theorem fail_anti [Finite V] {p : I} {𝒜 ℬ : Set (SimpleGraph V)} (h : 𝒜 ⊆ ℬ) : Fail p ℬ ≤
    Fail p 𝒜 :=
  MeasureTheory.measureReal_mono (Set.compl_subset_compl.2 h)

omit [Fintype V] [DecidableEq V] in
private lemma prb_fail_le_one [Finite V] (p : I) (𝒜 : Set (SimpleGraph V)) : Fail p 𝒜 ≤ 1 :=
  MeasureTheory.measureReal_le_one

omit [Fintype V] [DecidableEq V] in
private theorem fail_inter (p : I) (𝒜 ℬ : Set (SimpleGraph V)) :
    Fail p (𝒜 ∩ ℬ) ≤ Fail p 𝒜 + Fail p ℬ := by
  unfold Fail
  rw [Set.compl_inter]
  exact MeasureTheory.measureReal_union_le _ _

omit [Fintype V] [DecidableEq V] in
private theorem fail_biInter [Finite V] (p : I) {κ : Type*} (S : Finset κ)
    (𝒜 : κ → Set (SimpleGraph V)) :
    Fail p {G | ∀ i ∈ S, G ∈ 𝒜 i} ≤ ∑ i ∈ S, Fail p (𝒜 i) := by
  have := Fintype.ofFinite V
  unfold Fail
  refine le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _))
    (MeasureTheory.measureReal_biUnion_finset_le S fun i => (𝒜 i)ᶜ)
  intro G hG
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hG
  obtain ⟨i, hi, h⟩ := hG
  exact Set.mem_biUnion (s := (S : Set κ)) hi h

open scoped Classical in
private lemma prb_fail (p : I) (𝒜 : Set (SimpleGraph V)) :
    Fail p 𝒜 = ∑ x : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        prb_w (p : ℝ) x * (if prb_gr x ∉ 𝒜 then 1 else 0) := by
  unfold Fail
  rw [prb_real]
  simp only [Set.mem_compl_iff]

private lemma prb_two (p q r : I) (h : (r : ℝ) = 1 - (1 - (p : ℝ)) * (1 - q))
    (𝒜 : Set (SimpleGraph V)) :
    Fail r 𝒜 = ∑ x : {e : Sym2 V // ¬ e.IsDiag} → Bool,
      prb_w (p : ℝ) x * Fail q {G | prb_gr x ⊔ G ∈ 𝒜} := by
  classical
  rw [prb_fail, h, ← prb_conv]
  refine sum_congr rfl fun x _ => ?_
  rw [prb_fail]
  simp only [Set.mem_ofPred_eq, prb_sup]

omit [Fintype V] [DecidableEq V] in
private theorem fail_mono_p [Finite V] {p q : I} (h : p ≤ q) {𝒜 : Set (SimpleGraph V)}
    (h𝒜 : IsUpperSet 𝒜) :
    Fail q 𝒜 ≤ Fail p 𝒜 := by
  classical
  have := Fintype.ofFinite V
  have h' : (p : ℝ) ≤ q := h
  rcases eq_or_lt_of_le p.2.2 with hp | hp
  · have : p = q := Subtype.ext (le_antisymm h' (hp ▸ q.2.2))
    rw [this]
  have hp' : 0 < 1 - (p : ℝ) := by linarith
  let s : I := ⟨(q - p) / (1 - p), div_nonneg (by linarith) hp'.le,
    (div_le_one hp').2 (by linarith [q.2.2])⟩
  have hs : (q : ℝ) = 1 - (1 - (p : ℝ)) * (1 - s) := by
    change (q : ℝ) = 1 - (1 - (p : ℝ)) * (1 - (q - p) / (1 - p))
    field_simp
    ring
  rw [prb_two p s q hs, prb_fail p]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (prb_w_nonneg p.2.1 p.2.2 x)
  split_ifs with hx
  swap
  · exact prb_fail_le_one _ _
  · have : {G | prb_gr x ⊔ G ∈ 𝒜} = Set.univ :=
      Set.eq_univ_of_forall fun G => h𝒜 le_sup_left hx
    rw [this]
    simp [Fail]

omit [Fintype V] [DecidableEq V] in
/-- Two rounds of exposure. -/
private theorem sprinkle [Finite V] {p₁ p₂ p : I} (hp : (p₁ : ℝ) + p₂ ≤ p)
    {ℬ 𝒜 : Set (SimpleGraph V)}
    (h𝒜 : IsUpperSet 𝒜) {δ₁ δ₂ : ℝ} (h₁ : Fail p₁ ℬ ≤ δ₁)
    (h₂ : ∀ G₁ ∈ ℬ, Fail p₂ {G₂ | G₁ ⊔ G₂ ∈ 𝒜} ≤ δ₂) (hδ₂ : 0 ≤ δ₂) : Fail p 𝒜 ≤ δ₁ + δ₂ := by
  classical
  have := Fintype.ofFinite V
  have h1 := p₁.2.1
  have h2 := p₂.2.1
  have h3 := p₁.2.2
  have h4 := p₂.2.2
  let r : I := ⟨1 - (1 - (p₁ : ℝ)) * (1 - p₂), by nlinarith, by nlinarith⟩
  have hr : r ≤ p := by
    change 1 - (1 - (p₁ : ℝ)) * (1 - p₂) ≤ p
    nlinarith
  refine (fail_mono_p hr h𝒜).trans ?_
  rw [prb_two p₁ p₂ r rfl]
  calc _ ≤ ∑ x : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        (prb_w (p₁ : ℝ) x * (if prb_gr x ∉ ℬ then 1 else 0) + prb_w (p₁ : ℝ) x * δ₂) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (prb_w_nonneg h1 h3 x)
        split_ifs with hx
        · rw [zero_add]
          exact h₂ _ hx
        · linarith [prb_fail_le_one p₂ {G | prb_gr x ⊔ G ∈ 𝒜}]
    _ = Fail p₁ ℬ + δ₂ := by
        rw [sum_add_distrib, ← sum_mul, prb_w_sum, one_mul, prb_fail]
    _ ≤ _ := by linarith

end
end ProbAPart

/-! ### Edges between large sets -/

section ProbBPart
open Finset Filter unitInterval

private lemma prb_choose_le (N m : ℕ) (hm : 0 < m) :
    (N.choose m : ℝ) ≤ Real.exp (m * Real.log (Real.exp 1 * N / m)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
    exact (Real.exp_pos _).le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < Real.exp 1 * N / m := by positivity
  rw [Real.exp_nat_mul, Real.exp_log hpos, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  have h1 : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m N
  have h2 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hm'.le m
  have hf : (0 : ℝ) < m.factorial := by positivity
  rw [div_le_iff₀ hf] at h2
  refine h1.trans ?_
  rw [div_le_div_iff₀ hf (by positivity)]
  nlinarith [pow_pos hN' m]

private lemma prb_one_sub_pow_le {p : ℝ} (h1 : p ≤ 1) (k : ℕ) {t : ℝ} (hp : 0 ≤ p)
    (ht : t ≤ k) : (1 - p) ^ k ≤ Real.exp (-(p * t)) := by
  calc (1 - p) ^ k ≤ Real.exp (-p) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) k
    _ = Real.exp (-(p * k)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The probability that no edge of a given set of pairs is present. -/
private lemma prb_absent [Finite V] (p : I) (P : Finset (V × V)) (hP : ∀ x ∈ P, x.1 ≠ x.2)
    (hP' : ∀ x ∈ P, ∀ y ∈ P, s(x.1, x.2) = s(y.1, y.2) → x = y) :
    (SimpleGraph.binomialRandom V p).real {G | ∀ x ∈ P, ¬ G.Adj x.1 x.2} =
      (1 - (p : ℝ)) ^ P.card := by
  classical
  have := Fintype.ofFinite V
  have h := prb_present_absent_eq p ∅ (P.image fun x => s(x.1, x.2)) (disjoint_empty_left _)
    (by simp) (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      exact hP x hx)
  rw [card_empty, pow_zero, one_mul, card_image_of_injOn hP'] at h
  rw [← h]
  congr 1
  ext G
  simp only [notMem_empty, false_imp_iff, implies_true, true_and, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩

omit [Fintype V] in
/-- Edges between any two disjoint `m`-sets of `Ω`, across the classes of `cls`. -/
private theorem rf_joined [Finite V] (p : I) (Ω : Finset V) (cls : V → V) (q m : ℕ) (hm : 0 < m)
    (hq : ∀ x ∈ Ω, (Ω.filter fun y => cls y = cls x).card ≤ q) (hqm : 2 * q ≤ m)
    (hp : 4 * Real.log (Real.exp 1 * Ω.card / m) + 4 ≤ (p : ℝ) * m) :
    Fail p {G | JoinedOn (cut cls G) Ω m} ≤ Real.exp (-m) := by
  have := Fintype.ofFinite V
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Λ := Real.log (Real.exp 1 * Ω.card / m)
  -- pairs of disjoint sets of size exactly `m`
  let S := ((Ω.powersetCard m) ×ˢ (Ω.powersetCard m)).filter fun X => Disjoint X.1 X.2
  let P (X : Finset V × Finset V) := (X.1 ×ˢ X.2).filter fun z => cls z.1 ≠ cls z.2
  have h1 : Fail p {G | JoinedOn (cut cls G) Ω m} ≤
      Fail p {G | ∀ X ∈ S, G ∈ {G | ∀ x ∈ P X, ¬ G.Adj x.1 x.2}ᶜ} := by
    refine fail_anti fun G hG X hXΩ Y hYΩ hX hY hXY => ?_
    obtain ⟨X', hX', hXc⟩ := exists_subset_card_eq hX
    obtain ⟨Y', hY', hYc⟩ := exists_subset_card_eq hY
    have hmem : (X', Y') ∈ S := by
      refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · exact mem_powersetCard.2 ⟨hX'.trans hXΩ, hXc⟩
      · exact mem_powersetCard.2 ⟨hY'.trans hYΩ, hYc⟩
      · exact disjoint_of_subset_left hX' (disjoint_of_subset_right hY' hXY)
    have h := hG _ hmem
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨⟨x, y⟩, hxy, h⟩ := h
    obtain ⟨hxy, hc⟩ := mem_filter.1 hxy
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    exact ⟨x, hX' hx, y, hY' hy, h, hc⟩
  have h2 : ∀ X ∈ S, Fail p {G | ∀ x ∈ P X, ¬ G.Adj x.1 x.2}ᶜ ≤
      Real.exp (-(p * ((m : ℝ) ^ 2 / 2))) := by
    rintro ⟨X, Y⟩ hXY
    obtain ⟨h, hd⟩ := mem_filter.1 hXY
    obtain ⟨hX, hY⟩ := mem_product.1 h
    obtain ⟨hXΩ, hXc⟩ := mem_powersetCard.1 hX
    obtain ⟨hYΩ, hYc⟩ := mem_powersetCard.1 hY
    dsimp only at hXΩ hXc hYΩ hYc hd
    unfold Fail
    rw [compl_compl, prb_absent p _ (fun z hz h => by
      have h' := (mem_filter.1 hz).2
      exact h' (congrArg cls h))]
    · refine prb_one_sub_pow_le p.2.2 _ p.2.1 ?_
      have hc : m * (m - q) ≤ (P (X, Y)).card := by
        have : (P (X, Y)).card = ∑ x ∈ X, (Y.filter fun y => cls x ≠ cls y).card := by
          simp only [P, card_filter, sum_product]
        rw [this, ← hXc, ← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun x hx => ?_
        have h3 := card_filter_add_card_filter_not (s := Y) fun y => cls y = cls x
        have h4 : (Y.filter fun y => cls y = cls x).card ≤ q :=
          (card_le_card (filter_subset_filter _ hYΩ)).trans (hq x (hXΩ hx))
        have h5 : (Y.filter fun y => cls x ≠ cls y) = Y.filter fun y => ¬ cls y = cls x :=
          filter_congr fun y _ => ne_comm
        rw [h5]
        omega
      have hc' : ((m * (m - q) : ℕ) : ℝ) ≤ ((P (X, Y)).card : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hc'
      have hqm' : (2 : ℝ) * q ≤ m := by exact_mod_cast hqm
      nlinarith
    · rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' he
      have hx := mem_product.1 (mem_filter.1 hx).1
      have hx' := mem_product.1 (mem_filter.1 hx').1
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have h1 : x = y' := h1
        exact (disjoint_left.1 hd (h1 ▸ hx.1) hx'.2).elim
  have h3 : (S.card : ℝ) ≤ Real.exp (2 * m * Λ) := by
    have h4 : S.card ≤ Ω.card.choose m * Ω.card.choose m := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, card_powersetCard]
    have h5 := prb_choose_le Ω.card m hm
    calc (S.card : ℝ) ≤ (Ω.card.choose m : ℝ) * Ω.card.choose m := by exact_mod_cast h4
      _ ≤ Real.exp (m * Λ) * Real.exp (m * Λ) :=
          mul_le_mul h5 h5 (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine (h1.trans (fail_biInter p S _)).trans ((sum_le_card_nsmul _ _ _ h2).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

end
end ProbBPart

/-! ### Neighbourhoods of small sets -/

section ProbCPart
open Finset Filter unitInterval

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The probability that `Y` is the neighbourhood of `U` in `F`. -/
private lemma prb_nb_eq [Finite V] (p : I) (U F Y : Finset V) (hUF : Disjoint U F) (hY : Y ⊆ F) :
    (SimpleGraph.binomialRandom V p).real {G | nbIn G U F = Y} ≤
      ((U.card : ℝ) * p) ^ Y.card * (1 - (p : ℝ)) ^ (U.card * (F.card - Y.card)) := by
  classical
  have := Fintype.ofFinite V
  let A : Finset (Sym2 V) := (U ×ˢ (F \ Y)).image fun z => s(z.1, z.2)
  let E (g : Y → U) : Finset (Sym2 V) := univ.image fun y : Y => s((g y).1, y.1)
  have hUY : ∀ x ∈ U, ∀ y ∈ F, x ≠ y := fun x hx y hy h => disjoint_left.1 hUF hx (h ▸ hy)
  have hA : A.card = U.card * (F.card - Y.card) := by
    rw [card_image_of_injOn, card_product, card_sdiff_of_subset hY]
    rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' he
    simp only [coe_product, Set.mem_prod, mem_coe] at hx hx'
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd h1 (hUY _ hx.1 _ (mem_sdiff.1 hx'.2).1)
  have hE (g : Y → U) : (E g).card = Y.card := by
    rw [card_image_of_injective, card_univ, Fintype.card_coe]
    intro y y' he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · exact absurd h1 (hUY _ (g y).2 _ (hY y'.2))
  have hsub : {G : SimpleGraph V | nbIn G U F = Y} ⊆
      ⋃ g : Y → U, {G | (∀ e ∈ E g, e ∈ G.edgeSet) ∧ ∀ e ∈ A, e ∉ G.edgeSet} := by
    intro G hG
    have hG : nbIn G U F = Y := hG
    have h1 (y : Y) : ∃ x : U, G.Adj x.1 y.1 := by
      obtain ⟨_, x, hx, h⟩ := mem_nbIn.1 (hG ▸ y.2 : y.1 ∈ nbIn G U F)
      exact ⟨⟨x, hx⟩, h⟩
    choose g hg using h1
    refine Set.mem_iUnion.2 ⟨g, ?_, ?_⟩
    · intro e he
      obtain ⟨y, _, rfl⟩ := mem_image.1 he
      exact hg y
    · intro e he h
      obtain ⟨⟨x, y⟩, hz, rfl⟩ := mem_image.1 he
      obtain ⟨hx, hy⟩ := mem_product.1 hz
      obtain ⟨hyF, hyY⟩ := mem_sdiff.1 hy
      exact hyY (hG ▸ mem_nbIn.2 ⟨hyF, x, hx, h⟩)
  refine (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans
    ((MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_)
  have hg (g : Y → U) : (SimpleGraph.binomialRandom V p).real
      {G | (∀ e ∈ E g, e ∈ G.edgeSet) ∧ ∀ e ∈ A, e ∉ G.edgeSet} ≤
        (p : ℝ) ^ Y.card * (1 - (p : ℝ)) ^ (U.card * (F.card - Y.card)) := by
    rw [← hA, ← hE g]
    refine pr_present_absent p _ _ ?_ ?_ ?_
    · rw [disjoint_left]
      intro e he he'
      obtain ⟨y, _, rfl⟩ := mem_image.1 he
      obtain ⟨⟨x, y'⟩, hz, h⟩ := mem_image.1 he'
      obtain ⟨hx, hy⟩ := mem_product.1 hz
      obtain ⟨hyF, hyY⟩ := mem_sdiff.1 hy
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2 : y' = y.1 := h2
        exact hyY (h2 ▸ y.2)
      · exact hUY _ hx _ (hY y.2) h1
    · intro e he
      obtain ⟨y, _, rfl⟩ := mem_image.1 he
      exact hUY _ (g y).2 _ (hY y.2)
    · intro e he
      obtain ⟨⟨x, y⟩, hz, rfl⟩ := mem_image.1 he
      obtain ⟨hx, hy⟩ := mem_product.1 hz
      exact hUY _ hx _ (mem_sdiff.1 hy).1
  refine (sum_le_sum fun g _ => hg g).trans ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, nsmul_eq_mul,
    mul_pow, Nat.cast_pow, mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- A weighted count of the subsets with fewer than `k` elements. -/
private lemma prb_sum_small (F : Finset V) (k : ℕ) (a y : ℝ) (ha : 0 ≤ a) (hy : 0 < y) (hy1 : y ≤ 1)
    :
    ∑ Y ∈ F.powerset.filter (fun Y => Y.card < k), a ^ Y.card ≤
      (y⁻¹) ^ k * Real.exp (a * y * F.card) := by
  calc ∑ Y ∈ F.powerset.filter (fun Y => Y.card < k), a ^ Y.card ≤
      ∑ Y ∈ F.powerset.filter (fun Y => Y.card < k), (y⁻¹) ^ k * (a * y) ^ Y.card := by
        refine sum_le_sum fun Y hY => ?_
        have h : Y.card ≤ k := (mem_filter.1 hY).2.le
        have h1 : 1 ≤ (y⁻¹) ^ k * y ^ Y.card := by
          rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_of_le_one hy.le hy1 h
        rw [mul_pow]
        nlinarith [pow_nonneg ha Y.card]
    _ ≤ ∑ Y ∈ F.powerset, (y⁻¹) ^ k * (a * y) ^ Y.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (y⁻¹) ^ k * (a * y + 1) ^ F.card := by
        rw [← mul_sum, ← sum_pow_mul_eq_add_pow]
        simp
    _ ≤ (y⁻¹) ^ k * Real.exp (a * y) ^ F.card := by
        gcongr
        exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

private lemma prb_expand_one (p : I) (F U : Finset V) (u d : ℕ) (hd : 0 < d) (hU : 0 < U.card)
    (hUu : U.card ≤ u)
    (h1 : 2 * (u * (d + 1)) ≤ F.card) (hd' : (d : ℝ) ≤ p * F.card)
    (h2 : 8 * Real.log (Fintype.card V) + 2 * d * Real.log (3 * p * F.card / d) ≤ p * F.card) :
    Fail p {G | d * U.card ≤ (nbIn G U (F \ U)).card} ≤
      (((Fintype.card V : ℝ) ^ 4)⁻¹) ^ U.card := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hj : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hN : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast hU.trans_le (card_le_univ U)
  have hpf : 0 < (p : ℝ) * F.card := hd0.trans_le hd'
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) < p := by
    refine lt_of_le_of_ne hp0 fun h => ?_
    rw [← h, zero_mul] at hpf
    exact lt_irrefl _ hpf
  have hf : (0 : ℝ) < F.card := (pos_iff_pos_of_mul_pos hpf).1 hp1
  set f : ℝ := (F.card : ℝ)
  set j : ℝ := (U.card : ℝ)
  let S := (F \ U).powerset.filter fun Y => Y.card < d * U.card
  have hsub : ({G : SimpleGraph V | d * U.card ≤ (nbIn G U (F \ U)).card})ᶜ ⊆
      ⋃ Y ∈ S, {G | nbIn G U (F \ U) = Y} := by
    intro G hG
    have hG : ¬ d * U.card ≤ (nbIn G U (F \ U)).card := hG
    exact Set.mem_biUnion (s := (S : Set (Finset V)))
      (mem_filter.2 ⟨mem_powerset.2 fun y hy => (mem_nbIn.1 hy).1, not_le.1 hG⟩) rfl
  have h3 : ∀ Y ∈ S, (SimpleGraph.binomialRandom V p).real {G | nbIn G U (F \ U) = Y} ≤
      (j * p) ^ Y.card * Real.exp (-(p * (j * f / 2))) := by
    intro Y hY
    obtain ⟨hYF, hYc⟩ := mem_filter.1 hY
    refine (prb_nb_eq p U (F \ U) Y disjoint_sdiff (mem_powerset.1 hYF)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine prb_one_sub_pow_le p.2.2 _ hp0 ?_
    have h4 : F.card ≤ 2 * ((F \ U).card - Y.card) := by
      have h5 : F.card - U.card ≤ (F \ U).card := le_card_sdiff _ _
      have h6 : U.card * (d + 1) ≤ u * (d + 1) := Nat.mul_le_mul_right _ hUu
      have h7 : U.card * (d + 1) = d * U.card + U.card := by ring
      omega
    have h4' : (F.card : ℝ) ≤ 2 * (((F \ U).card - Y.card : ℕ) : ℝ) := by exact_mod_cast h4
    rw [Nat.cast_mul]
    nlinarith
  have h4 := prb_sum_small (F \ U) (d * U.card) (j * p) (d / (p * f)) (by positivity)
    (by positivity) ((div_le_one hpf).2 hd')
  have h5 : Real.exp (j * p * (d / (p * f)) * (F \ U).card) ≤ Real.exp (d * j) := by
    refine Real.exp_le_exp.2 ?_
    have h6 : ((F \ U).card : ℝ) ≤ f := Nat.cast_le.2 (card_le_card sdiff_subset)
    have h7 : j * p * (d / (p * f)) * f = d * j := by
      field_simp
    rw [← h7]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h6 : ((d / ((p : ℝ) * f))⁻¹) ^ (d * U.card) =
      Real.exp (d * j * Real.log ((p : ℝ) * f / d)) := by
    rw [inv_div, ← Real.exp_log (show 0 < (p : ℝ) * f / d by positivity), ← Real.exp_nat_mul,
      Real.log_exp, Nat.cast_mul]
  have h7 : 1 + Real.log ((p : ℝ) * f / d) ≤ Real.log (3 * p * f / d) := by
    have h8 : 3 * (p : ℝ) * f / d = 3 * (p * f / d) := by ring
    rw [h8, Real.log_mul (by norm_num) (by positivity)]
    have : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    linarith
  calc _ ≤ ∑ Y ∈ S, (SimpleGraph.binomialRandom V p).real {G | nbIn G U (F \ U) = Y} :=
        (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans
          (MeasureTheory.measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ Y ∈ S, (j * p) ^ Y.card * Real.exp (-(p * (j * f / 2))) := sum_le_sum h3
    _ ≤ (Real.exp (d * j * Real.log (p * f / d)) * Real.exp (d * j)) *
          Real.exp (-(p * (j * f / 2))) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← h6]
        exact h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ ≤ Real.exp (-(4 * Real.log (Fintype.card V)) * j) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h8 := mul_le_mul_of_nonneg_left h7 (mul_pos hd0 hj).le
        have h9 := mul_le_mul_of_nonneg_left h2 hj.le
        nlinarith
    _ = _ := by
        have h8 : 4 * Real.log (Fintype.card V) = Real.log ((Fintype.card V : ℝ) ^ 4) := by
          rw [Real.log_pow]
          norm_num
        rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, h8, Real.exp_log (by positivity)]

/-- Small sets have many neighbours in a large set `F`. -/
private theorem rf_expand (p : I) (F : Finset V) (u d : ℕ) (hd : 0 < d)
    (h1 : 2 * (u * (d + 1)) ≤ F.card) (hd' : (d : ℝ) ≤ p * F.card)
    (h2 : 8 * Real.log (Fintype.card V) + 2 * d * Real.log (3 * p * F.card / d) ≤ p * F.card) :
    Fail p {G | ∀ U : Finset V, U.card ≤ u → d * U.card ≤ (nbIn G U (F \ U)).card} ≤
      2 / (Fintype.card V : ℝ) ^ 2 := by
  let S := ((univ : Finset V).powerset.erase ∅).filter fun U => U.card ≤ u
  have h3 : Fail p {G | ∀ U : Finset V, U.card ≤ u → d * U.card ≤ (nbIn G U (F \ U)).card} ≤
      Fail p {G | ∀ U ∈ S, G ∈ {G | d * U.card ≤ (nbIn G U (F \ U)).card}} := by
    refine fail_anti fun G hG U hU => ?_
    rcases eq_or_ne U ∅ with rfl | hU'
    · simp
    · exact hG U (mem_filter.2 ⟨mem_erase.2 ⟨hU', mem_powerset.2 (subset_univ _)⟩, hU⟩)
  refine (h3.trans (fail_biInter p S _)).trans ?_
  set c : ℝ := ((Fintype.card V : ℝ) ^ 4)⁻¹
  have hc : 0 ≤ c := by positivity
  calc _ ≤ ∑ U ∈ S, c ^ U.card := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨hU, hU'⟩ := mem_filter.1 hU
        exact prb_expand_one p F U u d hd
          (card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hU).1)) hU' h1 hd' h2
    _ ≤ ∑ U ∈ (univ : Finset V).powerset.erase ∅, c ^ U.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (c + 1) ^ Fintype.card V - 1 := by
        have h := sum_erase_add (univ : Finset V).powerset (fun U => c ^ U.card)
          (empty_mem_powerset _)
        have h' := sum_pow_mul_eq_add_pow c 1 (univ : Finset V)
        simp only [one_pow, mul_one, card_univ] at h'
        rw [h', card_empty, pow_zero] at h
        linarith
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
        · rw [h0]
          simp
        have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h0
        have hNc : (Fintype.card V : ℝ) * c ≤ 1 / (Fintype.card V : ℝ) ^ 2 := by
          simp only [c]
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (Fintype.card V : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 4 :=
            pow_le_pow_right₀ hN (by norm_num)
          nlinarith
        have h1' : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 1 :=
          (div_le_one (by positivity)).2 (one_le_pow₀ hN)
        have h4 : (c + 1) ^ Fintype.card V ≤ Real.exp (Fintype.card V * c) := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        have h5 : 0 ≤ (Fintype.card V : ℝ) * c := by positivity
        have h6 := Real.abs_exp_sub_one_le (x := Fintype.card V * c)
          (by rw [abs_of_nonneg h5]; exact hNc.trans h1')
        rw [abs_of_nonneg h5] at h6
        have h7 := (abs_le.1 h6).2
        have h8 : 2 / (Fintype.card V : ℝ) ^ 2 = 2 * (1 / (Fintype.card V : ℝ) ^ 2) := by ring
        rw [h8]
        linarith

end
end ProbCPart

/-! ### Sparse joined graphs and isolated vertices -/

section ProbDPart
open Finset Filter unitInterval

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expectation over `G(V, p)`, as a finite sum. -/
private noncomputable def prb_E (p : I) (f : SimpleGraph V → ℝ) : ℝ :=
  ∑ x : {e : Sym2 V // ¬ e.IsDiag} → Bool, prb_w (p : ℝ) x * f (prb_gr x)

private lemma prb_E_mono (p : I) {f g : SimpleGraph V → ℝ} (h : ∀ G, f G ≤ g G) :
    prb_E p f ≤ prb_E p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (prb_w_nonneg p.2.1 p.2.2 x)

private lemma prb_E_add (p : I) (f g : SimpleGraph V → ℝ) :
    prb_E p (fun G => f G + g G) = prb_E p f + prb_E p g := by
  simp only [prb_E, mul_add, sum_add_distrib]

private lemma prb_E_smul (p : I) (c : ℝ) (f : SimpleGraph V → ℝ) :
    prb_E p (fun G => c * f G) = c * prb_E p f := by
  simp only [prb_E, mul_sum]
  exact sum_congr rfl fun x _ => by ring

private lemma prb_E_const (p : I) (c : ℝ) : prb_E p (fun _ : SimpleGraph V => c) = c := by
  simp only [prb_E, ← sum_mul, prb_w_sum, one_mul]

private lemma prb_E_sum (p : I) {κ : Type*} (S : Finset κ) (f : κ → SimpleGraph V → ℝ) :
    prb_E p (fun G => ∑ i ∈ S, f i G) = ∑ i ∈ S, prb_E p (f i) := by
  simp only [prb_E, mul_sum]
  exact sum_comm

open scoped Classical in
private lemma prb_E_ind (p : I) (𝒜 : Set (SimpleGraph V)) :
    prb_E p (fun G => if G ∈ 𝒜 then 1 else 0) = (SimpleGraph.binomialRandom V p).real 𝒜 :=
  (prb_real p 𝒜).symm

omit [DecidableEq V] in
open scoped Classical in
/-- Markov's inequality for the number of adjacent pairs. -/
private lemma prb_edges (p : I) (c : ℝ) :
    (SimpleGraph.binomialRandom V p).real
      {G | c ≤ ((univ.filter fun z : V × V => G.Adj z.1 z.2).card : ℝ)} * c ≤
        (Fintype.card V : ℝ) ^ 2 * p := by
  classical
  rw [mul_comm, ← prb_E_ind, ← prb_E_smul]
  calc _ ≤ prb_E p (fun G => ∑ z : V × V, if G ∈ {G : SimpleGraph V | G.Adj z.1 z.2} then
        (1 : ℝ) else 0) := by
        refine prb_E_mono p fun G => ?_
        have h : ((univ.filter fun z : V × V => G.Adj z.1 z.2).card : ℝ) =
            ∑ z : V × V, if G ∈ {G : SimpleGraph V | G.Adj z.1 z.2} then (1 : ℝ) else 0 := by
          rw [card_filter, Nat.cast_sum]
          exact sum_congr rfl fun z _ => by simp
        rw [← h]
        split_ifs with h'
        · rw [mul_one]
          exact h'
        · rw [mul_zero]
          positivity
    _ = ∑ z : V × V, (SimpleGraph.binomialRandom V p).real {G | G.Adj z.1 z.2} := by
        rw [prb_E_sum]
        exact sum_congr rfl fun z _ => prb_E_ind p _
    _ ≤ ∑ z : V × V, (p : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z.1 = z.2
        · have : {G : SimpleGraph V | G.Adj z.1 z.2} = ∅ := by
            ext G
            simp [hz]
          rw [this]
          simpa using p.2.1
        · have h := pr_present_absent p {s(z.1, z.2)} ∅ (disjoint_empty_right _)
            (by simpa using hz) (by simp)
          simpa using h
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
        ring

/-- The vertex `v` is isolated. -/
private def prb_iso (v : V) : Set (SimpleGraph V) := {G | ∀ w, ¬ G.Adj v w}

omit [DecidableEq V] in
private lemma prb_iso_one (p : I) (v : V) :
    (SimpleGraph.binomialRandom V p).real (prb_iso v) =
      (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  have h := prb_absent p ((univ.erase v).map ⟨fun w => (v, w), Prod.mk_right_injective v⟩)
    (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
      exact (ne_of_mem_erase hw).symm)
    (by
      intro x hx y hy he
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
      obtain ⟨w', hw', rfl⟩ := mem_map.1 hy
      have := Sym2.congr_right.1 he
      change w = w' at this
      rw [this])
  rw [card_map, card_erase_of_mem (mem_univ v), card_univ] at h
  rw [← h]
  congr 1
  ext G
  constructor
  · intro hG x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact hG w
  · intro hG w hw
    exact hG (v, w) (mem_map.2 ⟨w, mem_erase.2 ⟨hw.ne', mem_univ _⟩, rfl⟩) hw

omit [DecidableEq V] in
private lemma prb_iso_two (p : I) {v v' : V} (hv : v ≠ v') :
    (SimpleGraph.binomialRandom V p).real (prb_iso v ∩ prb_iso v') =
      (1 - (p : ℝ)) ^ ((Fintype.card V - 1) + (Fintype.card V - 2)) := by
  classical
  let P₁ := (univ.erase v).map ⟨fun w => (v, w), Prod.mk_right_injective v⟩
  let P₂ := ((univ.erase v).erase v').map ⟨fun w => (v', w), Prod.mk_right_injective v'⟩
  have m1 : ∀ x ∈ P₁, x.1 = v ∧ x.2 ≠ v := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact ⟨rfl, ne_of_mem_erase hw⟩
  have m2 : ∀ x ∈ P₂, x.1 = v' ∧ x.2 ≠ v' ∧ x.2 ≠ v := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact ⟨rfl, ne_of_mem_erase hw, ne_of_mem_erase (mem_of_mem_erase hw)⟩
  have hd : Disjoint P₁ P₂ := by
    rw [disjoint_left]
    exact fun x hx hx' => hv ((m1 x hx).1.symm.trans (m2 x hx').1)
  have h := prb_absent p (P₁ ∪ P₂)
    (by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · rw [(m1 x hx).1]
        exact (m1 x hx).2.symm
      · rw [(m2 x hx).1]
        exact (m2 x hx).2.1.symm)
    (by
      intro x hx y hy he
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · have hx := m1 x hx
        have hy := m1 y hy
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1.symm.trans hx.1) hy.2
      · have hx := m1 x hx
        have hy := m2 y hy
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hx.1.symm.trans (h1.trans hy.1)) hv
        · exact absurd (h1.symm.trans hx.1) hy.2.2
      · have hx := m2 x hx
        have hy := m1 y hy
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hy.1.symm.trans (h1.symm.trans hx.1)) hv
        · exact absurd (h2.trans hy.1) hx.2.2
      · have hx := m2 x hx
        have hy := m2 y hy
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1.symm.trans hx.1) hy.2.1)
  rw [card_union_of_disjoint hd, card_map, card_map, card_erase_of_mem (mem_univ v),
    card_erase_of_mem (mem_erase.2 ⟨hv.symm, mem_univ v'⟩), card_erase_of_mem (mem_univ v),
    card_univ, Nat.sub_sub] at h
  rw [← h]
  congr 1
  ext G
  constructor
  · rintro ⟨hG, hG'⟩ ⟨x, y⟩ hx
    rcases mem_union.1 hx with hx | hx
    · have h1 : x = v := (m1 _ hx).1
      exact h1 ▸ hG y
    · have h1 : x = v' := (m2 _ hx).1
      exact h1 ▸ hG' y
  · intro hG
    have h1 : ∀ w, ¬ G.Adj v w := fun w hw => hG (v, w) (mem_union_left _
      (mem_map.2 ⟨w, mem_erase.2 ⟨hw.ne', mem_univ _⟩, rfl⟩)) hw
    refine ⟨h1, fun w hw => ?_⟩
    have hwv : w ≠ v := fun h => h1 v' (h ▸ hw.symm)
    exact hG (v', w) (mem_union_right _
      (mem_map.2 ⟨w, mem_erase.2 ⟨hw.ne', mem_erase.2 ⟨hwv, mem_univ _⟩⟩, rfl⟩)) hw

omit [DecidableEq V] in
/-- Second moment bound for the absence of isolated vertices. -/
private lemma prb_no_iso (p : I) (hp : (p : ℝ) < 1) (hV : 2 ≤ Fintype.card V) :
    (SimpleGraph.binomialRandom V p).real {G | ∀ v, G ∉ prb_iso v} ≤
      1 / (Fintype.card V * (1 - (p : ℝ)) ^ (Fintype.card V - 1)) + p / (1 - p) := by
  classical
  set N := Fintype.card V
  set α := (1 - (p : ℝ)) ^ (N - 1)
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have hα : 0 < α := pow_pos hq _
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set β := (1 - (p : ℝ)) ^ ((N - 1) + (N - 2))
  have hβ : β = α ^ 2 / (1 - p) := by
    rw [eq_div_iff hq.ne', ← pow_succ, ← pow_mul]
    congr 1
    omega
  let ι (v : V) (G : SimpleGraph V) : ℝ := if G ∈ prb_iso v then 1 else 0
  have h1 (v : V) : prb_E p (ι v) = α := (prb_E_ind p _).trans (prb_iso_one p v)
  have h2 (v w : V) : prb_E p (fun G => ι v G * ι w G) = if v = w then α else β := by
    have h3 : prb_E p (fun G => ι v G * ι w G) =
        (SimpleGraph.binomialRandom V p).real (prb_iso v ∩ prb_iso w) := by
      rw [← prb_E_ind]
      congr 1
      funext G
      by_cases hv : G ∈ prb_iso v <;> by_cases hw : G ∈ prb_iso w <;> simp [ι, hv, hw]
    rw [h3]
    split_ifs with h
    · rw [h, Set.inter_self, prb_iso_one]
    · exact prb_iso_two p h
  have h3 : (SimpleGraph.binomialRandom V p).real {G | ∀ v, G ∉ prb_iso v} * (N * α) ^ 2 ≤
      prb_E p (fun G => (∑ v, ι v G - N * α) ^ 2) := by
    rw [mul_comm, ← prb_E_ind, ← prb_E_smul]
    refine prb_E_mono p fun G => ?_
    split_ifs with h
    · have : ∑ v, ι v G = 0 := sum_eq_zero fun v _ => ite_eq_right_iff.2 fun h' => absurd h' (h v)
      rw [this]
      ring_nf
      exact le_rfl
    · rw [mul_zero]
      positivity
  have h4 : prb_E p (fun G => (∑ v, ι v G - N * α) ^ 2) =
      N * α + N * (N - 1) * β - (N * α) ^ 2 := by
    have h5 : (fun G => (∑ v, ι v G - N * α) ^ 2) = fun G : SimpleGraph V =>
        ((∑ v, ∑ w, ι v G * ι w G) + (-(2 * (N * α))) * ∑ v, ι v G) + (N * α) ^ 2 := by
      funext G
      rw [← sum_mul_sum]
      ring
    rw [h5, prb_E_add, prb_E_add, prb_E_const, prb_E_smul, prb_E_sum, prb_E_sum]
    simp_rw [prb_E_sum, h1, h2]
    have h6 (v : V) : ∑ w, (if v = w then α else β) = α + (N - 1) * β := by
      rw [← add_sum_erase _ _ (mem_univ v), sum_congr rfl fun w hw =>
        ite_eq_right_iff.2 fun h => absurd h.symm (ne_of_mem_erase hw), sum_const,
        card_erase_of_mem (mem_univ v), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega)]
      simp [N]
    simp_rw [h6]
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h4, ← le_div_iff₀ (by positivity)] at h3
  refine h3.trans ?_
  rw [hβ, div_le_iff₀ (by positivity)]
  have h7 : (1 / (N * α) + p / (1 - p)) * (N * α) ^ 2 =
      N * α + N ^ 2 * α ^ 2 / (1 - p) - (N * α) ^ 2 := by
    field_simp
    ring
  rw [h7]
  have h8 : (N : ℝ) * (N - 1) * (α ^ 2 / (1 - p)) = N ^ 2 * α ^ 2 / (1 - p) -
      N * (α ^ 2 / (1 - p)) := by ring
  rw [h8]
  have h9 : 0 ≤ N * (α ^ 2 / (1 - p)) := by positivity
  linarith

end

/-- Sparse graphs in which linear sized sets are joined. -/
private theorem exists_sparse_joined (a : ℕ) (ha : 0 < a) : ∃ K N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∃ (H : SimpleGraph (Fin N)) (E : Finset (Fin N × Fin N)), (∀ x y, H.Adj x y → (x, y) ∈ E) ∧
      E.card ≤ K * N ∧ ∀ X Y : Finset (Fin N), Disjoint X Y → N ≤ a * X.card →
      N ≤ a * Y.card → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y := by
  classical
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨K, hK⟩ := exists_nat_ge ((4 * Real.log (Real.exp 1 * a) + 4) * a)
  refine ⟨2 * K, K + 2 * a + 1, fun N hN => ?_⟩
  have hK0 : (0 : ℝ) < K := by
    refine lt_of_lt_of_le ?_ hK
    have : 0 ≤ Real.log (Real.exp 1 * a) :=
      Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])
    positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hKN : (K : ℝ) ≤ N := by exact_mod_cast (by omega : K ≤ N)
  let p : I := ⟨K / N, by positivity, (div_le_one hN0).2 hKN⟩
  have hpv : (p : ℝ) = K / N := rfl
  let m := (N + a - 1) / a
  have hm : N ≤ a * m := by
    have := Nat.div_add_mod (N + a - 1) a
    have := Nat.mod_lt (N + a - 1) ha
    change N ≤ a * ((N + a - 1) / a)
    omega
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le ha).2 (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm' : (N : ℝ) ≤ a * m := by exact_mod_cast hm
  have h1 := rf_joined p (univ : Finset (Fin N)) id 1 m (by omega)
    (fun x _ => by simp [filter_eq']) (by omega) (by
      rw [card_univ, Fintype.card_fin]
      have h2 : Real.log (Real.exp 1 * N / m) ≤ Real.log (Real.exp 1 * a) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hm0]
        nlinarith [Real.exp_pos 1]
      have h3 : 4 * Real.log (Real.exp 1 * a) + 4 ≤ (p : ℝ) * m := by
        rw [hpv, div_mul_eq_mul_div, le_div_iff₀ hN0]
        have h4 : 0 ≤ 4 * Real.log (Real.exp 1 * a) + 4 := by
          by_contra! h
          nlinarith [mul_pos_of_neg_of_neg h h, Real.log_nonneg
            (show 1 ≤ Real.exp 1 * a by nlinarith [Real.add_one_le_exp 1])]
        calc _ ≤ (4 * Real.log (Real.exp 1 * a) + 4) * (a * m) :=
              mul_le_mul_of_nonneg_left hm' h4
          _ = (4 * Real.log (Real.exp 1 * a) + 4) * a * m := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hK hm0.le
      linarith)
  have h2 := prb_edges (V := Fin N) p (2 * K * N)
  set ℬ : Set (SimpleGraph (Fin N)) := {G | (2 * K * N : ℝ) ≤
    ((univ.filter fun z : Fin N × Fin N => G.Adj z.1 z.2).card : ℝ)}
  have h3 : Fail p ℬᶜ ≤ 1 / 2 := by
    unfold Fail
    rw [compl_compl]
    rw [Fintype.card_fin, hpv] at h2
    have h4 : (N : ℝ) ^ 2 * (K / N) = K * N := by field_simp
    rw [h4] at h2
    have h5 : 0 < (K : ℝ) * N := by positivity
    nlinarith
  have h4 : Real.exp (-(m : ℝ)) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have := Real.add_one_le_exp (m : ℝ)
    norm_num
    linarith
  have h5 := fail_inter p {G : SimpleGraph (Fin N) | JoinedOn (cut id G) univ m} ℬᶜ
  have h6 : ({G : SimpleGraph (Fin N) | JoinedOn (cut id G) univ m} ∩ ℬᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at h5
    simp only [Fail, Set.compl_empty, MeasureTheory.probReal_univ] at h5 h1 h3
    linarith
  obtain ⟨G, hG, hG'⟩ := h6
  refine ⟨G, univ.filter fun z : Fin N × Fin N => G.Adj z.1 z.2, fun x y h => by simpa using h,
    ?_, fun X Y hXY hX hY => ?_⟩
  · have h7 : ¬ (2 * K * N : ℝ) ≤
      ((univ.filter fun z : Fin N × Fin N => G.Adj z.1 z.2).card : ℝ) := hG'
    have h8 := (not_le.1 h7).le
    exact_mod_cast h8
  · have hc (X : Finset (Fin N)) (hX : N ≤ a * X.card) : m ≤ X.card := by
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul ha).2 ?_)
      rw [Nat.succ_mul, mul_comm]
      omega
    obtain ⟨x, hx, y, hy, h⟩ := hG X (subset_univ _) Y (subset_univ _) (hc X hX) (hc Y hY) hXY
    exact ⟨x, hx, y, hy, h.1⟩

private lemma prb_tree_no_iso {n : ℕ} (hn : 2 ≤ n) {T G : SimpleGraph (Fin n)} (hT : T.IsTree)
    (h : T.IsContained G) (v : Fin n) : G ∉ prb_iso v := by
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.1 h
  have hb := Finite.surjective_of_injective f.injective
  obtain ⟨a, rfl⟩ := hb v
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨w⟩ := hT.connected.preconnected a b
  intro hG
  cases w with
  | nil => exact hb rfl
  | cons h' _ => exact hG _ (hf h')

/-- The lower bound: with high probability there is an isolated vertex, so no spanning tree. -/
private theorem lower_bound : Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n)
    (logEdgeProb (1 / 2) n)).real {G | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.IsContained G})
    atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp0 : Tendsto (fun n : ℕ => 1 / 2 * Real.log n / n) atTop (nhds 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (1 / 2)
    simpa [Function.comp_def, mul_div_assoc] using h
  have hb : Tendsto (fun n : ℕ => Real.exp (-(Real.log n / 4)) + 2 * (1 / 2 * Real.log n / n))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(Real.log n / 4))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.atTop_div_const (by norm_num))
    simpa using h1.add (hp0.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun n => MeasureTheory.measureReal_nonneg) ?_ hb
  filter_upwards [hp0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
    eventually_ge_atTop 2] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hp : (logEdgeProb (1 / 2) n : ℝ) = 1 / 2 * Real.log n / n := by
    rw [logEdgeProb, Set.projIcc_of_mem _ ⟨by positivity, by linarith⟩]
  set p := logEdgeProb (1 / 2) n
  have hp3 : (p : ℝ) ≤ 1 / 3 := by rw [hp]; exact hn
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have hpn : (p : ℝ) * n = Real.log n / 2 := by
    rw [hp]
    field_simp
  have hp1 : 0 ≤ (p : ℝ) := p.2.1
  refine (MeasureTheory.measureReal_mono (s₂ := {G | ∀ v, G ∉ prb_iso v})
    (fun G hG => by
      obtain ⟨T, hT, h⟩ := hG
      exact prb_tree_no_iso hn2 hT h) (MeasureTheory.measure_ne_top _ _)).trans ?_
  refine (prb_no_iso p (by linarith) (by simpa using hn2)).trans ?_
  rw [Fintype.card_fin, ← hp]
  refine add_le_add ?_ ?_
  · have h1 : Real.exp (-(3 / 2 * p)) ≤ 1 - p := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hq]
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ hq]
      nlinarith
    have h2 : Real.exp (-(3 / 4 * Real.log n)) ≤ (1 - (p : ℝ)) ^ (n - 1) := by
      calc Real.exp (-(3 / 4 * Real.log n)) = Real.exp (-(3 / 2 * p)) ^ n := by
            rw [← Real.exp_nat_mul]
            congr 1
            linarith
        _ ≤ (1 - (p : ℝ)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
        _ ≤ _ := pow_le_pow_of_le_one hq.le (by linarith) (Nat.sub_le _ _)
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    calc Real.exp (Real.log n / 4) = n * Real.exp (-(3 / 4 * Real.log n)) := by
          nth_rewrite 2 [← Real.exp_log hn0]
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hn0.le
  · rw [div_le_iff₀ hq]
    nlinarith
end ProbDPart

/-! ### Scripts for rooted trees -/

section CoverTreeAPart
open Finset

section
variable {S : Type} [Fintype S] [DecidableEq S] {t : S} {par : S → S} {dep : S → ℕ} {Δ : ℕ}

/-- `f` enumerates `U` by `n` vertical paths; path `j` has the indices `e j + 1, …, e (j + 1)` and
hangs at the vertex of index `w j`. -/
private structure CovScr (t : S) (par : S → S) (U : Finset S) (n : ℕ) (e w : ℕ → ℕ) (f : ℕ → S) :
    Prop where
  e0 : e 0 = 0
  f0 : f 0 = t
  inj : Set.InjOn f (Icc 0 (e n) : Finset ℕ)
  im : (Icc 0 (e n)).image f = U
  he : ∀ j < n, e j < e (j + 1)
  hw : ∀ j < n, w j ≤ e j
  hp1 : ∀ j < n, par (f (e j + 1)) = f (w j)
  hp2 : ∀ j < n, ∀ k, 1 < k → k ≤ e (j + 1) - e j → par (f (e j + k)) = f (e j + k - 1)

omit [Fintype S] in
private lemma CovScr.mono {U : Finset S} {n : ℕ} {e w : ℕ → ℕ} {f : ℕ → S}
    (h : CovScr t par U n e w f) : ∀ j ≤ n, ∀ i ≤ j, e i ≤ e j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge j i with h2 | h2
    · rw [show i = j + 1 by omega]
    · exact (ih (by omega) i h2).trans (h.he j (by omega)).le

omit [Fintype S] in
/-- Adding one vertical path `g 1, …, g l`. -/
private lemma CovScr.extend {U : Finset S} {n : ℕ} {e w : ℕ → ℕ} {f : ℕ → S}
    (h : CovScr t par U n e w f) {l : ℕ} (hl : 1 ≤ l) (g : ℕ → S)
    (hg : Set.InjOn g (Icc 1 l : Finset ℕ)) (hgU : ∀ k, 1 ≤ k → k ≤ l → g k ∉ U)
    (hg1 : par (g 1) ∈ U) (hg2 : ∀ k, 1 < k → k ≤ l → par (g k) = g (k - 1)) :
    ∃ e' w' f', CovScr t par (U ∪ (Icc 1 l).image g) (n + 1) e' w' f' ∧
      (∀ j ≤ n, e' j = e j) ∧ (∀ i ≤ e n, f' i = f i) ∧ e' (n + 1) = e n + l ∧
      f' (e n + l) = g l := by
  obtain ⟨w₀, hw₀, hw₀'⟩ : ∃ i ∈ Icc 0 (e n), f i = par (g 1) := by
    have := h.im ▸ hg1
    simpa using this
  have hw₀ : w₀ ≤ e n := (mem_Icc.1 hw₀).2
  let e' : ℕ → ℕ := fun j => if j ≤ n then e j else e n + l
  let w' : ℕ → ℕ := fun j => if j < n then w j else w₀
  let f' : ℕ → S := fun i => if i ≤ e n then f i else g (i - e n)
  have e'1 : ∀ j ≤ n, e' j = e j := fun j hj => ite_eq_left_iff.2 fun h => absurd hj h
  have e'2 : e' (n + 1) = e n + l := ite_eq_right_iff.2 fun h => by omega
  have w'1 : ∀ j < n, w' j = w j := fun j hj => ite_eq_left_iff.2 fun h => absurd hj h
  have w'2 : w' n = w₀ := ite_eq_right_iff.2 fun h => by omega
  have f'1 : ∀ i ≤ e n, f' i = f i := fun j hj => ite_eq_left_iff.2 fun h => absurd hj h
  have f'2 : ∀ k, 1 ≤ k → f' (e n + k) = g k := fun k hk => by
    have : f' (e n + k) = g (e n + k - e n) := ite_eq_right_iff.2 fun h => by omega
    rw [this, Nat.add_sub_cancel_left]
  have hfU : ∀ i ≤ e n, f i ∈ U := fun i hi => by
    rw [← h.im]
    exact mem_image_of_mem _ (mem_Icc.2 ⟨by omega, hi⟩)
  refine ⟨e', w', f', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e'1, f'1, e'2, f'2 l hl⟩
  · rw [e'1 0 (by omega), h.e0]
  · rw [f'1 0 (by omega), h.f0]
  · intro a ha b hb hab
    rw [e'2, mem_coe, mem_Icc] at ha hb
    rcases Nat.lt_or_ge (e n) a with h1 | h1 <;> rcases Nat.lt_or_ge (e n) b with h2 | h2
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h1.le
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h2.le
      rw [f'2 _ (by omega), f'2 _ (by omega)] at hab
      have := hg (mem_coe.2 (mem_Icc.2 ⟨by omega, by omega⟩))
        (mem_coe.2 (mem_Icc.2 ⟨by omega, by omega⟩)) hab
      omega
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h1.le
      rw [f'2 _ (by omega), f'1 _ h2] at hab
      exact absurd (hab ▸ hfU b h2) (hgU a' (by omega) (by omega))
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h2.le
      rw [f'2 _ (by omega), f'1 _ h1] at hab
      exact absurd (hab ▸ hfU a h1) (hgU b' (by omega) (by omega))
    · rw [f'1 _ h1, f'1 _ h2] at hab
      exact h.inj (mem_coe.2 (mem_Icc.2 ⟨by omega, h1⟩)) (mem_coe.2 (mem_Icc.2 ⟨by omega, h2⟩)) hab
  · rw [e'2]
    ext y
    rw [mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_Icc] at ha
      rcases Nat.lt_or_ge (e n) a with h1 | h1
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h1.le
        exact Or.inr ⟨a', mem_Icc.2 ⟨by omega, by omega⟩, (f'2 _ (by omega)).symm⟩
      · exact Or.inl (f'1 _ h1 ▸ hfU a h1)
    · rintro (hy | ⟨k, hk, rfl⟩)
      · rw [← h.im] at hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        rw [mem_Icc] at hi
        exact ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, f'1 _ hi.2⟩
      · rw [mem_Icc] at hk
        exact ⟨e n + k, mem_Icc.2 ⟨by omega, by omega⟩, f'2 _ hk.1⟩
  · intro j hj
    rcases Nat.lt_or_ge j n with h1 | h1
    · rw [e'1 j h1.le, e'1 (j + 1) h1]
      exact h.he j h1
    · obtain rfl : j = n := by omega
      rw [e'1 j le_rfl, e'2]
      omega
  · intro j hj
    rcases Nat.lt_or_ge j n with h1 | h1
    · rw [e'1 j h1.le, w'1 j h1]
      exact h.hw j h1
    · obtain rfl : j = n := by omega
      rw [e'1 j le_rfl, w'2]
      exact hw₀
  · intro j hj
    rcases Nat.lt_or_ge j n with h1 | h1
    · have h2 := h.mono n le_rfl (j + 1) h1
      have h3 := h.he j h1
      have h4 := h.hw j h1
      rw [e'1 j h1.le, w'1 j h1, f'1 _ (by omega), f'1 _ (by omega)]
      exact h.hp1 j h1
    · obtain rfl : j = n := by omega
      rw [e'1 j le_rfl, w'2, f'1 _ hw₀, f'2 1 le_rfl, hw₀']
  · intro j hj k hk1 hk2
    rcases Nat.lt_or_ge j n with h1 | h1
    · have h2 := h.mono n le_rfl (j + 1) h1
      have h3 := h.he j h1
      rw [e'1 j h1.le, e'1 (j + 1) h1] at hk2
      rw [e'1 j h1.le, f'1 _ (by omega), f'1 _ (by omega)]
      exact h.hp2 j h1 k hk1 hk2
    · obtain rfl : j = n := by omega
      rw [e'1 j le_rfl, e'2] at hk2
      rw [e'1 j le_rfl, f'2 k (by omega), show e j + k - 1 = e j + (k - 1) by omega,
        f'2 _ (by omega)]
      exact hg2 k hk1 (by omega)

omit [Fintype S] [DecidableEq S] in
private lemma cov_dep_iter (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1) (x : S)
    (j : ℕ)
    (h : par^[j] x ≠ t) : dep x = dep (par^[j] x) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have h1 : par^[j] x ≠ t := fun h1 => h (by rw [h1, ht])
    have := hdep _ h1
    have := ih h1
    omega

omit [Fintype S] in
/-- One stage: the vertices of `U \ U'` are added, the vertical paths of the vertices of `F` being
used as blocks. -/
private lemma cov_chunk (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1)
    {U : Finset S}
    (hU : ∀ x ∈ U, par x ∈ U) {κ : ℕ} (hκ : 0 < κ) (c : ℕ) : ∀ U' ⊆ U, t ∈ U' →
    (U \ U').card = c → ∀ F : Finset S, (∀ q ∈ F, ∀ j < κ, par^[j] q ∈ U \ U') →
    (∀ q ∈ F, ∀ q' ∈ F, ∀ i < κ, ∀ j < κ, par^[i] q = par^[j] q' → q = q') →
    ∀ (n : ℕ) (e w : ℕ → ℕ) (f : ℕ → S), CovScr t par U' n e w f →
    ∃ (n' : ℕ) (e' w' : ℕ → ℕ) (f' : ℕ → S) (Fl : Finset ℕ), n ≤ n' ∧ CovScr t par U n' e' w' f' ∧
      (∀ j ≤ n, e' j = e j) ∧ (∀ i ≤ e n, f' i = f i) ∧ Fl.card = F.card ∧
      ∀ j ∈ Fl, n ≤ j ∧ j < n' ∧ f' (e' (j + 1)) ∈ F ∧ e' (j + 1) - e' j = κ := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro U' hU' htU' hc F hF hdis n e w f h
  rcases (U \ U').eq_empty_or_nonempty with h0 | h0
  · have hUU : U' = U := subset_antisymm hU' (sdiff_eq_empty_iff_subset.1 h0)
    have hF0 : F = ∅ := by
      by_contra hne
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
      have := hF q hq 0 hκ
      rw [h0] at this
      simp at this
    subst hUU hF0
    exact ⟨n, e, w, f, ∅, le_rfl, h, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp⟩
  obtain ⟨x, hx, hxmin⟩ := exists_min_image _ dep h0
  have hxU := mem_sdiff.1 hx
  have hxt : x ≠ t := fun h => hxU.2 (h ▸ htU')
  have hpx : par x ∈ U' := by
    by_contra hcon
    have := hxmin _ (mem_sdiff.2 ⟨hU x hxU.1, hcon⟩)
    have := hdep x hxt
    omega
  -- the general step
  have key : ∀ (l : ℕ) (g : ℕ → S) (F' : Finset S), 1 ≤ l →
      Set.InjOn g (Icc 1 l : Finset ℕ) → (∀ k, 1 ≤ k → k ≤ l → g k ∈ U \ U') →
      par (g 1) ∈ U' → (∀ k, 1 < k → k ≤ l → par (g k) = g (k - 1)) → F' ⊆ F →
      (∀ q ∈ F', ∀ j < κ, ∀ k, 1 ≤ k → k ≤ l → par^[j] q ≠ g k) →
      F.card ≤ F'.card + 1 → (F'.card < F.card → l = κ ∧ g l ∈ F) →
      ∃ (n' : ℕ) (e' w' : ℕ → ℕ) (f' : ℕ → S) (Fl : Finset ℕ), n ≤ n' ∧
        CovScr t par U n' e' w' f' ∧ (∀ j ≤ n, e' j = e j) ∧ (∀ i ≤ e n, f' i = f i) ∧
        Fl.card = F.card ∧
        ∀ j ∈ Fl, n ≤ j ∧ j < n' ∧ f' (e' (j + 1)) ∈ F ∧ e' (j + 1) - e' j = κ := by
    intro l g F' hl hg hgU hg1 hg2 hF' hF'g hcard hlt
    obtain ⟨e₁, w₁, f₁, h₁, ha₁, hb₁, hc₁, hd₁⟩ := h.extend hl g hg
      (fun k hk hk' => (mem_sdiff.1 (hgU k hk hk')).2) hg1 hg2
    have hsub : U' ∪ (Icc 1 l).image g ⊆ U := union_subset hU' fun y hy => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      rw [mem_Icc] at hk
      exact (mem_sdiff.1 (hgU k hk.1 hk.2)).1
    have hlt' : (U \ (U' ∪ (Icc 1 l).image g)).card < c := by
      rw [← hc]
      refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl subset_union_left, fun hcon => ?_⟩
      exact (mem_sdiff.1 (hcon (hgU 1 le_rfl hl))).2
        (mem_union_right _ (mem_image_of_mem _ (mem_Icc.2 ⟨le_rfl, hl⟩)))
    obtain ⟨n', e', w', f', Fl, hn', h', ha', hb', hcF, hFl⟩ := ih _ hlt' _ hsub
      (mem_union_left _ htU') rfl F' (fun q hq j hj => by
        have := mem_sdiff.1 (hF q (hF' hq) j hj)
        refine mem_sdiff.2 ⟨this.1, fun hcon => ?_⟩
        rcases mem_union.1 hcon with h1 | h1
        · exact this.2 h1
        · obtain ⟨k, hk, hk'⟩ := mem_image.1 h1
          rw [mem_Icc] at hk
          exact hF'g q hq j hj k hk.1 hk.2 hk'.symm)
      (fun q hq q' hq' => hdis q (hF' hq) q' (hF' hq')) (n + 1) e₁ w₁ f₁ h₁
    have he1 : ∀ j ≤ n, e' j = e j := fun j hj => (ha' j (by omega)).trans (ha₁ j hj)
    have he2 : e' (n + 1) = e n + l := (ha' _ le_rfl).trans hc₁
    have hf1 : ∀ i ≤ e n, f' i = f i := fun i hi =>
      (hb' i (by omega)).trans (hb₁ i hi)
    by_cases hFF : F'.card < F.card
    · obtain ⟨rfl, hgl⟩ := hlt hFF
      have hnot : n ∉ Fl := fun hn => by have := (hFl n hn).1; omega
      refine ⟨n', e', w', f', insert n Fl, by omega, h', he1, hf1, ?_, fun j hj => ?_⟩
      · rw [card_insert_of_notMem hnot]
        omega
      · rcases mem_insert.1 hj with rfl | hj
        · refine ⟨le_rfl, by omega, ?_, ?_⟩
          · rw [he2, hb' _ (by omega), hd₁]
            exact hgl
          · rw [he2, he1 j le_rfl]
            omega
        · obtain ⟨h1, h2, h3, h4⟩ := hFl j hj
          exact ⟨by omega, h2, hF' h3, h4⟩
    · refine ⟨n', e', w', f', Fl, by omega, h', he1, hf1, ?_, fun j hj => ?_⟩
      · have := card_le_card hF'
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := hFl j hj
        exact ⟨by omega, h2, hF' h3, h4⟩
  by_cases hxF : ∃ q ∈ F, ∃ j < κ, par^[j] q = x
  · obtain ⟨q, hq, j, hj, hjx⟩ := hxF
    have hjκ : j + 1 = κ := by
      by_contra hne
      have := hF q hq (j + 1) (by omega)
      rw [Function.iterate_succ_apply', hjx] at this
      exact (mem_sdiff.1 this).2 hpx
    have hne : ∀ i < κ, par^[i] q ≠ t := fun i hi h =>
      (mem_sdiff.1 (hF q hq i hi)).2 (h ▸ htU')
    refine key κ (fun k => par^[κ - k] q) (F.erase q) hκ ?_ ?_ ?_ ?_ (erase_subset _ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      have h1 := cov_dep_iter ht hdep q (κ - a) (hne _ (by omega))
      have h2 := cov_dep_iter ht hdep q (κ - b) (hne _ (by omega))
      have hab' : par^[κ - a] q = par^[κ - b] q := hab
      rw [hab'] at h1
      omega
    · intro k hk hk'
      exact hF q hq _ (by omega)
    · rw [show κ - 1 = j by omega, hjx]
      exact hpx
    · intro k hk hk'
      rw [show κ - (k - 1) = κ - k + 1 by omega, Function.iterate_succ_apply']
    · intro q' hq' i hi k hk hk' h1
      exact (mem_erase.1 hq').1 (hdis q' (mem_of_mem_erase hq') q hq i hi (κ - k) (by omega) h1)
    · rw [card_erase_of_mem hq]
      omega
    · intro _
      refine ⟨rfl, ?_⟩
      simpa using hq
  · push Not at hxF
    refine key 1 (fun _ => x) F le_rfl ?_ (fun _ _ _ => hx) hpx (fun k hk hk' => by omega)
      subset_rfl (fun q hq j hj k _ _ => hxF q hq j hj) (by omega) (fun h => absurd h (lt_irrefl _))
    intro a ha b hb _
    rw [mem_coe, mem_Icc] at ha hb
    omega

omit [Fintype S] in
/-- The script of a tree cut into chunks `U (i + 1) \ U i`. -/
private lemma cov_script (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1)
    (U F : ℕ → Finset S) (κ : ℕ → ℕ) (hκ : ∀ i, 0 < κ i) (hU0 : U 0 = {t}) (α : ℕ)
    (hUs : ∀ i < α, U i ⊆ U (i + 1)) (hUc : ∀ i < α, ∀ x ∈ U (i + 1), par x ∈ U (i + 1))
    (hF : ∀ i < α, ∀ q ∈ F i, ∀ j < κ i, par^[j] q ∈ U (i + 1) \ U i)
    (hdis : ∀ i < α, ∀ q ∈ F i, ∀ q' ∈ F i, ∀ a < κ i, ∀ b < κ i, par^[a] q = par^[b] q' →
      q = q') :
    ∃ (n : ℕ) (e w : ℕ → ℕ) (f : ℕ → S) (ν : ℕ → ℕ) (Fl : ℕ → Finset ℕ),
      CovScr t par (U α) n e w f ∧ ν 0 = 0 ∧ ν α = n ∧ (∀ i < α, ν i ≤ ν (i + 1)) ∧
      ∀ i < α, (Fl i).card = (F i).card ∧ ∀ j ∈ Fl i, ν i ≤ j ∧ j < ν (i + 1) ∧
        f (e (j + 1)) ∈ F i ∧ e (j + 1) - e j = κ i := by
  induction α with
  | zero =>
    refine ⟨0, fun _ => 0, fun _ => 0, fun _ => t, fun _ => 0, fun _ => ∅, ?_, rfl, rfl, by simp,
      by simp⟩
    rw [hU0]
    constructor <;> simp
  | succ α ih =>
    obtain ⟨n, e, w, f, ν, Fl, h, hν0, hνα, hν, hFl⟩ := ih (fun i hi => hUs i (by omega))
      (fun i hi => hUc i (by omega)) (fun i hi => hF i (by omega)) (fun i hi => hdis i (by omega))
    have htU : t ∈ U α := by
      rw [← h.im]
      exact mem_image.2 ⟨0, by simp, h.f0⟩
    obtain ⟨n', e', w', f', Fl', hn, h', he', hf', hc', hFl'⟩ := cov_chunk ht hdep
      (hUc α (by omega)) (hκ α) _ (U α) (hUs α (by omega)) htU rfl (F α) (hF α (by omega))
      (hdis α (by omega)) n e w f h
    have hνle : ∀ j ≤ α, ∀ i ≤ j, ν i ≤ ν j := by
      intro j
      induction j with
      | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
      | succ j ih =>
        intro hj i hi
        rcases Nat.lt_or_ge j i with h2 | h2
        · rw [show i = j + 1 by omega]
        · exact (ih (by omega) i h2).trans (hν j (by omega))
    refine ⟨n', e', w', f', Function.update ν (α + 1) n', Function.update Fl α Fl', h', ?_, ?_, ?_,
      ?_⟩
    · rw [Function.update_of_ne (by omega), hν0]
    · rw [Function.update_self]
    · intro i hi
      rcases Nat.lt_or_ge i α with h1 | h1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hν i h1
      · obtain rfl : i = α := by omega
        rw [Function.update_self, Function.update_of_ne (by omega), hνα]
        exact hn
    · intro i hi
      rcases Nat.lt_or_ge i α with h1 | h1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        refine ⟨(hFl i h1).1, fun j hj => ?_⟩
        obtain ⟨h2, h3, h4, h5⟩ := (hFl i h1).2 j hj
        have h6 : j + 1 ≤ n := by
          have := hνle α le_rfl (i + 1) h1
          omega
        rw [he' _ h6, he' _ (by omega), hf' _ (h.mono n le_rfl _ h6)]
        exact ⟨h2, h3, h4, h5⟩
      · obtain rfl : i = α := by omega
        rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega), hνα]
        exact ⟨hc', hFl'⟩

end
end CoverTreeAPart

/-! ### Flagged vertices in several stages -/

section CoverTreeBPart
open Finset

section
variable {S : Type} [Fintype S] [DecidableEq S] {t : S} {par : S → S} {dep : S → ℕ} {Δ : ℕ}

/-- The vertices at most `j` steps below `y`. -/
private noncomputable def covBall (par : S → S) (j : ℕ) (y : S) : Finset S := by
  classical exact univ.filter fun x => ∃ i ≤ j, par^[i] x = y

private lemma mem_covBall {j : ℕ} {x y : S} : x ∈ covBall par j y ↔ ∃ i ≤ j, par^[i] x = y := by
  simp [covBall]

/-- The vertices below `y`. -/
private noncomputable def covDesc (par : S → S) (y : S) : Finset S := by
  classical exact univ.filter fun x => ∃ i, par^[i] x = y

omit [DecidableEq S] in
private lemma mem_covDesc {x y : S} : x ∈ covDesc par y ↔ ∃ i, par^[i] x = y := by
  simp [covDesc]

private lemma covBall_card (ht : par t = t)
    (hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ) (j : ℕ) :
    ∀ y, (covBall par j y).card ≤ (Δ + 1) ^ j := by
  induction j with
  | zero =>
    intro y
    rw [pow_zero]
    refine (card_le_card (t := {y}) fun x hx => ?_).trans (card_singleton y).le
    obtain ⟨i, hi, h⟩ := mem_covBall.1 hx
    rw [Nat.le_zero.1 hi] at h
    exact mem_singleton.2 h
  | succ j ih =>
    intro y
    have h1 : covBall par (j + 1) y ⊆ covBall par j y ∪
        (univ.filter fun c => c ≠ t ∧ par c = y).biUnion fun c => covBall par j c := by
      intro x hx
      obtain ⟨i, hi, h⟩ := mem_covBall.1 hx
      rcases Nat.lt_or_ge j i with h2 | h2
      · obtain rfl : i = j + 1 := by omega
        rw [Function.iterate_succ_apply'] at h
        by_cases hc : par^[j] x = t
        · refine mem_union_left _ (mem_covBall.2 ⟨j, le_rfl, ?_⟩)
          rw [hc, ← h, hc, ht]
        · exact mem_union_right _ (mem_biUnion.2 ⟨par^[j] x, by simp [hc, h],
            mem_covBall.2 ⟨j, le_rfl, rfl⟩⟩)
      · exact mem_union_left _ (mem_covBall.2 ⟨i, h2, h⟩)
    calc (covBall par (j + 1) y).card
        ≤ (covBall par j y).card + ((univ.filter fun c => c ≠ t ∧ par c = y).biUnion
            fun c => covBall par j c).card := (card_le_card h1).trans (card_union_le _ _)
      _ ≤ (Δ + 1) ^ j + Δ * (Δ + 1) ^ j :=
          add_le_add (ih y) ((card_biUnion_le_card_mul _ _ _ fun c _ => ih c).trans
            (Nat.mul_le_mul_right _ (hdeg y)))
      _ = (Δ + 1) ^ (j + 1) := by ring

/-- Greedy choice of vertices with disjoint vertical paths inside `C`. -/
private lemma cov_greedy (ht : par t = t)
    (hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ) {κ : ℕ} (hκ : 0 < κ)
    (C R : Finset S) (top : S)
    (hR : ∀ x ∈ R, (∀ j < κ, par^[j] x ∈ C) ∨ x ∈ covBall par κ top) :
    ∃ F ⊆ R, (∀ q ∈ F, ∀ j < κ, par^[j] q ∈ C) ∧
      (∀ q ∈ F, ∀ q' ∈ F, ∀ a < κ, ∀ b < κ, par^[a] q = par^[b] q' → q = q') ∧
      R.card ≤ (Δ + 1) ^ κ * (1 + κ * F.card) := by
  classical
  let P : Finset S → Prop := fun F => (∀ q ∈ F, ∀ j < κ, par^[j] q ∈ C) ∧
    ∀ q ∈ F, ∀ q' ∈ F, ∀ a < κ, ∀ b < κ, par^[a] q = par^[b] q' → q = q'
  obtain ⟨F, hF, hmax⟩ := exists_max_image (R.powerset.filter P) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [P]⟩⟩
  obtain ⟨hFR, hF1, hF2⟩ := mem_filter.1 hF
  rw [mem_powerset] at hFR
  refine ⟨F, hFR, hF1, hF2, ?_⟩
  have hsub : R ⊆ covBall par κ top ∪
      F.biUnion fun q => (range κ).biUnion fun j => covBall par κ (par^[j] q) := by
    intro x hx
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hxC := (hR x hx).resolve_right hcon.1
    have hno : ∀ q ∈ F, ∀ a < κ, ∀ b < κ, par^[a] x ≠ par^[b] q := fun q hq a ha b hb h =>
      hcon.2 (mem_biUnion.2 ⟨q, hq, mem_biUnion.2 ⟨b, mem_range.2 hb,
        mem_covBall.2 ⟨a, ha.le, h⟩⟩⟩)
    have hxF : x ∉ F := fun h => hno x h 0 hκ 0 hκ rfl
    have := hmax (insert x F) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hFR), ?_, ?_⟩)
    · rw [card_insert_of_notMem hxF] at this
      omega
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact hxC
      · exact hF1 q hq
    · intro q hq q' hq' a ha b hb h
      rcases mem_insert.1 hq with h1 | h1 <;> rcases mem_insert.1 hq' with h2 | h2
      · rw [h1, h2]
      · subst h1
        exact absurd h (hno q' h2 a ha b hb)
      · subst h2
        exact absurd h.symm (hno q h1 b hb a ha)
      · exact hF2 q h1 q' h2 a ha b hb h
  have hb := covBall_card (Δ := Δ) ht hdeg κ
  calc R.card ≤ (Δ + 1) ^ κ + F.card * (κ * (Δ + 1) ^ κ) := by
        refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add (hb _) ?_))
        refine card_biUnion_le_card_mul _ _ _ fun q _ => ?_
        refine (card_biUnion_le_card_mul _ _ _ fun j _ => hb _).trans ?_
        rw [card_range]
    _ = _ := by ring

omit [Fintype S] [DecidableEq S] in
private lemma cov_iter_t (ht : par t = t) (i : ℕ) : par^[i] t = t := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, ht]

omit [Fintype S] [DecidableEq S] in
private lemma cov_reach (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1) (x : S) :
    ∃ i, par^[i] x = t := by
  by_contra hcon
  push Not at hcon
  have := cov_dep_iter ht hdep x (dep x + 1) (hcon _)
  omega

/-- Cutting off a branch with about `q` elements of `Q`. -/
private lemma cov_cut (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1)
    (hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ) (Q W : Finset S)
    (hW : ∀ x ∈ W, par x ∈ W) (htW : t ∈ W) {q : ℕ} (hq : 1 + (Δ + 1) * q < (Q ∩ W).card) :
    ∃ W' ⊆ W, t ∈ W' ∧ (∀ x ∈ W', par x ∈ W') ∧ ∃ top, (∀ κ, ∀ x ∈ W \ W',
      (∀ j < κ, par^[j] x ∈ W \ W') ∨ x ∈ covBall par κ top) ∧ q ≤ (Q ∩ (W \ W')).card ∧
      (Q ∩ W).card ≤ (Q ∩ W').card + (1 + (Δ + 1) * q) := by
  classical
  have hdt : covDesc par t = univ := by
    ext x
    simp only [mem_univ, iff_true]
    exact mem_covDesc.2 (cov_reach ht hdep x)
  obtain ⟨y, hy, hmax⟩ := exists_max_image
    (univ.filter fun y => q ≤ (Q ∩ W ∩ covDesc par y).card) dep
    ⟨t, mem_filter.2 ⟨mem_univ _, by rw [hdt, inter_univ]; nlinarith⟩⟩
  have hy' := (mem_filter.1 hy).2
  have hup : (Q ∩ W ∩ covDesc par y).card ≤ 1 + (Δ + 1) * q := by
    have h1 : Q ∩ W ∩ covDesc par y ⊆ {y} ∪ (univ.filter fun c => c ≠ t ∧ par c = y).biUnion
        fun c => Q ∩ W ∩ covDesc par c := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      have hex := mem_covDesc.1 hx2
      have h2 := Nat.find_spec hex
      have h3 := fun i => Nat.find_min (H := hex) (m := i)
      set i := Nat.find hex
      rcases i with _ | i
      · exact mem_union_left _ (mem_singleton.2 h2)
      · rw [Function.iterate_succ_apply'] at h2
        refine mem_union_right _ (mem_biUnion.2 ⟨par^[i] x, ?_, mem_inter.2 ⟨hx1,
          mem_covDesc.2 ⟨i, rfl⟩⟩⟩)
        refine mem_filter.2 ⟨mem_univ _, fun h4 => ?_, h2⟩
        refine h3 i (by omega) ?_
        rw [h4, ← h2, h4, ht]
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    refine Nat.add_le_add_left ((card_biUnion_le_card_mul _ _ q fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ ((hdeg y).trans (Nat.le_succ _)))) 1
    by_contra hcon
    obtain ⟨-, hc1, hc2⟩ := mem_filter.1 hc
    have := hmax c (mem_filter.2 ⟨mem_univ _, (not_le.1 hcon).le⟩)
    have := hdep c hc1
    rw [hc2] at this
    omega
  have hyt : y ≠ t := by
    rintro rfl
    rw [hdt, inter_univ] at hup
    omega
  have hC : W \ (W \ covDesc par y) = W ∩ covDesc par y := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hit : ∀ x ∈ W, ∀ j, par^[j] x ∈ W := by
    intro x hx j
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact hW _ ih
  refine ⟨W \ covDesc par y, sdiff_subset, mem_sdiff.2 ⟨htW, fun h => ?_⟩, fun x hx => ?_, y,
    fun κ x hx => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_covDesc.1 h
    rw [cov_iter_t ht] at hi
    exact hyt hi.symm
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    refine mem_sdiff.2 ⟨hW x h1, fun h => h2 ?_⟩
    obtain ⟨i, hi⟩ := mem_covDesc.1 h
    exact mem_covDesc.2 ⟨i + 1, hi⟩
  · rw [hC] at hx ⊢
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨i, hi⟩ := mem_covDesc.1 h2
    by_cases hiκ : i < κ
    · exact Or.inr (mem_covBall.2 ⟨i, hiκ.le, hi⟩)
    · refine Or.inl fun j hj => mem_inter.2 ⟨hit x h1 j, mem_covDesc.2 ⟨i - j, ?_⟩⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hi]
  · rw [hC, ← inter_assoc]
    exact hy'
  · have : Q ∩ W ⊆ (Q ∩ (W \ covDesc par y)) ∪ (Q ∩ W ∩ covDesc par y) := by
      intro x
      simp only [mem_sdiff, mem_inter, mem_union]
      tauto
    have := (card_le_card this).trans (card_union_le _ _)
    omega

/-- All chunks and flagged vertices: stage `i` has at least `T i` flagged vertices with vertical
paths of `κ i` vertices. -/
private lemma cov_chunks (ht : par t = t) (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1)
    (hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ) (Q : Finset S) (κ T : ℕ → ℕ)
    (hκ : ∀ i, 0 < κ i) (α : ℕ) : ∀ W : Finset S, (∀ x ∈ W, par x ∈ W) → t ∈ W →
    1 + (Δ + 1) ^ κ 0 * (1 + κ 0 * T 0) + ∑ i ∈ range α,
      (1 + (Δ + 1) * ((Δ + 1) ^ κ (i + 1) * (1 + κ (i + 1) * T (i + 1)))) ≤ (Q ∩ W).card →
    ∃ U F : ℕ → Finset S, U 0 = {t} ∧ U (α + 1) = W ∧ (∀ i < α + 1, U i ⊆ U (i + 1)) ∧
      (∀ i < α + 1, ∀ x ∈ U (i + 1), par x ∈ U (i + 1)) ∧ (∀ i < α + 1, F i ⊆ Q) ∧
      (∀ i < α + 1, ∀ q ∈ F i, ∀ j < κ i, par^[j] q ∈ U (i + 1) \ U i) ∧
      (∀ i < α + 1, ∀ q ∈ F i, ∀ q' ∈ F i, ∀ a < κ i, ∀ b < κ i, par^[a] q = par^[b] q' →
        q = q') ∧ ∀ i < α + 1, T i ≤ (F i).card := by
  classical
  have fin : ∀ i f, (Δ + 1) ^ κ i * (1 + κ i * T i) ≤ (Δ + 1) ^ κ i * (1 + κ i * f) → T i ≤ f := by
    intro i f h
    have h1 := Nat.le_of_mul_le_mul_left h (by positivity)
    exact Nat.le_of_mul_le_mul_left (by omega) (hκ i)
  induction α with
  | zero =>
    intro W hW htW hcard
    have hit : ∀ x ∈ W, ∀ j, par^[j] x ∈ W := by
      intro x hx j
      induction j with
      | zero => exact hx
      | succ j ih => rw [Function.iterate_succ_apply']; exact hW _ ih
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := cov_greedy (Δ := Δ) ht hdeg (hκ 0) (W \ {t}) (Q ∩ (W \ {t})) t
      (fun x hx => by
        by_cases h : ∃ j < κ 0, par^[j] x = t
        · obtain ⟨j, hj, h⟩ := h
          exact Or.inr (mem_covBall.2 ⟨j, hj.le, h⟩)
        · push Not at h
          exact Or.inl fun j hj => mem_sdiff.2 ⟨hit x (mem_sdiff.1 (mem_inter.1 hx).2).1 j,
            by simpa using h j hj⟩)
    have hQ : (Q ∩ W).card ≤ (Q ∩ (W \ {t})).card + 1 := by
      have h1 : Q ∩ W ⊆ (Q ∩ (W \ {t})) ∪ {t} := by
        intro x
        simp only [mem_sdiff, mem_inter, mem_union, mem_singleton]
        tauto
      exact (card_le_card h1).trans ((card_union_le _ _).trans (by simp))
    refine ⟨fun i => if i = 0 then {t} else W, fun _ => F, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro i hi <;> obtain rfl : i = 0 := by omega
    · simpa using htW
    · exact hW
    · exact hF1.trans inter_subset_left
    · exact hF2
    · exact hF3
    · refine fin 0 _ (le_trans ?_ hF4)
      rw [range_zero, sum_empty] at hcard
      omega
  | succ α ih =>
    intro W hW htW hcard
    rw [sum_range_succ] at hcard
    set q := (Δ + 1) ^ κ (α + 1) * (1 + κ (α + 1) * T (α + 1)) with hq
    obtain ⟨W', hW', htW', hcl, top, htop, hq1, hq2⟩ := cov_cut (Δ := Δ) ht hdep hdeg Q W hW htW
      (q := q) (by
        have : 0 < (Δ + 1) ^ κ 0 * (1 + κ 0 * T 0) := by positivity
        omega)
    obtain ⟨U, F, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih W' hcl htW' (by omega)
    obtain ⟨F', hF1, hF2, hF3, hF4⟩ := cov_greedy (Δ := Δ) ht hdeg (hκ (α + 1)) (W \ W')
      (Q ∩ (W \ W')) top (fun x hx => htop _ x (mem_inter.1 hx).2)
    have e1 : ∀ i < α + 2, Function.update U (α + 2) W i = U i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have e2 : ∀ i < α + 1, Function.update F (α + 1) F' i = F i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have e3 : Function.update U (α + 2) W (α + 2) = W := Function.update_self _ _ _
    have e4 : Function.update F (α + 1) F' (α + 1) = F' := Function.update_self _ _ _
    refine ⟨Function.update U (α + 2) W, Function.update F (α + 1) F', (e1 0 (by omega)).trans h1,
      e3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i hi <;>
      rcases Nat.lt_or_ge i (α + 1) with h | h
    · rw [e1 i (by omega), e1 (i + 1) (by omega)]
      exact h3 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e1 (α + 1) (by omega), e3, h2]
      exact hW'
    · rw [e1 (i + 1) (by omega)]
      exact h4 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e3]
      exact hW
    · rw [e2 i h]
      exact h5 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e4]
      exact hF1.trans inter_subset_left
    · rw [e1 i (by omega), e1 (i + 1) (by omega), e2 i h]
      exact h6 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e1 (α + 1) (by omega), e3, e4, h2]
      exact hF2
    · rw [e2 i h]
      exact h7 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e4]
      exact hF3
    · rw [e2 i h]
      exact h8 i h
    · obtain rfl : i = α + 1 := by omega
      rw [e4]
      exact fin _ _ (hq1.trans hF4)

end
end CoverTreeBPart

/-! ### Estimates for the stages -/

section CoverTreeCPart
open Finset Filter

private lemma cov_pow_aux {c D k : ℕ} (hD : c ^ 8 ≤ D) (hk : 64 ≤ k) :
    (c ^ 4) ^ k * D ^ 32 ≤ D ^ k := by
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · subst h0
    simp
  refine (Nat.pow_le_pow_iff_left (n := 2) two_ne_zero).1 ?_
  calc ((c ^ 4) ^ k * D ^ 32) ^ 2 = (c ^ 8) ^ k * D ^ 64 := by ring
    _ ≤ D ^ k * D ^ k := Nat.mul_le_mul (Nat.pow_le_pow_left hD k) (Nat.pow_le_pow_right h0 hk)
    _ = (D ^ k) ^ 2 := by ring

/-- The analytic input. -/
private lemma cov_ev (a : ℝ) (c : ℕ) : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 1 ≤ n ∧
    (c : ℝ) ≤ Real.log n ^ (1 / 4 : ℝ) ∧
    a * (1 + Real.log n) * (1 + n / Real.log n ^ 8 + √n) * Real.log n ^ 3 ≤ n := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hL.eventually_ge_atTop 1
  have h2 := hL.eventually_ge_atTop (6 * |a|)
  have h3 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hL).eventually_ge_atTop
    (c : ℝ)
  have h4 : ∀ᶠ n : ℕ in atTop, ‖Real.log n ^ 16‖ ≤ 1 * ‖(n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 16)).def (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
  refine ⟨h1, h5, h3, ?_⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h5
  set L := Real.log n
  have hL0 : (0 : ℝ) < L := by linarith
  have h6 : L ^ 8 ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    simpa [abs_of_nonneg hL0.le] using h4
  have h7 : √n ≤ n / L ^ 8 := by
    rw [le_div_iff₀ (by positivity)]
    calc √n * L ^ 8 ≤ √n * √n := by gcongr
      _ = n := Real.mul_self_sqrt (by positivity)
  have h8 : 1 ≤ √n := Real.one_le_sqrt.2 hn
  calc a * (1 + L) * (1 + n / L ^ 8 + √n) * L ^ 3
      ≤ |a| * (L + L) * (n / L ^ 8 + n / L ^ 8 + n / L ^ 8) * L ^ 3 := by
        gcongr
        · exact le_abs_self a
        · exact h8.trans h7
    _ = 6 * |a| * (n / L ^ 4) := by field_simp; ring
    _ ≤ L ^ 4 * (n / L ^ 4) := by
        gcongr
        exact h2.trans (le_self_pow₀ h1 (by norm_num))
    _ = n := by field_simp

private lemma cov_arith {u v L E x q a s f : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (ha : a = 2 * (4 * u + 8 * v)) (hx : 2 * x ≤ q) (hr : a * (1 + L) * E ≤ q)
    (hf : f ≤ x + 3 * (u * E)) (hs : s ≤ (2 * L + 1) * (4 * v * E)) : f + s ≤ q := by
  have h2 : 0 ≤ u * E := by positivity
  have h3 : 0 ≤ u * E * L := by positivity
  have h4 : 0 ≤ v * E := by positivity
  have h5 : a * (1 + L) * E = 8 * (u * E) + 8 * (u * E * L) + 16 * (v * E) + 16 * (v * E * L) := by
    rw [ha]
    ring
  have h6 : (2 * L + 1) * (4 * v * E) = 8 * (v * E * L) + 4 * (v * E) := by ring
  linarith

private lemma cov_num (Δ : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m D x q : ℕ, 0 < m → m ≤ n →
    Real.log n ^ (1 / 4 : ℝ) ≤ D → (n : ℝ) ≤ q * Real.log n ^ 3 → K * x ≤ q →
    ∃ (α : ℕ) (k M : ℕ → ℕ), M 0 = x ∧ M (α + 1) ≤ 1 ∧ (∀ i, m ≤ M (i + 1) * D ^ k i) ∧
      (∀ i, M (i + 1) * D ^ k i ≤ m + D * m) ∧ 2 ≤ D ∧
      1 + (Δ + 1) ^ (2 * k 0 + 2) * (1 + (2 * k 0 + 2) * (M 0 + M 1)) + ∑ i ∈ range α,
        (1 + (Δ + 1) * ((Δ + 1) ^ (2 * k (i + 1) + 2) *
          (1 + (2 * k (i + 1) + 2) * (M (i + 1) + M (i + 2))))) ≤ q := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 * (Δ + 1) := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by omega
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = (Δ + 1) ^ 130 * 130 := ⟨_, rfl⟩
  have hC₁0 : 1 ≤ C₁ := hC₁ ▸ Nat.mul_pos (by positivity) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (4 * (C₁ * c ^ 4) + 8 * c ^ 7) := ⟨_, rfl⟩
  refine ⟨2 * C₁, by omega, ?_⟩
  filter_upwards [cov_ev a (c ^ 8)] with n hn m D x q hm hmn hD hq hx
  obtain ⟨hL1, hn1, hcD, hmain⟩ := hn
  set L := Real.log n with hL
  have hcD' : c ^ 8 ≤ D := by exact_mod_cast hcD.trans hD
  have hD2 : 2 ≤ D := hc2.trans ((Nat.le_self_pow (by norm_num) c).trans hcD')
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq : 1 ≤ √n := Real.one_le_sqrt.2 hn0
  have hD32 : L ^ 8 ≤ (D : ℝ) ^ 32 := by
    calc L ^ 8 = (L ^ (1 / 4 : ℝ)) ^ 32 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (D : ℝ) ^ 32 := by gcongr
  have hex : ∃ j, m ≤ D ^ j := ⟨m, (Nat.lt_pow_self (by omega)).le⟩
  obtain ⟨b, hb, hbmin⟩ : ∃ b, m ≤ D ^ b ∧ ∀ j < b, D ^ j < m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj)⟩
  -- the bounds that come from the choice of `b`
  have hbD : D ^ b ≤ D * m := by
    rcases b with _ | b
    · rw [pow_zero]
      exact Nat.mul_pos (by omega) hm
    · rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (hbmin b (by omega)).le
  have hbL : (b : ℝ) ≤ 2 * L + 1 := by
    rcases b with _ | b
    · push_cast
      linarith
    · have h1 : ((2 : ℕ) ^ b : ℕ) ≤ n :=
        (Nat.pow_le_pow_left hD2 b).trans ((hbmin b (by omega)).le.trans hmn)
      have h2 : ((2 : ℝ)) ^ b ≤ n := by exact_mod_cast h1
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      have h5 : (b : ℝ) * (1 / 2) ≤ b * Real.log 2 := by gcongr; norm_num at h4 ⊢; linarith
      push_cast
      linarith
  have hbc : (((c ^ 4) ^ b : ℕ) : ℝ) ≤ c ^ 4 * √n := by
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    rcases b with _ | b
    · have : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ hc1
      rw [pow_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le this hsq
    · have h1 : ((c ^ 4) ^ b) ^ 2 ≤ n := by
        calc ((c ^ 4) ^ b) ^ 2 = (c ^ 8) ^ b := by ring
          _ ≤ D ^ b := Nat.pow_le_pow_left hcD' b
          _ ≤ n := (hbmin b (by omega)).le.trans hmn
      have h2 : (((c ^ 4) ^ b : ℕ) : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast h1)
      rw [pow_succ, Nat.cast_mul, mul_comm, Nat.cast_pow c 4]
      gcongr
  let k : ℕ → ℕ := fun i => min (64 * 2 ^ i) b
  let M : ℕ → ℕ := fun i => if i = 0 then x else (m - 1) / D ^ k (i - 1) + 1
  have hM0 : M 0 = x := rfl
  have hM1 : ∀ i, M (i + 1) = (m - 1) / D ^ k i + 1 := fun i => rfl
  have hDpos : ∀ j, 0 < D ^ j := fun j => Nat.pow_pos (by omega)
  have hkb : ∀ i, k i ≤ b := fun i => min_le_right _ _
  have hMb : ∀ i, k i = b → M (i + 1) = 1 := fun i hi => by
    have := hDpos b
    rw [hM1, hi, Nat.div_eq_of_lt (by omega)]
  have hk64 : ∀ i, k i = b ∨ 64 ≤ k i := fun i => by
    rcases min_choice (64 * 2 ^ i) b with h | h
    · refine Or.inr ?_
      change 64 ≤ min (64 * 2 ^ i) b
      rw [h]
      have := Nat.one_le_two_pow (n := i)
      omega
    · exact Or.inl h
  have hk2 : ∀ i, k (i + 1) ≤ 2 * k i := fun i => by
    change min (64 * 2 ^ (i + 1)) b ≤ 2 * min (64 * 2 ^ i) b
    rw [pow_succ]
    omega
  -- the main estimate
  have main : ∀ i, (((c ^ 4) ^ k i * M (i + 1) : ℕ) : ℝ) ≤ n / L ^ 8 + c ^ 4 * √n := by
    intro i
    have h0 : (0 : ℝ) ≤ n / L ^ 8 := by positivity
    rcases hk64 i with h | h
    · rw [hMb i h, h, mul_one]
      linarith
    · have h1 : (((c ^ 4) ^ k i : ℕ) : ℝ) ≤ c ^ 4 * √n := by
        refine le_trans ?_ hbc
        exact_mod_cast Nat.pow_le_pow_right (by positivity) (hkb i)
      have h2 : (c ^ 4) ^ k i * ((m - 1) / D ^ k i) * D ^ 32 ≤ n := by
        calc (c ^ 4) ^ k i * ((m - 1) / D ^ k i) * D ^ 32
            = (c ^ 4) ^ k i * D ^ 32 * ((m - 1) / D ^ k i) := by ring
          _ ≤ D ^ k i * ((m - 1) / D ^ k i) := Nat.mul_le_mul_right _ (cov_pow_aux hcD' h)
          _ ≤ m - 1 := Nat.mul_div_le _ _
          _ ≤ n := by omega
      have h3 : (((c ^ 4) ^ k i * ((m - 1) / D ^ k i) : ℕ) : ℝ) ≤ n / L ^ 8 := by
        rw [le_div_iff₀ (by positivity)]
        calc _ ≤ (((c ^ 4) ^ k i * ((m - 1) / D ^ k i) : ℕ) : ℝ) * (D : ℝ) ^ 32 := by gcongr
          _ ≤ n := by exact_mod_cast h2
      rw [hM1, mul_add, mul_one, Nat.cast_add]
      linarith
  have hMpos : ∀ i, 1 ≤ M (i + 1) := fun i => Nat.le_add_left 1 _
  have hManti : ∀ i, M (i + 2) ≤ M (i + 1) := fun i => by
    rw [hM1, hM1]
    refine Nat.add_le_add_right (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) ?_)
      (hDpos _)) 1
    change min (64 * 2 ^ i) b ≤ min (64 * 2 ^ (i + 1)) b
    rw [pow_succ]
    omega
  have hterm : ∀ i, 1 + (Δ + 1) * ((Δ + 1) ^ (2 * k (i + 1) + 2) *
      (1 + (2 * k (i + 1) + 2) * (M (i + 1) + M (i + 2)))) ≤
      1 + 3 * c ^ 3 * ((c ^ 4) ^ k i * M (i + 1)) := by
    intro i
    set κ := 2 * k (i + 1) + 2 with hκ
    have h1 : 1 + κ * (M (i + 1) + M (i + 2)) ≤ 3 * (2 ^ κ * M (i + 1)) := by
      have h2 := hMpos i
      have h3 := hManti i
      have h4 : κ < 2 ^ κ := Nat.lt_two_pow_self
      calc 1 + κ * (M (i + 1) + M (i + 2)) ≤ κ * M (i + 1) + κ * (M (i + 1) + M (i + 1)) := by
            refine Nat.add_le_add (Nat.mul_pos (by omega) h2) (Nat.mul_le_mul_left _ ?_)
            omega
        _ = 3 * (κ * M (i + 1)) := by ring
        _ ≤ _ := by gcongr
    refine Nat.add_le_add_left ?_ 1
    calc (Δ + 1) * ((Δ + 1) ^ κ * (1 + κ * (M (i + 1) + M (i + 2))))
        ≤ c * ((Δ + 1) ^ κ * (3 * (2 ^ κ * M (i + 1)))) := by gcongr; omega
      _ = 3 * c * c ^ κ * M (i + 1) := by rw [hc, mul_pow]; ring
      _ ≤ 3 * c * c ^ (4 * k i + 2) * M (i + 1) := by
          have := hk2 i
          gcongr
          · omega
      _ = _ := by ring
  have hfirst : 1 + (Δ + 1) ^ (2 * k 0 + 2) * (1 + (2 * k 0 + 2) * (M 0 + M 1)) ≤
      C₁ * x + 3 * C₁ * M 1 := by
    have h1 : 2 * k 0 + 2 ≤ 130 := by
      have : k 0 ≤ 64 * 2 ^ 0 := min_le_left _ _
      omega
    have h2 := hMpos 0
    rw [zero_add] at h2
    calc 1 + (Δ + 1) ^ (2 * k 0 + 2) * (1 + (2 * k 0 + 2) * (M 0 + M 1))
        ≤ C₁ * M 1 + (Δ + 1) ^ 130 * (130 * M 1 + 130 * (x + M 1)) := by
          rw [hM0]
          refine Nat.add_le_add (Nat.mul_pos hC₁0 h2) ?_
          gcongr
          · omega
      _ = _ := by rw [hC₁]; ring
  clear hC₁ hc
  refine ⟨b, k, M, hM0, ?_, fun i => ?_, fun i => ?_, hD2, ?_⟩
  · refine (hMb b (min_eq_right ?_)).le
    have : b < 2 ^ b := Nat.lt_two_pow_self
    omega
  · rw [hM1, mul_comm]
    have := Nat.lt_mul_div_succ (m - 1) (hDpos (k i))
    omega
  · rw [hM1, add_mul, one_mul]
    have h1 := Nat.div_mul_le_self (m - 1) (D ^ k i)
    have h2 : D ^ k i ≤ D ^ b := Nat.pow_le_pow_right (by omega) (hkb i)
    omega
  · have hB : (0 : ℝ) ≤ n / L ^ 8 := by positivity
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast one_le_two.trans hc2
    have hc4 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ hc1
    have hC₁r : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁0
    set E : ℝ := 1 + n / L ^ 8 + √n with hE
    have hE1 : 1 ≤ E := by
      have := Real.sqrt_nonneg (n : ℝ)
      linarith
    have mainE : ∀ i, (((c ^ 4) ^ k i * M (i + 1) : ℕ) : ℝ) ≤ c ^ 4 * E := fun i => by
      refine (main i).trans ?_
      rw [hE]
      nlinarith
    have hM1E : ((M 1 : ℕ) : ℝ) ≤ c ^ 4 * E := by
      refine le_trans ?_ (mainE 0)
      exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity)
    have hS : ((∑ i ∈ range b, (1 + (Δ + 1) * ((Δ + 1) ^ (2 * k (i + 1) + 2) *
        (1 + (2 * k (i + 1) + 2) * (M (i + 1) + M (i + 2))))) : ℕ) : ℝ) ≤
        (2 * L + 1) * (4 * c ^ 7 * E) := by
      calc _ ≤ ((∑ i ∈ range b, (1 + 3 * c ^ 3 * ((c ^ 4) ^ k i * M (i + 1))) : ℕ) : ℝ) := by
            exact_mod_cast sum_le_sum fun i _ => hterm i
        _ ≤ ∑ i ∈ range b, (4 * c ^ 7 * E : ℝ) := by
            rw [Nat.cast_sum]
            refine sum_le_sum fun i _ => ?_
            have h1 := mainE i
            have h2 : (1 : ℝ) ≤ c ^ 7 * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hE1
            rw [Nat.cast_add, Nat.cast_mul (3 * c ^ 3)]
            have h3 : ((3 * c ^ 3 : ℕ) : ℝ) * (((c ^ 4) ^ k i * M (i + 1) : ℕ) : ℝ) ≤
                3 * c ^ 3 * (c ^ 4 * E) := by
              push_cast at h1 ⊢
              gcongr
            rw [Nat.cast_one]
            calc _ ≤ c ^ 7 * E + 3 * c ^ 3 * (c ^ 4 * E) := add_le_add h2 h3
              _ = _ := by ring
        _ = b * (4 * c ^ 7 * E) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have hF : ((1 + (Δ + 1) ^ (2 * k 0 + 2) * (1 + (2 * k 0 + 2) * (M 0 + M 1)) : ℕ) : ℝ) ≤
        C₁ * x + 3 * C₁ * (c ^ 4 * E) := by
      calc _ ≤ ((C₁ * x + 3 * C₁ * M 1 : ℕ) : ℝ) := by exact_mod_cast hfirst
        _ ≤ _ := by
          push_cast
          gcongr
    have hx' : (2 * C₁ * x : ℝ) ≤ q := by exact_mod_cast hx
    have hrest : a * (1 + L) * E ≤ q := by
      have h1 : a * (1 + L) * E * L ^ 3 ≤ q * L ^ 3 := hmain.trans hq
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hfin : ((1 + (Δ + 1) ^ (2 * k 0 + 2) * (1 + (2 * k 0 + 2) * (M 0 + M 1)) : ℕ) : ℝ) +
        ((∑ i ∈ range b, (1 + (Δ + 1) * ((Δ + 1) ^ (2 * k (i + 1) + 2) *
        (1 + (2 * k (i + 1) + 2) * (M (i + 1) + M (i + 2))))) : ℕ) : ℝ) ≤ q := by
      refine cov_arith (u := C₁ * c ^ 4) (v := c ^ 7) (x := C₁ * x) (by positivity) (by positivity)
        (by linarith) (by linarith) ha (by rw [← mul_assoc]; exact hx') hrest (hF.trans_eq ?_) hS
      ring
    exact_mod_cast hfin
end CoverTreeCPart

/-! ### Embedding a rooted tree and covering a set -/

section CoverTreePart
open Finset Filter

private lemma cov_lev {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : lev D k ≤ D ^ k := by
  induction k with
  | zero => simp [lev]
  | succ k ih =>
    rw [lev_succ', pow_succ]
    nlinarith

private lemma cov_block {e : ℕ → ℕ} (he0 : e 0 = 0) (n : ℕ) : ∀ i, 1 ≤ i → i ≤ e n →
    ∃ j < n, e j < i ∧ i ≤ e (j + 1) := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    intro i h1 h2
    rcases Nat.lt_or_ge (e n) i with h | h
    · exact ⟨n, by omega, h, h2⟩
    · obtain ⟨j, hj, h3⟩ := ih i h1 h
      exact ⟨j, by omega, h3⟩

private theorem cover_tree (Δ : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (V S : Type) [Fintype V]
    [DecidableEq V] [Fintype S] [DecidableEq S], Fintype.card V = n →
    ∀ (G : SimpleGraph V) (m D d : ℕ) (A X₀ : Finset V) (s : V) (t : S) (par : S → S)
      (dep : S → ℕ) (Q : Finset S),
    (∀ x, x ≠ t → dep x = dep (par x) + 1) →
    (∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ) →
    0 < m → m ≤ n → Real.log n ^ (1 / 4 : ℝ) ≤ D → 2 * D + Δ + 2 ≤ d →
    Joined G m → Ext G m A (fun _ => d) → s ∈ A → s ∉ X₀ → X₀ ⊆ A →
    (n : ℝ) ≤ Q.card * Real.log n ^ 3 → K * X₀.card ≤ Q.card →
    A.card + Fintype.card S + 20 * d * m ≤ n →
    ∃ φ : S → V, Function.Injective φ ∧ φ t = s ∧
      (∀ x, x ≠ t → φ x ∉ A ∨ (x ∈ Q ∧ φ x ∈ X₀)) ∧ (∀ y ∈ X₀, ∃ x ∈ Q, φ x = y) ∧
      (∀ x, x ≠ t → G.Adj (φ (par x)) (φ x)) ∧ Ext G m (A ∪ univ.image φ) (fun _ => D) := by
  obtain ⟨K, hK, hev⟩ := cov_num Δ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev] with n hn
  intro V S _ _ _ _ hV G m D d A X₀ s t par₀ dep Q hdep₀ hdeg₀ hm hmn hD hd hG hE hs hsX hX₀ hQ
    hKX hroom
  obtain ⟨α, k, M, hM0, hMα, hM1, hM2, hD2, hsum⟩ := hn m D X₀.card Q.card hm hmn hD hQ hKX
  -- the root becomes its own parent
  obtain ⟨par, ht, hpar₀⟩ : ∃ par : S → S, par t = t ∧ ∀ x, x ≠ t → par x = par₀ x :=
    ⟨Function.update par₀ t t, Function.update_self _ _ _, fun x hx =>
      Function.update_of_ne hx _ _⟩
  have hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1 := fun x hx => by
    rw [hpar₀ x hx]
    exact hdep₀ x hx
  have hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ := fun x => by
    refine le_trans (card_le_card fun y hy => ?_) (hdeg₀ x)
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, h2, (hpar₀ y h2).symm.trans h3⟩
  obtain ⟨U, F, hU0, hUα, hUs, hUc, hFQ, hF, hdis, hT⟩ := cov_chunks (Δ := Δ) ht hdep hdeg Q
    (fun i => 2 * k i + 2) (fun i => M i + M (i + 1)) (fun i => by omega) α univ
    (fun _ _ => mem_univ _) (mem_univ _) (by rw [inter_univ]; exact hsum)
  obtain ⟨N, e, w, f, ν, Fl, h, hν0, hνα, hν, hFl⟩ := cov_script ht hdep U F
    (fun i => 2 * k i + 2) (fun i => by omega) hU0 (α + 1) hUs hUc hF hdis
  rw [hUα] at h
  -- the inverse of the enumeration
  have hex : ∀ x, ∃ i, i ≤ e N ∧ f i = x := fun x => by
    obtain ⟨i, hi, hx⟩ := mem_image.1 (h.im ▸ mem_univ x)
    exact ⟨i, (mem_Icc.1 hi).2, hx⟩
  choose g hg1 hg2 using hex
  have hinj : ∀ i ≤ e N, ∀ j ≤ e N, f i = f j → i = j := fun i hi j hj hij =>
    h.inj (mem_coe.2 (mem_Icc.2 ⟨Nat.zero_le _, hi⟩)) (mem_coe.2 (mem_Icc.2 ⟨Nat.zero_le _, hj⟩))
      hij
  have hgf : ∀ i ≤ e N, g (f i) = i := fun i hi => hinj _ (hg1 _) _ hi (hg2 _)
  have hgt : g t = 0 := by
    rw [← h.f0]
    exact hgf 0 (Nat.zero_le _)
  have hcS : Fintype.card S = e N + 1 := by
    rw [← card_univ, ← h.im, card_image_of_injOn h.inj, Nat.card_Icc]
    omega
  let p : ℕ → ℕ := fun i => if i ≤ e N then g (par (f i)) else 0
  have hp : ∀ i ≤ e N, p i = g (par (f i)) := fun i hi => ite_eq_left_iff.2 fun h => absurd hi h
  have hp' : ∀ i ≤ e N, f (p i) = par (f i) := fun i hi => by rw [hp i hi, hg2]
  have hmono := h.mono N le_rfl
  have hp1 : ∀ j < N, p (e j + 1) = w j := fun j hj => by
    have h1 := h.he j hj
    have h2 := hmono (j + 1) hj
    have h3 := h.hw j hj
    rw [hp _ (by omega), h.hp1 j hj, hgf _ (by omega)]
  have hp2 : ∀ j < N, ∀ k, 1 < k → k ≤ e (j + 1) - e j → p (e j + k) = e j + k - 1 :=
    fun j hj k hk hk' => by
      have h1 := h.he j hj
      have h2 := hmono (j + 1) hj
      rw [hp _ (by omega), h.hp2 j hj k hk hk', hgf _ (by omega)]
  have hpar : ∀ i, 1 ≤ i → p i < i := fun i hi => by
    by_cases hiN : i ≤ e N
    · obtain ⟨j, hj, h1, h2⟩ := cov_block h.e0 N i hi hiN
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt h1
      rcases a with _ | a
      · have := h.hw j hj
        rw [add_zero, hp1 j hj]
        omega
      · rw [add_assoc, hp2 j hj _ (by omega) (by omega)]
        omega
    · have : p i = 0 := ite_eq_right_iff.2 fun h => absurd h hiN
      omega
  have hft : ∀ i, 1 ≤ i → i ≤ e N → f i ≠ t := fun i h1 h2 h3 => by
    have := hinj i h2 0 (Nat.zero_le _) (h3.trans h.f0.symm)
    omega
  have hΔ : ∀ j, ((Icc 1 (e N)).filter fun i => p i = j).card + 1 ≤ Δ + 1 := fun j => by
    refine Nat.add_le_add_right (le_trans ?_ (hdeg (f j))) 1
    refine card_le_card_of_injOn f (fun i hi => ?_) fun a ha b hb hab => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
      rw [mem_Icc] at h1
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hft i h1.1 h1.2, by rw [← h2, hp' i h1.2]⟩)
    · exact hinj a (mem_Icc.1 (mem_filter.1 (mem_coe.1 ha)).1).2 b
        (mem_Icc.1 (mem_filter.1 (mem_coe.1 hb)).1).2 hab
  obtain ⟨N', π, φ, hC⟩ := cover_all (Q := {i | i ≤ e N ∧ f i ∈ Q}) hE hG hm hs hsX hX₀ hpar
    (D := D) (Δ := Δ + 1) (by omega) (by omega) N h.e0 hΔ h.he h.hw hp1 hp2 (α + 1) hν0 hνα hν
    (Fl := Fl) (fun i hi j hj => ⟨((hFl i hi).2 j hj).1, ((hFl i hi).2 j hj).2.1⟩) (k := k) (M := M)
    (fun i hi j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := (hFl i hi).2 j hj
      have h5 : ν (i + 1) ≤ N := by
        have : ∀ b, i + 1 + b ≤ α + 1 → ν (i + 1) ≤ ν (i + 1 + b) := by
          intro b
          induction b with
          | zero => intro _; exact le_rfl
          | succ b ih => intro hb; exact (ih (by omega)).trans (hν (i + 1 + b) (by omega))
        rw [← hνα]
        have := this (α - i) (by omega)
        rwa [show i + 1 + (α - i) = α + 1 by omega] at this
      exact ⟨⟨hmono _ (by omega), hFQ i hi h3⟩, h4.ge⟩)
    hM0.ge hMα (Nat.succ_pos _) (fun i _ => hM1 i)
    (fun i hi => (hT i hi).trans_eq (hFl i hi).1.symm)
    (fun i _ => by
      have h1 : lev D (k i + 1) - 1 ≤ 2 * D ^ k i := by
        have := cov_lev hD2 (k i)
        have := lev_succ' D (k i)
        omega
      have h2 : 2 * M (i + 1) * (lev D (k i + 1) - 1) ≤ 4 * (m + D * m) := by
        calc _ ≤ 2 * M (i + 1) * (2 * D ^ k i) := Nat.mul_le_mul_left _ h1
          _ = 4 * (M (i + 1) * D ^ k i) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (hM2 i)
      have h3 : D * m ≤ d * m := Nat.mul_le_mul_right _ (by omega)
      have h4 : m ≤ d * m := Nat.le_mul_of_pos_left _ (by omega)
      rw [hcS] at hroom
      rw [hV]
      nlinarith)
  -- back to the tree
  have hφinj : ∀ i ≤ e N, ∀ j ≤ e N, φ i = φ j → i = j := fun i hi j hj hij =>
    hC.inj (mem_coe.2 (mem_Icc.2 ⟨Nat.zero_le _, hi⟩)) (mem_coe.2 (mem_Icc.2 ⟨Nat.zero_le _, hj⟩))
      hij
  have hgpos : ∀ x, x ≠ t → g x ∈ Icc 1 (e N) := fun x hx => by
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hx ?_, hg1 x⟩
    rw [← hg2 x, h0, h.f0]
  have himg : A ∪ univ.image (fun x => φ (g x)) = A ∪ N' := by
    ext y
    rw [mem_union, mem_union, mem_image]
    constructor
    · rintro (hy | ⟨x, -, rfl⟩)
      · exact Or.inl hy
      · exact mem_union.1 (hC.mem hs hX₀ (hg1 x))
    · rintro (hy | hy)
      · exact Or.inl hy
      · obtain ⟨i, hi, hiy, -⟩ := hC.nim y hy
        exact Or.inr ⟨f i, mem_univ _, by rw [hgf i (mem_Icc.1 hi).2, hiy]⟩
  refine ⟨fun x => φ (g x), fun x y hxy => ?_, ?_, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_,
    ?_⟩
  · have := hφinj _ (hg1 x) _ (hg1 y) hxy
    rw [← hg2 x, this, hg2]
  · change φ (g t) = s
    rw [hgt, hC.zero]
  · rcases hC.im _ (hgpos x hx) with h1 | h1
    · exact Or.inl fun h2 => disjoint_left.1 hC.pend.1 h2 h1
    · obtain ⟨i, hi, hiQ, hix⟩ := hC.cov _ h1.1 h1.2
      have := hφinj i (mem_Icc.1 hi).2 _ (hg1 x) hix
      refine Or.inr ⟨?_, h1.1⟩
      have h2 := hiQ.2
      rwa [this, hg2] at h2
  · obtain ⟨i, hi, hiQ, hix⟩ := hC.cov y hy (notMem_empty _)
    refine ⟨f i, hiQ.2, ?_⟩
    change φ (g (f i)) = y
    rw [hgf i (mem_Icc.1 hi).2, hix]
  · have h1 := hC.adj _ (hgpos x hx)
    rw [hp _ (hg1 x), hg2, hpar₀ x hx] at h1
    exact h1
  · rw [himg]
    refine hC.pend.2.2.mono le_rfl fun x => ?_
    have := hC.deg hΔ x
    change D ≤ d - _
    omega
end CoverTreePart

/-! ### A tail bound -/

section RandAPart
open Finset Filter unitInterval
private lemma rand_sum_pow {α : Type*} (S : Finset α) {x : ℝ} (hx : 0 ≤ x) :
    ∑ F ∈ S.powerset, x ^ F.card ≤ Real.exp (x * S.card) := by
  have h := Finset.sum_pow_mul_eq_add_pow x 1 S
  simp only [one_pow, mul_one] at h
  rw [h, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Union bound for the failure probability. -/
private lemma rand_union [Finite V] (p : I) {κ : Type*} (S : Finset κ) (𝒜 : Set (SimpleGraph V))
    (ℰ : κ → Set (SimpleGraph V)) (b : κ → ℝ) (h : ∀ G, G ∉ 𝒜 → ∃ i ∈ S, G ∈ ℰ i)
    (hb : ∀ i ∈ S, (SimpleGraph.binomialRandom V p).real (ℰ i) ≤ b i) :
    Fail p 𝒜 ≤ ∑ i ∈ S, b i := by
  have := Fintype.ofFinite V
  have h1 : 𝒜ᶜ ⊆ ⋃ i ∈ S, ℰ i := by
    intro G hG
    obtain ⟨i, hi, hG'⟩ := h G hG
    exact Set.mem_biUnion (by exact_mod_cast hi) hG'
  calc Fail p 𝒜 ≤ (SimpleGraph.binomialRandom V p).real (⋃ i ∈ S, ℰ i) :=
        MeasureTheory.measureReal_mono h1 (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ i ∈ S, (SimpleGraph.binomialRandom V p).real (ℰ i) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ _ := sum_le_sum hb

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- Exponential tail bound for the number of edges of a random graph in a fixed set `K`. -/
private lemma rand_tail [Finite V] (p : I) (K : Finset (Sym2 V)) (hK : ∀ e ∈ K, ¬ e.IsDiag)
    (θ C : ℝ)
    (hθ : 0 ≤ θ)
    (hC : 0 ≤ C) (𝒜 : Set (SimpleGraph V))
    (h : ∀ G : SimpleGraph V, G ∉ 𝒜 → 1 ≤ C * θ ^ (K.filter fun e => e ∈ G.edgeSet).card) :
    Fail p 𝒜 ≤ C * Real.exp ((θ - 1) * (p * K.card)) := by
  classical
  have := Fintype.ofFinite V
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  have h1 := rand_union p (K.powerset.filter fun S => 1 ≤ C * θ ^ S.card) 𝒜
    (fun S => {G | (∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ e ∈ K \ S, e ∉ G.edgeSet})
    (fun S => C * ((θ * p) ^ S.card * (1 - (p : ℝ)) ^ (K.card - S.card)))
    (fun G hG => ⟨K.filter fun e => e ∈ G.edgeSet,
      mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), h G hG⟩,
      fun e he => (mem_filter.1 he).2, fun e he he' => (mem_sdiff.1 he).2
        (mem_filter.2 ⟨(mem_sdiff.1 he).1, he'⟩)⟩) ?_
  · refine h1.trans ?_
    calc _ ≤ ∑ S ∈ K.powerset, C * ((θ * p) ^ S.card * (1 - (p : ℝ)) ^ (K.card - S.card)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity
      _ = C * (θ * p + (1 - p)) ^ K.card := by
          rw [← mul_sum, Finset.sum_pow_mul_eq_add_pow]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [show (θ - 1) * ((p : ℝ) * K.card) = K.card * ((θ - 1) * p) by ring, Real.exp_nat_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have := Real.add_one_le_exp ((θ - 1) * (p : ℝ))
          linarith
  · intro S hS
    obtain ⟨hS, hS'⟩ := mem_filter.1 hS
    rw [mem_powerset] at hS
    have h2 := pr_present_absent p S (K \ S) disjoint_sdiff (fun e he => hK e (hS he))
      (fun e he => hK e (mem_sdiff.1 he).1)
    rw [card_sdiff_of_subset hS] at h2
    refine h2.trans ?_
    have h3 : 0 ≤ (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (K.card - S.card) := by positivity
    calc _ = 1 * ((p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ (K.card - S.card)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hS' h3
      _ = _ := by rw [mul_pow]; ring

end
end RandAPart

/-! ### Sparse matchings between layers of leaves -/

section RandBPart
open Finset Filter unitInterval
section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The leaf layers `c i t`, `i ∈ J`, `t < s`, are pairwise different vertices. -/
private def RandLay (J : Finset V) (c : V → ℕ → V) (s : ℕ) : Prop :=
  ∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t'

/-- The pair of leaves belonging to a triple. -/
private def randE (c : V → ℕ → V) (e : V × V × ℕ) : Sym2 V := s(c e.1 e.2.2, c e.2.1 e.2.2)

/-- Triples between `X` and `Y` that avoid `U`. -/
private def randK (s : ℕ) (X Y : Finset V) (U : Finset (V × ℕ)) : Finset (V × V × ℕ) :=
  (X ×ˢ Y ×ˢ range s).filter fun e => (e.1, e.2.2) ∉ U ∧ (e.2.1, e.2.2) ∉ U

omit [Fintype V] [DecidableEq V] in
private lemma randE_inj {J : Finset V} {c : V → ℕ → V} {s : ℕ} (hc : RandLay J c s) {i j i' j' : V}
    {t t' : ℕ} (hi : i ∈ J) (hj : j ∈ J) (hi' : i' ∈ J) (hj' : j' ∈ J) (ht : t < s) (ht' : t' < s)
    (h : randE c (i, j, t) = randE c (i', j', t')) :
    t = t' ∧ (i = i' ∧ j = j' ∨ i = j' ∧ j = i') := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1 := hc i hi i' hi' t ht t' ht' h1
    have h2 := hc j hj j' hj' t ht t' ht' h2
    exact ⟨h1.2, .inl ⟨h1.1, h2.1⟩⟩
  · have h1 := hc i hi j' hj' t ht t' ht' h1
    have h2 := hc j hj i' hi' t ht t' ht' h2
    exact ⟨h1.2, .inr ⟨h1.1, h2.1⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma randE_diag {J : Finset V} {c : V → ℕ → V} {s : ℕ} (hc : RandLay J c s) {i j : V}
    {t : ℕ} (hi : i ∈ J) (hj : j ∈ J) (ht : t < s) (hij : i ≠ j) : ¬ (randE c (i, j, t)).IsDiag :=
  fun h => hij (hc i hi j hj t ht t ht (Sym2.mk_isDiag_iff.1 h)).1

omit [Fintype V] in
private lemma randK_card {J X Y : Finset V} {s : ℕ} {U : Finset (V × ℕ)} (hX : X ⊆ J) (hY : Y ⊆ J)
    (hXY : Disjoint X Y) : X.card * (Y.card * s) ≤ (randK s X Y U).card + U.card * J.card := by
  have h1 : (X ×ˢ Y ×ˢ range s) \ randK s X Y U ⊆ U.biUnion fun u =>
      if u.1 ∈ X then ({u.1} : Finset V) ×ˢ Y ×ˢ {u.2} else X ×ˢ {u.1} ×ˢ {u.2} := by
    rintro ⟨i, j, t⟩ h
    rw [Finset.mem_sdiff, randK, Finset.mem_filter] at h
    obtain ⟨h', h⟩ := h
    have h'' := h'
    simp only [mem_product] at h''
    obtain ⟨hi, hj, ht⟩ := h''
    rw [mem_biUnion]
    by_cases h2 : (i, t) ∈ U
    · refine ⟨_, h2, ?_⟩
      simp [hi, hj]
    · by_cases h3 : (j, t) ∈ U
      · refine ⟨_, h3, ?_⟩
        have : j ∉ X := disjoint_right.1 hXY hj
        simp [hi, this]
      · exact absurd ⟨h', h2, h3⟩ h
  have h2 := card_le_card h1
  have h3 := h2.trans (card_biUnion_le_card_mul _ _ J.card fun u _ => by
    split
    · simpa using card_le_card hY
    · simpa using card_le_card hX)
  have h4 := le_card_sdiff (randK s X Y U) (X ×ˢ Y ×ˢ range s)
  rw [card_product, card_product, card_range] at h4
  omega

omit [Fintype V] in
open scoped Classical in
/-- (a): not too many edges in the layers. -/
private lemma rand_gad_a [Finite V] (p : I) (J : Finset V) (c : V → ℕ → V) (s D : ℕ)
    (hc : RandLay J c s)
    (hp : (p : ℝ) * s * J.card ≤ 4 * D) :
    Fail p {G | ((((J ×ˢ J ×ˢ range s).filter fun e => e.1 ≠ e.2.1).image (randE c)).filter
      fun e => e ∈ G.edgeSet).card ≤ 20 * D * J.card} ≤ Real.exp (-(9 * D * J.card)) := by
  have := Fintype.ofFinite V
  set K := ((J ×ˢ J ×ˢ range s).filter fun e => e.1 ≠ e.2.1).image (randE c) with hK
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1 := rand_tail p K (fun e he => by
    obtain ⟨⟨i, j, t⟩, h, rfl⟩ := mem_image.1 he
    simp only [mem_filter, mem_product, mem_range] at h
    exact randE_diag hc h.1.1 h.1.2.1 h.1.2.2 h.2) 2 ((2 ^ (20 * D * J.card))⁻¹) (by norm_num)
    (by positivity) {G | (K.filter fun e => e ∈ G.edgeSet).card ≤ 20 * D * J.card} (fun G hG => by
      rw [Set.mem_ofPred_eq, not_le] at hG
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hG.le)
  refine h1.trans ?_
  have h2 : K.card ≤ J.card * (J.card * s) := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp
  have h3 : (K.card : ℝ) ≤ J.card * (J.card * s) := by exact_mod_cast h2
  have h4 : (p : ℝ) * K.card ≤ 4 * D * J.card := by
    calc _ ≤ (p : ℝ) * (J.card * (J.card * s)) := mul_le_mul_of_nonneg_left h3 hp0
      _ = p * s * J.card * J.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have h5 : (2 : ℝ) ^ (20 * D * J.card) = Real.exp ((20 * D * J.card) * Real.log 2) := by
    rw [mul_comm _ (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num)]
    exact_mod_cast (Real.rpow_natCast 2 (20 * D * J.card)).symm
  rw [h5, ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h6 := Real.log_two_gt_d9
  have h7 : (0 : ℝ) ≤ D * J.card := by positivity
  nlinarith

omit [Fintype V] in
open scoped Classical in
/-- (c) for fixed `X`, `Y`, `U`. -/
private lemma rand_gad_c [Finite V] (p : I) (J : Finset V) (c : V → ℕ → V) (s a : ℕ)
    (hc : RandLay J c s)
    (ha : 0 < a) (hs : 12 * a ^ 2 ≤ s) (hp : (40 * a ^ 2 : ℝ) ≤ (p : ℝ) * s * J.card)
    {X Y : Finset V} {U : Finset (V × ℕ)} (hX : X ⊆ J) (hY : Y ⊆ J) (hXY : Disjoint X Y)
    (hXa : J.card ≤ a * X.card) (hYa : J.card ≤ a * Y.card) (hU : U.card ≤ 3 * J.card) :
    Fail p {G | J.card ≤ (((randK s X Y U).image (randE c)).filter
      fun e => e ∈ G.edgeSet).card} ≤ 2 ^ J.card * Real.exp (-(15 * J.card)) := by
  have := Fintype.ofFinite V
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hKJ : ∀ i j t, (i, j, t) ∈ randK s X Y U → i ∈ X ∧ j ∈ Y ∧ t < s := by
    intro i j t h
    simp only [randK, mem_filter, mem_product, mem_range] at h
    exact h.1
  have hcard : ((randK s X Y U).image (randE c)).card = (randK s X Y U).card := by
    refine card_image_of_injOn ?_
    rintro ⟨i, j, t⟩ h ⟨i', j', t'⟩ h' he
    obtain ⟨hi, hj, ht⟩ := hKJ _ _ _ h
    obtain ⟨hi', hj', ht'⟩ := hKJ _ _ _ h'
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      randE_inj hc (hX hi) (hY hj) (hX hi') (hY hj') ht ht' he
    · rfl
    · exact absurd hj' (disjoint_left.1 hXY hi)
  have h1 := rand_tail p ((randK s X Y U).image (randE c)) (fun e he => by
    obtain ⟨⟨i, j, t⟩, h, rfl⟩ := mem_image.1 he
    obtain ⟨hi, hj, ht⟩ := hKJ _ _ _ h
    exact randE_diag hc (hX hi) (hY hj) ht (fun h => disjoint_left.1 hXY hi (h ▸ hj)))
    (1 / 2) (2 ^ J.card) (by norm_num) (by positivity)
    {G | J.card ≤ (((randK s X Y U).image (randE c)).filter fun e => e ∈ G.edgeSet).card}
    (fun G hG => by
      rw [Set.mem_ofPred_eq, not_le] at hG
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hG.le)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  rw [hcard]
  have h2 : X.card * (Y.card * s) ≤ (randK s X Y U).card + U.card * J.card := randK_card hX hY hXY
  have h2' : (X.card * (Y.card * s) : ℝ) ≤ (randK s X Y U).card + U.card * J.card := by
    exact_mod_cast h2
  have h3 : (J.card : ℝ) ≤ a * X.card := by exact_mod_cast hXa
  have h4 : (J.card : ℝ) ≤ a * Y.card := by exact_mod_cast hYa
  have h5 : (U.card : ℝ) ≤ 3 * J.card := by exact_mod_cast hU
  have h6 : (12 * a ^ 2 : ℝ) ≤ s := by exact_mod_cast hs
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hr : (0 : ℝ) ≤ J.card := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have h7 : (J.card : ℝ) * J.card ≤ (a * X.card) * (a * Y.card) :=
    mul_le_mul h3 h4 hr (by positivity)
  have h8 : (J.card : ℝ) * J.card * s ≤ (a * X.card) * (a * Y.card) * s :=
    mul_le_mul_of_nonneg_right h7 hs0
  have h9 : (a : ℝ) ^ 2 * (X.card * (Y.card * s)) ≤
      a ^ 2 * ((randK s X Y U).card + 3 * J.card * J.card) := by
    refine mul_le_mul_of_nonneg_left (h2'.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_right h5 hr
    linarith
  have h10 : 12 * (a : ℝ) ^ 2 * (J.card * J.card) ≤ s * (J.card * J.card) :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h11 : 3 / 4 * (J.card * J.card * s : ℝ) ≤ a ^ 2 * (randK s X Y U).card := by nlinarith
  have h12 := mul_le_mul_of_nonneg_left h11 hp0
  have h13 := mul_le_mul_of_nonneg_right hp hr
  have h14 : (a : ℝ) ^ 2 * (30 * J.card) ≤ a ^ 2 * (p * (randK s X Y U).card) := by nlinarith
  have h15 := le_of_mul_le_mul_left h14 (by positivity)
  linarith

omit [Fintype V] in
open scoped Classical in
/-- (c): many layer edges between any two large sets, avoiding any small set of leaves. -/
private lemma rand_gad_c' [Finite V] (p : I) (J : Finset V) (c : V → ℕ → V) (s a : ℕ)
    (hc : RandLay J c s)
    (ha : 0 < a) (hs : 12 * a ^ 2 ≤ s) (hs' : 3 ≤ s)
    (hp : (40 * a ^ 2 : ℝ) ≤ (p : ℝ) * s * J.card) :
    Fail p {G | ∀ X ⊆ J, ∀ Y ⊆ J, ∀ U ⊆ J ×ˢ range s, Disjoint X Y → J.card ≤ a * X.card →
      J.card ≤ a * Y.card → (U.card : ℝ) * Real.log s ≤ 3 * J.card →
      J.card ≤ (((randK s X Y U).image (randE c)).filter fun e => e ∈ G.edgeSet).card} ≤
      Real.exp (-(8 * J.card)) := by
  have := Fintype.ofFinite V
  have hs0 : (0 : ℝ) < s := by positivity
  have hlog : 1 ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le hs0]
    have h3 : (3 : ℝ) ≤ s := by exact_mod_cast hs'
    linarith [Real.exp_one_lt_d9]
  set r := J.card with hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  set B : ℝ := 2 ^ r * Real.exp (-(15 * r)) * Real.exp (3 * r) with hB
  have h1 := rand_union p (((J.powerset ×ˢ J.powerset) ×ˢ (J ×ˢ range s).powerset).filter
      fun x => Disjoint x.1.1 x.1.2 ∧ r ≤ a * x.1.1.card ∧ r ≤ a * x.1.2.card ∧
        (x.2.card : ℝ) * Real.log s ≤ 3 * r)
    {G | ∀ X ⊆ J, ∀ Y ⊆ J, ∀ U ⊆ J ×ˢ range s, Disjoint X Y → r ≤ a * X.card →
      r ≤ a * Y.card → (U.card : ℝ) * Real.log s ≤ 3 * r →
      r ≤ (((randK s X Y U).image (randE c)).filter fun e => e ∈ G.edgeSet).card}
    (fun x => {G | r ≤ (((randK s x.1.1 x.1.2 x.2).image (randE c)).filter
      fun e => e ∈ G.edgeSet).card}ᶜ)
    (fun x => B * ((s : ℝ)⁻¹) ^ x.2.card) (fun G hG => ?_) (fun x hx => ?_)
  · refine h1.trans ?_
    calc _ ≤ ∑ x ∈ (J.powerset ×ˢ J.powerset) ×ˢ (J ×ˢ range s).powerset,
          B * ((s : ℝ)⁻¹) ^ x.2.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity
      _ = (2 ^ r * 2 ^ r) * (B * ∑ U ∈ (J ×ˢ range s).powerset, ((s : ℝ)⁻¹) ^ U.card) := by
          simp only [sum_product, sum_const, card_product, card_powerset, nsmul_eq_mul, ← mul_sum,
            ← hr]
          push_cast
          ring
      _ ≤ (2 ^ r * 2 ^ r) * (B * Real.exp r) := by
          have h2 := rand_sum_pow (J ×ˢ range s) (inv_nonneg.2 hs0.le)
          have h3 : (s : ℝ)⁻¹ * (J ×ˢ range s).card = r := by
            rw [card_product, card_range]
            push_cast
            rw [← hr]
            field_simp
          rw [h3] at h2
          have : 0 ≤ B := by positivity
          gcongr
      _ ≤ _ := by
          have h5 : (2 : ℝ) ^ r ≤ Real.exp r := by
            rw [← mul_one (r : ℝ), Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
          calc _ = (2 : ℝ) ^ r * 2 ^ r * 2 ^ r * (Real.exp (-(15 * r)) * Real.exp (3 * r) *
                Real.exp r) := by rw [hB]; ring
            _ ≤ Real.exp r * Real.exp r * Real.exp r * (Real.exp (-(15 * r)) * Real.exp (3 * r) *
                Real.exp r) := by gcongr
            _ = _ := by
              simp only [← Real.exp_add]
              congr 1
              ring
  · rw [Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨X, hX, Y, hY, U, hU, hXY, h1, h2, h3, h4⟩ := hG
    refine ⟨((X, Y), U), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_powerset]
      exact ⟨⟨⟨hX, hY⟩, hU⟩, hXY, h1, h2, h3⟩
    · rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      exact h4
  · simp only [mem_filter, mem_product, mem_powerset] at hx
    obtain ⟨⟨⟨hX, hY⟩, hU⟩, hXY, h1, h2, h3⟩ := hx
    have h4 : (x.2.card : ℝ) ≤ 3 * r := by
      refine le_trans ?_ h3
      nlinarith [Nat.cast_nonneg (α := ℝ) x.2.card]
    have h5 := rand_gad_c p J c s a hc ha hs hp hX hY hXY h1 h2 (by exact_mod_cast h4)
    refine h5.trans ?_
    have h6 : ((s : ℝ)⁻¹) ^ x.2.card = Real.exp (-(x.2.card * Real.log s)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs0, inv_pow]
    rw [h6, hB, mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))

/-- Vertices of a cherry. -/
private def randV (x : V × V × V × ℕ) : Finset (V × ℕ) :=
  {(x.1, x.2.2.2), (x.2.1, x.2.2.2), (x.2.2.1, x.2.2.2)}

/-- Edges of a cherry. -/
private def randC (c : V → ℕ → V) (x : V × V × V × ℕ) : Finset (Sym2 V) :=
  {randE c (x.1, x.2.1, x.2.2.2), randE c (x.1, x.2.2.1, x.2.2.2)}

/-- All cherries. -/
private def randA (J : Finset V) (s : ℕ) : Finset (V × V × V × ℕ) :=
  (J ×ˢ J ×ˢ J ×ˢ range s).filter fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.1

omit [Fintype V] in
private lemma randC_card {J : Finset V} {c : V → ℕ → V} {s : ℕ} (hc : RandLay J c s)
    {x : V × V × V × ℕ} (hx : x ∈ randA J s) : (randC c x).card = 2 := by
  obtain ⟨i, j, k, t⟩ := x
  simp only [randA, mem_filter, mem_product, mem_range] at hx
  obtain ⟨⟨hi, hj, hk, ht⟩, h1, h2, h3⟩ := hx
  refine card_pair fun h => ?_
  obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := randE_inj hc hi hj hi hk ht ht h
  · exact h3 h
  · exact h2 h

omit [Fintype V] in
private lemma randC_disj {J : Finset V} {c : V → ℕ → V} {s : ℕ} (hc : RandLay J c s)
    {x y : V × V × V × ℕ} (hx : x ∈ randA J s) (hy : y ∈ randA J s)
    (h : Disjoint (randV x) (randV y)) : Disjoint (randC c x) (randC c y) := by
  obtain ⟨i, j, k, t⟩ := x
  obtain ⟨i', j', k', t'⟩ := y
  simp only [randA, mem_filter, mem_product, mem_range] at hx hy
  obtain ⟨⟨hi, hj, hk, ht⟩, -⟩ := hx
  obtain ⟨⟨hi', hj', hk', ht'⟩, -⟩ := hy
  have hit : (i, t) ∉ randV (i', j', k', t') := disjoint_left.1 h (by simp [randV])
  simp only [randV, mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and] at hit
  rw [disjoint_left]
  intro e he he'
  simp only [randC, mem_insert, mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with he | he
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := randE_inj hc hi hj hi' hj' ht ht' he
    exacts [hit.1 h2 h1, hit.2.1 h2 h1]
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := randE_inj hc hi hj hi' hk' ht ht' he
    exacts [hit.1 h2 h1, hit.2.2 h2 h1]
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := randE_inj hc hi hk hi' hj' ht ht' he
    exacts [hit.1 h2 h1, hit.2.1 h2 h1]
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := randE_inj hc hi hk hi' hk' ht ht' he
    exacts [hit.1 h2 h1, hit.2.2 h2 h1]

omit [Fintype V] in
/-- (b): few disjoint cherries. -/
private lemma rand_gad_b [Finite V] (p : I) (J : Finset V) (c : V → ℕ → V) (s D : ℕ)
    (hc : RandLay J c s)
    (hs : (64 * D ^ 2) ^ 2 ≤ s) (hs0 : 0 < s) (hp : (p : ℝ) * s * J.card ≤ 4 * D) :
    Fail p {G | ∀ ℱ ⊆ randA J s, (∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → Disjoint (randV x) (randV y)) →
      (∀ x ∈ ℱ, ∀ e ∈ randC c x, e ∈ G.edgeSet) → (ℱ.card : ℝ) * Real.log s < J.card} ≤
      Real.exp (-(J.card / 4)) := by
  classical
  have := Fintype.ofFinite V
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hs1 : (0 : ℝ) < s := by exact_mod_cast hs0
  have hq : (64 * D ^ 2 : ℝ) ≤ Real.sqrt s := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hs
  have hq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs1
  have h1 := rand_union p ((randA J s).powerset.filter fun ℱ =>
      (∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → Disjoint (randV x) (randV y)) ∧
        (J.card : ℝ) ≤ ℱ.card * Real.log s)
    {G | ∀ ℱ ⊆ randA J s, (∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → Disjoint (randV x) (randV y)) →
      (∀ x ∈ ℱ, ∀ e ∈ randC c x, e ∈ G.edgeSet) → (ℱ.card : ℝ) * Real.log s < J.card}
    (fun ℱ => {G | (∀ e ∈ ℱ.biUnion (randC c), e ∈ G.edgeSet) ∧
      ∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet})
    (fun ℱ => Real.exp (-(J.card / 2)) * (Real.sqrt s * p ^ 2) ^ ℱ.card)
    (fun G hG => ?_) (fun ℱ hℱ => ?_)
  · refine h1.trans ?_
    calc _ ≤ ∑ ℱ ∈ (randA J s).powerset,
          Real.exp (-(J.card / 2)) * (Real.sqrt s * (p : ℝ) ^ 2) ^ ℱ.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity
      _ ≤ Real.exp (-(J.card / 2)) * Real.exp (Real.sqrt s * p ^ 2 * (randA J s).card) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (rand_sum_pow _ (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have h2 : (randA J s).card ≤ J.card * (J.card * (J.card * s)) := by
            refine (card_filter_le _ _).trans ?_
            simp
          have h3 : ((randA J s).card : ℝ) ≤ J.card * (J.card * (J.card * s)) := by
            exact_mod_cast h2
          have h4 : ((p : ℝ) * s * J.card) ^ 2 ≤ (4 * D) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp 2
          have h5 : (s : ℝ) = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs1.le).symm
          have h6 : Real.sqrt s * (p : ℝ) ^ 2 * (randA J s).card * Real.sqrt s ≤
              J.card / 4 * Real.sqrt s := by
            calc _ = s * (p : ℝ) ^ 2 * (randA J s).card := by
                  conv_rhs => rw [h5]
                  ring
              _ ≤ s * (p : ℝ) ^ 2 * (J.card * (J.card * (J.card * s))) := by gcongr
              _ = ((p : ℝ) * s * J.card) ^ 2 * J.card := by ring
              _ ≤ (4 * D) ^ 2 * J.card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
              _ = J.card / 4 * (64 * D ^ 2) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hq
                (div_nonneg (Nat.cast_nonneg _) (by norm_num))
          have h7 := le_of_mul_le_mul_right h6 hq0
          linarith
  · rw [Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨ℱ, h1, h2, h3, h4⟩ := hG
    refine ⟨ℱ, mem_filter.2 ⟨mem_powerset.2 h1, h2, h4⟩, ?_, by simp⟩
    intro e he
    obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
    exact h3 x hx e he
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hℱ
    rw [mem_powerset] at h1
    have h4 : (ℱ.biUnion (randC c)).card = ℱ.card * 2 := by
      rw [card_biUnion fun x hx y hy hxy => randC_disj hc (h1 hx) (h1 hy) (h2 x hx y hy hxy),
        sum_congr rfl fun x hx => randC_card hc (h1 hx), sum_const, smul_eq_mul]
    have h5 := pr_present_absent p (ℱ.biUnion (randC c)) ∅ (disjoint_empty_right _) (fun e he => by
      obtain ⟨⟨i, j, k, t⟩, hx, he⟩ := mem_biUnion.1 he
      have hx := h1 hx
      simp only [randA, mem_filter, mem_product, mem_range] at hx
      obtain ⟨⟨hi, hj, hk, ht⟩, h1, h2, h3⟩ := hx
      simp only [randC, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact randE_diag hc hi hj ht h1
      · exact randE_diag hc hi hk ht h2) (by simp)
    refine h5.trans ?_
    rw [h4, card_empty, pow_zero, mul_one, mul_pow, ← mul_assoc, pow_mul']
    refine le_mul_of_one_le_left (by positivity) ?_
    have h6 : Real.sqrt s ^ ℱ.card = Real.exp (ℱ.card * (Real.log s / 2)) := by
      rw [Real.exp_nat_mul, ← Real.log_sqrt hs1.le, Real.exp_log hq0]
    rw [h6, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)

omit [Fintype V] in
/-- Deterministic part: the gadget consists of the layer edges that avoid a maximal family of
disjoint cherries. -/
private lemma rand_gad_det {G : SimpleGraph V} {J : Finset V} {c : V → ℕ → V} {s a T : ℕ}
    (hc : RandLay J c s) {P : Finset (V × ℕ) → Prop}
    (hb : ∀ ℱ ⊆ randA J s, (∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → Disjoint (randV x) (randV y)) →
      (∀ x ∈ ℱ, ∀ e ∈ randC c x, e ∈ G.edgeSet) → P (ℱ.biUnion randV))
    (hK : ∀ S ⊆ ((J ×ˢ J ×ˢ range s).filter fun e => e.1 ≠ e.2.1).image (randE c),
      (∀ e ∈ S, e ∈ G.edgeSet) → S.card ≤ T)
    (hd : ∀ X ⊆ J, ∀ Y ⊆ J, ∀ U ⊆ J ×ˢ range s, Disjoint X Y → J.card ≤ a * X.card →
      J.card ≤ a * Y.card → P U → ∃ S ⊆ (randK s X Y U).image (randE c),
        (∀ e ∈ S, e ∈ G.edgeSet) ∧ J.card ≤ S.card) :
    ∃ M, Gadget G J c s M a J.card ∧ M.card ≤ 2 * T := by
  classical
  obtain ⟨ℱ, hℱ, hmax⟩ := ((randA J s).powerset.filter fun ℱ =>
    (∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → Disjoint (randV x) (randV y)) ∧
      ∀ x ∈ ℱ, ∀ e ∈ randC c x, e ∈ G.edgeSet).exists_max_image card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset, and_imp] at hℱ hmax
  obtain ⟨h1, h2, h3⟩ := hℱ
  set U := ℱ.biUnion randV with hU
  have hUJ : U ⊆ J ×ˢ range s := by
    intro u hu
    obtain ⟨⟨i, j, k, t⟩, hx, hu⟩ := mem_biUnion.1 hu
    have hx := h1 hx
    simp only [randA, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨hi, hj, hk, ht⟩, -⟩ := hx
    simp only [randV, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [*]
  let M : Finset (V × V × ℕ) := (J ×ˢ J ×ˢ range s).filter fun e =>
    e.1 ≠ e.2.1 ∧ G.Adj (c e.1 e.2.2) (c e.2.1 e.2.2) ∧ (e.1, e.2.2) ∉ U ∧ (e.2.1, e.2.2) ∉ U
  have hM : ∀ i j t, (i, j, t) ∈ M ↔ (i ∈ J ∧ j ∈ J ∧ t < s) ∧ i ≠ j ∧ G.Adj (c i t) (c j t) ∧
      (i, t) ∉ U ∧ (j, t) ∉ U := by
    intro i j t
    simp only [M, mem_filter, mem_product, mem_range]
  refine ⟨M, ⟨fun i j t h => ?_, fun i j t h => ?_, fun i j j' t h h' => ?_,
    fun X hX Y hY hXY hXa hYa => ?_⟩, ?_⟩
  · obtain ⟨⟨hi, hj, ht⟩, hij, h, -⟩ := (hM _ _ _).1 h
    exact ⟨hi, hj, hij, ht, h⟩
  · obtain ⟨⟨hi, hj, ht⟩, hij, h, h4, h5⟩ := (hM _ _ _).1 h
    exact (hM _ _ _).2 ⟨⟨hj, hi, ht⟩, hij.symm, h.symm, h5, h4⟩
  · by_contra hjj
    obtain ⟨⟨hi, hj, ht⟩, hij, h, h4, h5⟩ := (hM _ _ _).1 h
    obtain ⟨⟨-, hj', -⟩, hij', h', -, h6⟩ := (hM _ _ _).1 h'
    have hx : (i, j, j', t) ∈ randA J s := by simp [randA, *]
    have hxU : ∀ y ∈ ℱ, Disjoint (randV (i, j, j', t)) (randV y) := by
      intro y hy
      rw [disjoint_left]
      intro u hu hu'
      have hu' : u ∈ U := mem_biUnion.2 ⟨y, hy, hu'⟩
      simp only [randV, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [h4 hu', h5 hu', h6 hu']
    have hxF : (i, j, j', t) ∉ ℱ := fun hx' =>
      disjoint_left.1 (hxU _ hx') (show (i, t) ∈ randV (i, j, j', t) by simp [randV])
        (by simp [randV])
    have h7 := hmax (insert (i, j, j', t) ℱ) (insert_subset hx h1) (by
      intro x hx y hy hxy
      rcases mem_insert.1 hx with rfl | hx
      · rcases mem_insert.1 hy with rfl | hy
        · exact absurd rfl hxy
        · exact hxU y hy
      · rcases mem_insert.1 hy with rfl | hy
        · exact (hxU x hx).symm
        · exact h2 x hx y hy hxy) (by
      intro x hx e he
      rcases mem_insert.1 hx with rfl | hx
      · simp only [randC, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        exacts [h, h']
      · exact h3 x hx e he)
    rw [card_insert_of_notMem hxF] at h7
    omega
  · obtain ⟨S, hS, hSG, hSc⟩ := hd X hX Y hY U hUJ hXY hXa hYa (hb ℱ h1 h2 h3)
    refine hSc.trans ((card_le_card ?_).trans (card_image_le (f := randE c)))
    intro e he
    obtain ⟨⟨i, j, t⟩, hx, rfl⟩ := mem_image.1 (hS he)
    simp only [randK, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨hi, hj, ht⟩, h4, h5⟩ := hx
    refine mem_image.2 ⟨(i, j, t), mem_filter.2 ⟨(hM _ _ _).2 ⟨⟨hX hi, hY hj, ht⟩, ?_, ?_, h4, h5⟩,
      hi, hj⟩, rfl⟩
    · exact fun h => disjoint_left.1 hXY hi (h ▸ hj)
    · exact hSG _ he
  · have h4 := card_le_mul_card_image (f := randE c) M 2 (fun e he => by
      obtain ⟨⟨i, j, t⟩, hx, rfl⟩ := mem_image.1 he
      obtain ⟨⟨hi, hj, ht⟩, -⟩ := (hM _ _ _).1 hx
      refine (card_le_card (t := {(i, j, t), (j, i, t)}) ?_).trans card_le_two
      rintro ⟨i', j', t'⟩ hy
      obtain ⟨hy, hy'⟩ := mem_filter.1 hy
      obtain ⟨⟨hi', hj', ht'⟩, -⟩ := (hM _ _ _).1 hy
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := randE_inj hc hi' hj' hi hj ht' ht hy' <;> simp)
    refine h4.trans (Nat.mul_le_mul_left 2 (hK _ ?_ ?_))
    · refine image_subset_image fun x hx => ?_
      obtain ⟨hx, hx', -⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hx, hx'⟩
    · intro e he
      obtain ⟨⟨i, j, t⟩, hx, rfl⟩ := mem_image.1 he
      exact ((hM _ _ _).1 hx).2.2.1

end

/-- Gadgets on given leaf layers. -/
private theorem rf_gadget (a : ℕ) (ha : 0 < a) : ∃ D₀ s₀ r₀ : ℕ, 0 < D₀ ∧ 0 < s₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (p : I) (J : Finset V) (c : V → ℕ → V) (s : ℕ),
    (∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t') →
    r₀ ≤ J.card → s₀ ≤ s → s ≤ J.card → (D₀ : ℝ) ≤ (p : ℝ) * s * J.card →
    (p : ℝ) * s * J.card ≤ 4 * D₀ →
    Fail p {G | ∃ M, Gadget G J c s M a J.card ∧ M.card ≤ 40 * D₀ * J.card} ≤
      Real.exp (-Real.sqrt J.card) := by
  classical
  refine ⟨40 * a ^ 2, (64 * (40 * a ^ 2) ^ 2) ^ 2, 100, by positivity, by positivity, ?_⟩
  intro V _ _ p J c s hc hr hs _ hp hp'
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha
  have ha4 : 40 * a ^ 2 ≤ (64 * (40 * a ^ 2) ^ 2) ^ 2 := by
    calc 40 * a ^ 2 ≤ (40 * a ^ 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ 64 * (40 * a ^ 2) ^ 2 := by omega
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  set D := 40 * a ^ 2 with hD
  have hsa : 12 * a ^ 2 ≤ s := by omega
  have hs3 : 3 ≤ s := by omega
  have hs1 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h1 := rand_gad_a p J c s D hc hp'
  have h2 := rand_gad_b p J c s D hc hs (by omega) hp'
  have h3 := rand_gad_c' p J c s a hc ha hsa hs3 (by
    refine le_trans (le_of_eq ?_) hp
    rw [hD]
    push_cast
    ring)
  have h4 : 2 * (20 * D * J.card) = 40 * D * J.card := by ring
  refine (fail_anti (p := p) (ℬ := {G | ∃ M, Gadget G J c s M a J.card ∧
    M.card ≤ 40 * D * J.card}) ?_).trans ((fail_inter p _ _).trans
      ((add_le_add h1 ((fail_inter p _ _).trans (add_le_add h2 h3))).trans ?_))
  · rintro G ⟨hG1, hG2, hG3⟩
    rw [Set.mem_ofPred_eq] at hG1 hG2 hG3 ⊢
    rw [← h4]
    refine rand_gad_det hc (P := fun U => (U.card : ℝ) * Real.log s ≤ 3 * J.card) ?_ ?_ ?_
    · intro ℱ hℱ hℱ' hℱG
      have h5 := (hG2 ℱ hℱ hℱ' hℱG).le
      have h6 : (ℱ.biUnion randV).card ≤ ℱ.card * 3 :=
        card_biUnion_le_card_mul _ _ _ fun x _ => card_le_three
      have h7 : ((ℱ.biUnion randV).card : ℝ) ≤ ℱ.card * 3 := by exact_mod_cast h6
      have h8 : 0 ≤ Real.log s := Real.log_natCast_nonneg s
      have := mul_le_mul_of_nonneg_right h7 h8
      linarith
    · intro S hS hSG
      exact (card_le_card fun e he => mem_filter.2 ⟨hS he, hSG e he⟩).trans hG1
    · intro X hX Y hY U hU hXY hXa hYa hPU
      exact ⟨_, filter_subset _ _, fun e he => (mem_filter.1 he).2,
        hG3 X hX Y hY U hU hXY hXa hYa hPU⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    have hr' : (100 : ℝ) ≤ J.card := by exact_mod_cast hr
    have hq : 10 ≤ Real.sqrt J.card := Real.le_sqrt_of_sq_le (by linarith)
    have hq2 : Real.sqrt J.card * Real.sqrt J.card = J.card := Real.mul_self_sqrt (by positivity)
    have e1 : Real.exp (-(9 * D * J.card)) ≤ Real.exp (-(J.card / 4)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (-(8 * J.card : ℝ)) ≤ Real.exp (-(J.card / 4)) :=
      Real.exp_le_exp.2 (by linarith)
    have e3 : 3 * Real.exp (-(J.card / 4 : ℝ)) ≤ Real.exp (-Real.sqrt J.card) := by
      have h5 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc _ ≤ Real.exp 2 * Real.exp (-(J.card / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = Real.exp (2 + -(J.card / 4 : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    linarith
end RandBPart

/-! ### Hamilton paths from boosters -/

section RandCPart
open Finset Filter unitInterval
open MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted
section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A Hamilton cycle on `Fin n` gives a spanning path of the image. -/
private lemma rand_ham_path {n : ℕ} (hn : 2 ≤ n) {M : Finset (Sym2 (Fin n))}
    (h : HamiltonianTarget n M)
    (H : SimpleGraph V) {f : Fin n → V} (hf : Function.Injective f)
    (hM : ∀ x y, s(x, y) ∈ M → H.Adj (f x) (f y)) : HamOn H (univ.image f) := by
  obtain ⟨a, p, hp⟩ := h (by simpa using by omega)
  refine ⟨p.tail.support.map f, ?_, ?_, ?_⟩
  · exact (List.nodup_map_iff hf).2 hp.isHamiltonian_tail.isPath.support_nodup
  · ext x
    simp only [List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, hp.isHamiltonian_tail.mem_support y, h⟩⟩
  · rw [List.isChain_map]
    exact p.tail.isChain_adj_support.imp fun x y hxy => hM x y hxy.1

omit [Fintype V] in
/-- The rank of `exists_hamiltonian_rank` on the pairs inside `Z`. -/
private lemma rand_rank [Finite V] (Z : Finset V) (hZ : 2 ≤ Z.card) : ∃ ρ : Finset (Sym2 V) → ℕ,
    Monotone ρ ∧
    (∀ S, ρ S ≤ 2 * Z.card + 1) ∧ ∀ (H G₁ : SimpleGraph V) (S : Finset (Sym2 V)) (k : ℕ), 0 < k →
      (∀ e ∈ S, e ∈ H.edgeSet) → (∀ e ∈ G₁.edgeSet, e ∈ S) → ¬ HamOn H Z →
      (∀ U ⊆ Z, 0 < U.card → U.card ≤ k → 2 * U.card ≤ (nbIn G₁ U (Z \ U)).card) →
      k * k ≤ 2 * (Z.sym2.filter fun e => ¬ e.IsDiag ∧ e ∉ S ∧ ρ S < ρ (insert e S)).card := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, hr, hr', hk⟩ := exists_hamiltonian_rank (n := Z.card) (by omega)
  let f : Fin Z.card → V := fun i => (Z.equivFin.symm i : V)
  have hf : Function.Injective f := Subtype.val_injective.comp Z.equivFin.symm.injective
  have hfZ : ∀ i, f i ∈ Z := fun i => (Z.equivFin.symm i).2
  have hfs : ∀ x ∈ Z, ∃ i, f i = x := fun x hx => ⟨Z.equivFin ⟨x, hx⟩, by simp [f]⟩
  have himg : univ.image f = Z := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hfZ i, hfs x⟩
  have hf2 : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  let pull : Finset (Sym2 V) → Finset (Sym2 (Fin Z.card)) := fun S =>
    univ.filter fun e => Sym2.map f e ∈ S
  have hpull : ∀ S e, e ∈ pull S ↔ Sym2.map f e ∈ S := fun S e => by simp [pull]
  refine ⟨fun S => r (pull S), fun S T hST => hr fun e he => (hpull _ _).2 (hST ((hpull _ _).1 he)),
    fun S => hr' _, fun H G₁ S k hk0 hS hG₁ hH hexp => ?_⟩
  have h1 := hk (pull S) k hk0 (fun h => hH (himg ▸ rand_ham_path hZ h H hf fun x y hxy =>
    hS _ ((hpull _ _).1 hxy))) (fun Y hI hIk => by
      have h2 := hexp (Y.image f) (fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact hfZ i) (by rwa [card_image_of_injective _ hf]) (by
          rwa [card_image_of_injective _ hf])
      rw [card_image_of_injective _ hf] at h2
      refine h2.trans ((card_le_card (t := (outside (pull S) Y).image f) ?_).trans card_image_le)
      intro y hy
      obtain ⟨hy, x, hx, hxy⟩ := mem_nbIn.1 hy
      obtain ⟨hyZ, hyI⟩ := mem_sdiff.1 hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, rfl⟩ := hfs y hyZ
      refine mem_image_of_mem f ?_
      simp only [outside, mem_filter, Finset.mem_sdiff, mem_univ, true_and]
      exact ⟨fun hj => hyI (mem_image_of_mem f hj), i, hi, (hpull _ _).2 (hG₁ s(f i, f j) hxy),
        fun h => hxy.ne (congrArg f h)⟩)
  refine h1.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← card_image_of_injective _ hf2]
  refine card_le_card fun e' he' => ?_
  obtain ⟨e, he, rfl⟩ := mem_image.1 he'
  obtain ⟨he, hlt⟩ := mem_filter.1 he
  obtain ⟨heB, heS⟩ := Finset.mem_sdiff.1 he
  have heD : ¬ e.IsDiag := by
    have := SimpleGraph.mem_edgeFinset.1 heB
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this
  refine mem_filter.2 ⟨?_, ?_, fun h => heS ((hpull _ _).2 h), ?_⟩
  · induction e with
    | _ i j => simp [hfZ]
  · rwa [Sym2.isDiag_map hf]
  · have : pull (insert (Sym2.map f e) S) = insert e (pull S) := by
      ext e'
      rw [hpull, mem_insert, mem_insert, hpull, hf2.eq_iff]
    simpa only [this] using hlt

omit [Fintype V] in
/-- Adding rank-increasing edges as long as possible. -/
private lemma rand_greedy {ρ : Finset (Sym2 V) → ℕ} {B : ℕ} (hB : ∀ S, ρ S ≤ B)
    (M₀ A : Finset (Sym2 V)) :
    ∃ F ⊆ A, F.card ≤ B ∧ ∀ e ∈ A, ¬ ρ (M₀ ∪ F) < ρ (insert e (M₀ ∪ F)) := by
  obtain ⟨F, hF, hmax⟩ := (A.powerset.filter fun F => F.card ≤ ρ (M₀ ∪ F)).exists_max_image card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset, and_imp] at hF hmax
  refine ⟨F, hF.1, hF.2.trans (hB _), fun e he hlt => ?_⟩
  have heF : e ∉ F := fun h => by
    rw [insert_eq_of_mem (mem_union_right _ h)] at hlt
    exact lt_irrefl _ hlt
  have h1 := hmax (insert e F) (insert_subset he hF.1) (by
    rw [card_insert_of_notMem heF, union_insert]
    omega)
  rw [card_insert_of_notMem heF] at h1
  omega

omit [Fintype V] in
/-- Few pairs lie inside the classes. -/
private lemma rand_class (Z : Finset V) (cls : V → V) (q : ℕ)
    (hq : ∀ x ∈ Z, (Z.filter fun y => cls y = cls x).card ≤ q) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ Z.sym2 ∧ ¬ e.IsDiag ∧ e ∉ (cut cls (⊤ : SimpleGraph V)).edgeSet) :
    S.card ≤ Z.card * q := by
  have h1 : S ⊆ Z.biUnion fun x => (Z.filter fun y => cls y = cls x).image fun y => s(x, y) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hS e he
    induction e with
    | _ x y =>
      rw [mk_mem_sym2_iff] at h1
      rw [Sym2.mk_isDiag_iff] at h2
      refine mem_biUnion.2 ⟨x, h1.1, mem_image.2 ⟨y, mem_filter.2 ⟨h1.2, ?_⟩, rfl⟩⟩
      by_contra h
      exact h3 ⟨h2, fun h' => h h'.symm⟩
  exact (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun x hx =>
    card_image_le.trans (hq x hx))

omit [Fintype V] in
/-- One set `Z`. -/
private lemma rand_boost_one [Finite V] (p : I) (G₀ : SimpleGraph V) (Z : Finset V) (cls : V → V)
    (q : ℕ)
    (hq : ∀ x ∈ Z, (Z.filter fun y => cls y = cls x).card ≤ q) (hqz : 1000 * (q + 1) ≤ Z.card)
    (hp : 1 ≤ (p : ℝ) * Z.card) (hexp : Expander (cut cls G₀) Z) :
    Fail p {G | HamOn (cut cls (G₀ ⊔ G)) Z} ≤
      Real.exp (3 * Z.card * Real.log (p * Z.card) + Z.card - p * Z.card ^ 2 / 100) := by
  classical
  have := Fintype.ofFinite V
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  obtain ⟨ρ, hρ, hρB, hρk⟩ := rand_rank Z (by omega)
  set N := Z.card with hN
  have hN1 : 1000 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set K := Z.sym2.filter fun e => e ∈ (cut cls (⊤ : SimpleGraph V)).edgeSet with hK
  set M₀ := (univ : Finset (Sym2 V)).filter fun e => e ∈ (cut cls G₀).edgeSet with hM₀
  let B : Finset (Sym2 V) → Finset (Sym2 V) := fun F =>
    K.filter fun e => e ∉ M₀ ∪ F ∧ ρ (M₀ ∪ F) < ρ (insert e (M₀ ∪ F))
  have hKd : ∀ e ∈ K, ¬ e.IsDiag := fun e he =>
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (mem_filter.1 he).2
  have hKc : K.card ≤ N * N := by
    refine (card_filter_le _ _).trans ?_
    rw [card_sym2, ← hN, Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.add_sub_cancel]
    nlinarith
  have h1 := rand_union p (K.powerset.filter fun F => F.card ≤ 2 * N + 1 ∧
      N ^ 2 ≤ 100 * (B F).card) {G | HamOn (cut cls (G₀ ⊔ G)) Z}
    (fun F => {G | (∀ e ∈ F, e ∈ G.edgeSet) ∧ ∀ e ∈ B F, e ∉ G.edgeSet})
    (fun F => ((p : ℝ) * N) ^ (3 * N) * Real.exp (-(p * N ^ 2 / 100)) * ((N : ℝ)⁻¹) ^ F.card)
    (fun G hG => ?_) (fun F hF => ?_)
  · refine h1.trans ?_
    calc _ ≤ ∑ F ∈ K.powerset, ((p : ℝ) * N) ^ (3 * N) * Real.exp (-(p * N ^ 2 / 100)) *
          ((N : ℝ)⁻¹) ^ F.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity
      _ ≤ ((p : ℝ) * N) ^ (3 * N) * Real.exp (-(p * N ^ 2 / 100)) * Real.exp N := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((rand_sum_pow _ (by positivity)).trans
            (Real.exp_le_exp.2 ?_)) (by positivity)
          have h2 : (K.card : ℝ) ≤ N * N := by exact_mod_cast hKc
          rw [inv_mul_le_iff₀ hN0]
          exact h2
      _ = _ := by
          have h3 : ((p : ℝ) * N) ^ (3 * N) = Real.exp (3 * N * Real.log (p * N)) := by
            have := Real.exp_nat_mul (Real.log ((p : ℝ) * N)) (3 * N)
            rw [Real.exp_log (by linarith)] at this
            rw [← this]
            push_cast
            rfl
          rw [h3, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  · rw [Set.mem_ofPred_eq] at hG
    obtain ⟨F, hF, hFc, hFr⟩ := rand_greedy hρB M₀ (K.filter fun e => e ∈ G.edgeSet)
    have hcut : ∀ x y, G.Adj x y → s(x, y) ∈ K → (cut cls (G₀ ⊔ G)).Adj x y := fun x y h h' =>
      ⟨Or.inr h, ((mem_filter.1 h').2 : (cut cls (⊤ : SimpleGraph V)).Adj x y).2⟩
    have h2 := hρk (cut cls (G₀ ⊔ G)) (cut cls G₀) (M₀ ∪ F) (N / 4) (by omega) (fun e he => by
      rcases mem_union.1 he with he | he
      · have he := (mem_filter.1 he).2
        induction e with
        | _ x y => exact ⟨Or.inl he.1, he.2⟩
      · have he := mem_filter.1 (hF he)
        induction e with
        | _ x y => exact hcut x y he.2 he.1)
      (fun e he => mem_union_left _ (mem_filter.2 ⟨mem_univ _, he⟩)) hG
      (fun U hU h0 h4 => hexp U hU h0 (by omega))
    have h3 : (Z.sym2.filter fun e => ¬ e.IsDiag ∧ e ∉ M₀ ∪ F ∧
        ρ (M₀ ∪ F) < ρ (insert e (M₀ ∪ F))).card ≤ (B F).card + N * q := by
      rw [← card_filter_add_card_filter_not (s := Z.sym2.filter fun e => ¬ e.IsDiag ∧
        e ∉ M₀ ∪ F ∧ ρ (M₀ ∪ F) < ρ (insert e (M₀ ∪ F)))
        (fun e => e ∈ (cut cls (⊤ : SimpleGraph V)).edgeSet)]
      refine add_le_add (card_le_card fun e he => ?_) (rand_class Z cls q hq _ fun e he => ?_)
      · obtain ⟨he, h5⟩ := mem_filter.1 he
        obtain ⟨he, h6⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨mem_filter.2 ⟨he, h5⟩, h6.2⟩
      · obtain ⟨he, h5⟩ := mem_filter.1 he
        obtain ⟨he, h6⟩ := mem_filter.1 he
        exact ⟨he, h6.1, h5⟩
    refine ⟨F, mem_filter.2 ⟨mem_powerset.2 (hF.trans (filter_subset _ _)), hFc, ?_⟩,
      fun e he => (mem_filter.1 (hF he)).2, fun e he he' => ?_⟩
    · have h4 : N ≤ 4 * (N / 4) + 3 := by omega
      have h5 : 1000 * (N * q) ≤ N * N := by nlinarith
      have h6 : 249 * N ≤ 1000 * (N / 4) := by omega
      have h7 := Nat.mul_le_mul h6 h6
      nlinarith
    · obtain ⟨h4, -, h5⟩ := mem_filter.1 he
      exact hFr e (mem_filter.2 ⟨h4, he'⟩) h5
  · obtain ⟨hF, hFc, hFB⟩ := mem_filter.1 hF
    rw [mem_powerset] at hF
    have h2 := pr_present_absent p F (B F) (disjoint_right.2 fun e he he' =>
      (mem_filter.1 he).2.1 (mem_union_right _ he')) (fun e he => hKd e (hF he))
      (fun e he => hKd e (mem_filter.1 he).1)
    refine h2.trans ?_
    have h3 : (1 - (p : ℝ)) ^ (B F).card ≤ Real.exp (-(p * N ^ 2 / 100)) := by
      calc _ ≤ Real.exp (-p) ^ (B F).card :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
        _ = Real.exp ((B F).card * -p) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h4 : (N ^ 2 : ℝ) ≤ 100 * (B F).card := by exact_mod_cast hFB
          have h5 := mul_le_mul_of_nonneg_left h4 hp0
          linarith
    have h4 : (p : ℝ) ^ F.card ≤ ((p : ℝ) * N) ^ (3 * N) * ((N : ℝ)⁻¹) ^ F.card := by
      calc _ = ((p : ℝ) * N) ^ F.card * ((N : ℝ)⁻¹) ^ F.card := by
            rw [← mul_pow, mul_assoc, mul_inv_cancel₀ hN0.ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (by positivity)
    calc _ ≤ (((p : ℝ) * N) ^ (3 * N) * ((N : ℝ)⁻¹) ^ F.card) * Real.exp (-(p * N ^ 2 / 100)) :=
          mul_le_mul h4 h3 (pow_nonneg (by linarith) _) (by positivity)
      _ = _ := by ring

omit [Fintype V] in
/-- Expanders of a fixed graph become traceable after adding random edges. -/
private theorem rf_boost [Finite V] (p : I) (G₀ : SimpleGraph V) (Ω : Finset V) (cls : V → V)
    (q z R : ℕ)
    (hz : 0 < z) (hR : Ω.card ≤ R * z)
    (hq : ∀ x ∈ Ω, (Ω.filter fun y => cls y = cls x).card ≤ q) (hqz : 1000 * (q + 1) ≤ z)
    (hp : 100 * (3 * Real.log (3 * p * z) + 2 * R + 10) ≤ p * z) (hp' : 300 ≤ (p : ℝ) * z) :
    Fail p {G | ∀ Z ⊆ Ω, z ≤ Z.card → Expander (cut cls G₀) Z → HamOn (cut cls (G₀ ⊔ G)) Z} ≤
      Real.exp (-z) := by
  classical
  have := Fintype.ofFinite V
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1 := rand_union p (Ω.powerset.filter fun Z => z ≤ Z.card ∧ Expander (cut cls G₀) Z)
    {G | ∀ Z ⊆ Ω, z ≤ Z.card → Expander (cut cls G₀) Z → HamOn (cut cls (G₀ ⊔ G)) Z}
    (fun Z => {G | HamOn (cut cls (G₀ ⊔ G)) Z}ᶜ) (fun _ => Real.exp (-(z * (2 * R + 9))))
    (fun G hG => ?_) (fun Z hZ => ?_)
  · refine h1.trans ?_
    calc _ ≤ ∑ _Z ∈ Ω.powerset, Real.exp (-(z * (2 * R + 9) : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => (Real.exp_pos _).le
      _ = 2 ^ Ω.card * Real.exp (-(z * (2 * R + 9) : ℝ)) := by
          rw [sum_const, card_powerset, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ Real.exp (R * z) * Real.exp (-(z * (2 * R + 9) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc (2 : ℝ) ^ Ω.card ≤ 2 ^ (R * z) := pow_le_pow_right₀ (by norm_num) hR
            _ ≤ Real.exp 1 ^ (R * z) :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
            _ = _ := by
                rw [← Real.exp_nat_mul]
                push_cast
                rw [mul_one]
      _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have : (0 : ℝ) ≤ R * z := by positivity
          nlinarith
  · rw [Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨Z, hZ, h2, h3, h4⟩ := hG
    exact ⟨Z, mem_filter.2 ⟨mem_powerset.2 hZ, h2, h3⟩, h4⟩
  · obtain ⟨hZ, h2, h3⟩ := mem_filter.1 hZ
    rw [mem_powerset] at hZ
    have h4 : (z : ℝ) ≤ Z.card := by exact_mod_cast h2
    have h5 : (p : ℝ) * z ≤ p * Z.card := mul_le_mul_of_nonneg_left h4 hp0
    refine (rand_boost_one p G₀ Z cls q (fun x hx => (card_le_card
      (filter_subset_filter _ hZ)).trans (hq x (hZ hx))) (hqz.trans h2) (by linarith) h3).trans
      (Real.exp_le_exp.2 ?_)
    set N : ℝ := (Z.card : ℝ) with hN
    have hN0 : 0 < N := by linarith
    have h6 : Real.log (p * N) ≤ Real.log (3 * p * z) + (N / z - 1) := by
      have h7 : (p : ℝ) * N = p * z * (N / z) := by field_simp
      have h8 : 0 < N / z := by positivity
      rw [h7, Real.log_mul (by linarith) h8.ne']
      exact add_le_add (Real.log_le_log (by linarith) (by linarith))
        (Real.log_le_sub_one_of_pos h8)
    have h7 : (p : ℝ) * N = p * z + p * z * (N / z - 1) := by field_simp; ring
    have h8 : 0 ≤ N / z - 1 := by
      rw [sub_nonneg, one_le_div hz0]
      exact h4
    have h9 : 300 * (N / z - 1) ≤ p * z * (N / z - 1) := mul_le_mul_of_nonneg_right hp' h8
    have h10 : 3 * Real.log (p * N) + 1 - p * N / 100 ≤ -(2 * R + 9) := by linarith
    have h11 := mul_le_mul_of_nonneg_left h10 hN0.le
    have h12 : z * (2 * R + 9) ≤ N * (2 * R + 9) := mul_le_mul_of_nonneg_right h4 (by positivity)
    nlinarith

end
end RandCPart

/-! ### Growing rooted trees -/

section EmbedAPart
open Finset Filter

/-- A depth function from any function that decreases along `par`. -/
private lemma emb_depth {S : Type*} {t : S} {par : S → S} (d : S → ℕ)
    (h : ∀ x, x ≠ t → d (par x) < d x) :
    ∃ dep : S → ℕ, ∀ x, x ≠ t → dep x = dep (par x) + 1 := by
  classical
  have hex : ∀ N x, d x ≤ N → ∃ j, par^[j] x = t := by
    intro N
    induction N with
    | zero =>
      intro x hx
      by_contra hc
      have := h x fun h => hc ⟨0, h⟩
      omega
    | succ N ih =>
      intro x hx
      by_cases hxt : x = t
      · exact ⟨0, hxt⟩
      · obtain ⟨j, hj⟩ := ih (par x) (by have := h x hxt; omega)
        exact ⟨j + 1, hj⟩
  have hex' := fun x => hex _ x le_rfl
  exact ⟨fun x => Nat.find (hex' x), fun x hx => Nat.find_comp_succ (hex' x) (hex' (par x)) hx⟩

/-- Growing a rooted tree from an occupied root. -/
private lemma emb_grow {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} {m d D Δ : ℕ} {A : Finset V} {s : V} {t : S} {par : S → S} {dep : S → ℕ}
    (hdep : ∀ x, x ≠ t → dep x = dep (par x) + 1)
    (hdeg : ∀ x, (univ.filter fun y => y ≠ t ∧ par y = x).card ≤ Δ)
    (hm : 0 < m) (hG : Joined G m) (hE : Ext G m A (fun _ => d)) (hs : s ∈ A) (hD : D + Δ ≤ d)
    (hroom : A.card + Fintype.card S + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ φ : S → V, Function.Injective φ ∧ φ t = s ∧ (∀ x, x ≠ t → φ x ∉ A) ∧
      (∀ x, x ≠ t → G.Adj (φ (par x)) (φ x)) ∧ Ext G m (A ∪ univ.image φ) (fun _ => D) := by
  have key : ∀ X : Finset S, t ∉ X → (∀ x ∈ X, par x = t ∨ par x ∈ X) →
      ∃ φ : S → V, φ t = s ∧ (∀ x ∈ X, φ x ∉ A) ∧ Set.InjOn φ X ∧
        (∀ x ∈ X, G.Adj (φ (par x)) (φ x)) ∧
        Ext G m (A ∪ X.image φ) (fun v => d - (X.filter fun y => φ (par y) = v).card) := by
    intro X
    induction X using Finset.induction_on_max_value dep with
    | empty => exact fun _ _ => ⟨fun _ => s, rfl, by simp, by simp, by simp, by simpa using hE⟩
    | insert a X ha hmax ih =>
      intro htX hcl
      simp only [mem_insert, not_or] at htX
      have hat : a ≠ t := Ne.symm htX.1
      have hpa : ∀ y ∈ insert a X, par y ≠ a := by
        intro y hy h
        have hyt : y ≠ t := by
          rintro rfl
          simp [htX.1, htX.2] at hy
        have h1 := hdep y hyt
        rw [h] at h1
        rcases mem_insert.1 hy with rfl | hy
        · omega
        · have := hmax y hy
          omega
      obtain ⟨φ, h0, hA, hinj, hadj, hE'⟩ := ih htX.2 fun x hx => by
        have := hcl x (mem_insert_of_mem hx)
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (mem_of_mem_insert_of_ne h (hpa x (mem_insert_of_mem hx)))
      have hinj' : ∀ x y, (x = t ∨ x ∈ X) → (y = t ∨ y ∈ X) → φ x = φ y → x = y := by
        rintro x y (rfl | hx) (rfl | hy) h
        · rfl
        · exact absurd hs (by rw [← h0, h]; exact hA y hy)
        · exact absurd hs (by rw [← h0, ← h]; exact hA x hx)
        · exact hinj hx hy h
      have hpX : ∀ y ∈ insert a X, par y = t ∨ par y ∈ X := by
        intro y hy
        rcases hcl y hy with h | h
        · exact Or.inl h
        · exact Or.inr (mem_of_mem_insert_of_ne h (hpa y hy))
      have hc : (X.filter fun y => φ (par y) = φ (par a)).card + 1 ≤ Δ := by
        refine le_trans ?_ (hdeg (par a))
        rw [← card_insert_of_notMem (a := a) (by simp [ha])]
        refine card_le_card fun y hy => ?_
        rcases mem_insert.1 hy with rfl | hy
        · simp [hat]
        · rw [mem_filter] at hy
          have h1 := hinj' _ _ (hpX y (mem_insert_of_mem hy.1)) (hpX a (mem_insert_self a X)) hy.2
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => htX.2 (h ▸ hy.1), h1⟩
      have hXS : X.card + 1 ≤ Fintype.card S := by
        rw [← card_insert_of_notMem ha]
        exact card_le_univ _
      have hcA : (A ∪ X.image φ).card ≤ A.card + X.card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      obtain ⟨y, hy1, hy2, hy3⟩ := hE'.add_leaf hG hm (d := d) (fun x => Nat.sub_le _ _)
        (s := φ (par a)) (by omega) (by omega)
      rw [mem_union, not_or] at hy2
      have hup : ∀ x, x ≠ a → Function.update φ a y x = φ x := fun x hx =>
        Function.update_of_ne hx _ _
      have hupX : ∀ x ∈ X, Function.update φ a y x = φ x := fun x hx =>
        hup x fun h => ha (by rwa [h] at hx)
      have hupa : Function.update φ a y a = y := Function.update_self _ _ _
      have himg : (insert a X).image (Function.update φ a y) = insert y (X.image φ) := by
        rw [image_insert, hupa, image_congr fun x hx => hupX x hx]
      refine ⟨Function.update φ a y, by rw [hup t hat.symm, h0], ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · rw [hupa]; exact hy2.1
        · rw [hupX x hx]; exact hA x hx
      · intro x hx x' hx' h
        rcases mem_insert.1 (mem_coe.1 hx) with hxa | hx1 <;>
          rcases mem_insert.1 (mem_coe.1 hx') with hxa' | hx1'
        · rw [hxa, hxa']
        · rw [hxa, hupa, hupX x' hx1'] at h
          exact absurd (mem_image_of_mem φ hx1') (h ▸ hy2.2)
        · rw [hxa', hupa, hupX x hx1] at h
          exact absurd (mem_image_of_mem φ hx1) (h ▸ hy2.2)
        · rw [hupX x hx1, hupX x' hx1'] at h
          exact hinj hx1 hx1' h
      · intro x hx
        rw [hup _ (hpa x hx)]
        rcases mem_insert.1 hx with rfl | hx
        · rw [hupa]; exact hy1
        · rw [hupX x hx]; exact hadj x hx
      · rw [himg, union_insert]
        refine hy3.mono le_rfl fun v => ?_
        have h1 : (insert a X).filter (fun z => Function.update φ a y (par z) = v) =
            (insert a X).filter (fun z => φ (par z) = v) :=
          filter_congr fun z hz => by rw [hup _ (hpa z hz)]
        rw [h1, filter_insert]
        by_cases hv : φ (par a) = v
        · subst hv
          rw [Function.update_self, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            card_insert_of_notMem (by simp [ha])]
          omega
        · rw [Function.update_of_ne (Ne.symm hv), ite_eq_right_of_eq_false _ _ (eq_false hv)]
  obtain ⟨φ, h0, hA, hinj, hadj, hE'⟩ := key (univ.erase t) (by simp) fun x _ => by
    by_cases h : par x = t
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  have hA' : ∀ x, x ≠ t → φ x ∉ A := fun x hx => hA x (by simp [hx])
  have hinj' : Function.Injective φ := by
    intro x y h
    by_cases hx : x = t <;> by_cases hy : y = t
    · rw [hx, hy]
    · exact absurd hs (by rw [← h0, ← hx, h]; exact hA' y hy)
    · exact absurd hs (by rw [← h0, ← hy, ← h]; exact hA' x hx)
    · exact hinj (by simp [hx]) (by simp [hy]) h
  refine ⟨φ, hinj', h0, hA', fun x hx => hadj x (by simp [hx]), ?_⟩
  have himg : A ∪ univ.image φ = A ∪ (univ.erase t).image φ := by
    ext v
    simp only [mem_union, mem_image, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro (h | ⟨x, rfl⟩)
      · exact Or.inl h
      · by_cases hx : x = t
        · exact Or.inl (by rw [hx, h0]; exact hs)
        · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (h | ⟨x, _, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, rfl⟩
  rw [himg]
  refine hE'.mono le_rfl fun v => ?_
  have hc : ((univ.erase t).filter fun y => φ (par y) = v).card ≤ Δ := by
    by_cases hv : ∃ x, φ x = v
    · obtain ⟨x, rfl⟩ := hv
      refine le_trans (card_le_card fun y hy => ?_) (hdeg x)
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and] at hy ⊢
      exact ⟨hy.1, hinj' hy.2⟩
    · rw [filter_false_of_mem fun y _ h => hv ⟨_, h⟩]
      simp
  omega

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One new leaf at every vertex of `P`. -/
private lemma emb_leaves {G : SimpleGraph V} {m d : ℕ} {A : Finset V} {r : V → ℕ} (h : Ext G m A r)
    (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (P : Finset V) (hP : ∀ x ∈ P, 0 < r x)
    (hroom : A.card + P.card + 2 * d * m + 3 * m ≤ Fintype.card V) :
    ∃ l : V → V, Set.InjOn l P ∧ (∀ x ∈ P, G.Adj x (l x) ∧ l x ∉ A) ∧
      Ext G m (A ∪ P.image l) (fun x => r x - if x ∈ P then 1 else 0) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp, by simpa using h⟩
  | insert a P ha ih =>
    rw [card_insert_of_notMem ha] at hroom
    obtain ⟨l, h1, h2, h3⟩ := ih (fun x hx => hP x (mem_insert_of_mem hx)) (by omega)
    have hcA : (A ∪ P.image l).card ≤ A.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    obtain ⟨y, hy1, hy2, hy3⟩ := h3.add_leaf hG hm (d := d) (fun x => (Nat.sub_le _ _).trans (hd x))
      (s := a) (by simpa [ha] using hP a (mem_insert_self a P)) (by omega)
    rw [mem_union, not_or] at hy2
    have hupX : ∀ x ∈ P, Function.update l a y x = l x := fun x hx =>
      Function.update_of_ne (fun h => ha (by rwa [h] at hx)) _ _
    have hupa : Function.update l a y a = y := Function.update_self _ _ _
    have himg : (insert a P).image (Function.update l a y) = insert y (P.image l) := by
      rw [image_insert, hupa, image_congr fun x hx => hupX x hx]
    refine ⟨Function.update l a y, ?_, ?_, ?_⟩
    · intro x hx x' hx' h
      rcases mem_insert.1 (mem_coe.1 hx) with hxa | hx1 <;>
        rcases mem_insert.1 (mem_coe.1 hx') with hxa' | hx1'
      · rw [hxa, hxa']
      · rw [hxa, hupa, hupX x' hx1'] at h
        exact absurd (mem_image_of_mem l hx1') (h ▸ hy2.2)
      · rw [hxa', hupa, hupX x hx1] at h
        exact absurd (mem_image_of_mem l hx1) (h ▸ hy2.2)
      · rw [hupX x hx1, hupX x' hx1'] at h
        exact h1 hx1 hx1' h
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · rw [hupa]; exact ⟨hy1, hy2.1⟩
      · rw [hupX x hx]; exact h2 x hx
    · rw [himg, union_insert]
      refine hy3.mono le_rfl fun v => ?_
      by_cases hv : v = a
      · subst hv
        simp [ha]
      · rw [Function.update_of_ne hv]
        simp [hv]

omit [Fintype V] [DecidableEq V] in
private lemma emb_route_append {G : SimpleGraph V} {a b c : V} {l l' : List V} (h : Route G a c l)
    (h' : Route G c b l') : Route G a b (l ++ c :: l') := by
  unfold Route at *
  have : a :: (l ++ c :: l' ++ [b]) = (a :: l) ++ c :: (l' ++ [b]) := by simp
  rw [this, List.isChain_split]
  exact ⟨by simpa using h, h'⟩

omit [Fintype V] [DecidableEq V] in
private lemma emb_route_mono {G G' : SimpleGraph V} (hG : G ≤ G') {a b : V} {l : List V}
    (h : Route G a b l) : Route G' a b l :=
  List.IsChain.imp (fun _ _ h => hG h) h

end
end EmbedAPart

/-! ### The reduced tree -/

section EmbedBPart
open Finset Filter

section
variable {W : Type*} [Fintype W] [DecidableEq W] {Δ k : ℕ} {t : W} {par : W → W} {dep : W → ℕ}
  {D3 : Finset W} {ι : Type*} [Fintype ι] {β : ι → ℕ → W} {Q : Finset W} {lf : W → W}

/-- The interiors of the bare paths. -/
private def embInt (k : ℕ) (β : ι → ℕ → W) : Finset W :=
  univ.image fun p : ι × Fin (k - 1) => β p.1 (p.2 + 1)

/-- The vertices of the reduced tree. -/
private def embS (k : ℕ) (D3 : Finset W) (β : ι → ℕ → W) (Q : Finset W) (lf : W → W) : Finset W :=
  univ \ (D3 ∪ embInt k β ∪ Q.image lf)

omit [Fintype W] in
private lemma mem_embInt {x : W} : x ∈ embInt k β ↔ ∃ i j, 0 < j ∧ j < k ∧ x = β i j := by
  simp only [embInt, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, j + 1, by omega, by have := j.2; omega, rfl⟩
  · rintro ⟨i, j, h0, h1, rfl⟩
    exact ⟨i, ⟨j - 1, by omega⟩, by simp only [Nat.sub_add_cancel h0]⟩

private lemma mem_embS {x : W} : x ∈ embS k D3 β Q lf ↔
    x ∉ D3 ∧ (∀ i j, 0 < j → j < k → x ≠ β i j) ∧ ∀ q ∈ Q, x ≠ lf q := by
  simp only [embS, Finset.mem_sdiff, mem_univ, true_and, mem_union, not_or, mem_embInt, mem_image,
    not_exists, not_and, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q hq h => h3 q hq h.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q hq h => h3 q hq h.symm⟩

private lemma emb_cases (k : ℕ) (D3 : Finset W) (β : ι → ℕ → W) (Q : Finset W) (lf : W → W) (x : W)
    :
    x ∈ embS k D3 β Q lf ∨ (∃ i j, 0 < j ∧ j < k ∧ x = β i j) ∨ (∃ q ∈ Q, x = lf q) ∨ x ∈ D3 := by
  by_contra hc
  simp only [not_or, mem_embS, not_and] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact h1 h4 (fun i j h h' e => h2 ⟨i, j, h, h', e⟩) fun q hq e => h3 ⟨q, hq, e⟩

variable (hS : Shape Δ k t par dep D3 β Q lf)
include hS

omit [Fintype ι] in
/-- A leaf `lf q` lies on no bare path. -/
private lemma emb_lf_ne {q : W} (hq : q ∈ Q) (i : ι) {j : ℕ} (hj : j ≤ k) : lf q ≠ β i j := by
  intro h
  rcases hj.lt_or_eq with hj | rfl
  · exact hS.lf_leaf q hq (β i (j + 1)) (hS.beta_notMem i (j + 1) hj).1
      ((hS.beta_par i j hj).trans h.symm)
  · obtain ⟨x, hx, hx'⟩ := hS.beta_last i
    exact hS.lf_leaf q hq x hx (hx'.trans h.symm)

omit [Fintype ι] in
private lemma emb_lf_inj {q q' : W} (hq : q ∈ Q) (hq' : q' ∈ Q) (h : lf q = lf q') : q = q' := by
  rw [← (hS.lf_par q hq).2, ← (hS.lf_par q' hq').2, h]

private lemma emb_t_mem : t ∈ embS k D3 β Q lf :=
  mem_embS.2 ⟨hS.t_notMem, fun i j _ h => (hS.beta_notMem i j h.le).1.symm,
    fun q hq => (hS.lf_par q hq).1.symm⟩

private lemma emb_Q_mem {q : W} (hq : q ∈ Q) : q ∈ embS k D3 β Q lf := by
  refine mem_embS.2 ⟨(hS.Q_notMem q hq).2.1, ?_, ?_⟩
  · rintro i j _ hj rfl
    exact emb_lf_ne hS hq i hj
      (hS.beta_child i j hj _ (hS.lf_par _ hq).1 (hS.lf_par _ hq).2)
  · intro q' hq' h
    exact hS.lf_leaf q' hq' (lf q) (hS.lf_par q hq).1 ((hS.lf_par q hq).2.trans h)

private lemma emb_beta_mem (i : ι) {j : ℕ} (hj : j = 0 ∨ j = k) : β i j ∈ embS k D3 β Q lf := by
  have hjk : j ≤ k := by omega
  refine mem_embS.2 ⟨(hS.beta_notMem i j hjk).2, ?_, fun q hq => (emb_lf_ne hS hq i hjk).symm⟩
  intro i' j' h0 h1 h
  have := (hS.beta_inj i j i' j' hjk h1.le h).2
  omega

/-- The parent of a vertex of the reduced tree other than `β i k` is in the reduced tree. -/
private lemma emb_par_mem {x : W} (hx : x ∈ embS k D3 β Q lf) (hxt : x ≠ t) (hxk : ∀ i, x ≠ β i k) :
    par x ∈ embS k D3 β Q lf := by
  obtain ⟨h1, h2, _⟩ := mem_embS.1 hx
  refine mem_embS.2 ⟨hS.up x h1 hxt, ?_, fun q hq => hS.lf_leaf q hq x hxt⟩
  intro i j h0 hj h
  have h4 := hS.beta_child i j hj x hxt h
  rcases (Nat.succ_le_iff.2 hj).lt_or_eq with h5 | h5
  · exact h2 i (j + 1) (by omega) h5 h4
  · exact hxk i (by rw [h4, ← h5])

omit [Fintype ι] in
private lemma emb_dep_beta (i : ι) {j : ℕ} (hj : j ≤ k) : dep (β i j) = dep (β i 0) + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hS.dep_par _ (hS.beta_notMem i _ hj).1, hS.beta_par i j hj, ih (by omega)]
    rfl

private lemma emb_card : (embS k D3 β Q lf).card + D3.card + (k - 1) * Fintype.card ι + Q.card =
    Fintype.card W := by
  have h1 : (embInt k β).card = (k - 1) * Fintype.card ι := by
    rw [embInt, card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have := hS.beta_inj i (j + 1) i' (j' + 1) (by have := j.2; omega) (by have := j'.2; omega) h
    ext
    · simp [this.1]
    · simpa using this.2
  have h2 : (Q.image lf).card = Q.card := card_image_of_injOn fun q hq q' hq' h =>
    emb_lf_inj hS hq hq' h
  have h3 : Disjoint D3 (embInt k β) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, j, _, hj, rfl⟩ := mem_embInt.1 hx'
    exact (hS.beta_notMem i j hj.le).2 hx
  have h4 : Disjoint (D3 ∪ embInt k β) (Q.image lf) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx'
    rcases mem_union.1 hx with hx | hx
    · exact (hS.Q_notMem q hq).2.2 hx
    · obtain ⟨i, j, _, hj, h⟩ := mem_embInt.1 hx
      exact emb_lf_ne hS hq i hj.le h
  have h5 := card_sdiff_add_card_eq_card (subset_univ (D3 ∪ embInt k β ∪ Q.image lf))
  rw [card_union_of_disjoint h4, card_union_of_disjoint h3, h1, h2, card_univ] at h5
  rw [embS]
  omega

/-- The reduced tree. -/
private lemma emb_reduced (hk : 2 ≤ k) :
    ∃ (par' : {x // x ∈ embS k D3 β Q lf} → {x // x ∈ embS k D3 β Q lf})
      (d : {x // x ∈ embS k D3 β Q lf} → ℕ),
      (∀ x, x ≠ ⟨t, emb_t_mem hS⟩ → d (par' x) < d x) ∧
      (∀ x, (univ.filter fun y => y ≠ ⟨t, emb_t_mem hS⟩ ∧ par' y = x).card ≤ Δ) ∧
      ∀ x : {x // x ∈ embS k D3 β Q lf}, x ≠ ⟨t, emb_t_mem hS⟩ → (∀ i, (x : W) ≠ β i k) →
        (par' x : W) = par x := by
  have hex : ∀ x : {x // x ∈ embS k D3 β Q lf}, ∃ y : {x // x ∈ embS k D3 β Q lf},
      (∀ i, (x : W) = β i k → (y : W) = β i 0) ∧
      (x ≠ ⟨t, emb_t_mem hS⟩ → (∀ i, (x : W) ≠ β i k) → (y : W) = par x) := by
    intro x
    by_cases h : ∃ i, (x : W) = β i k
    · obtain ⟨i, hi⟩ := h
      refine ⟨⟨β i 0, emb_beta_mem hS i (Or.inl rfl)⟩, fun i' hi' => ?_, fun _ h => absurd hi (h i)⟩
      rw [(hS.beta_inj i k i' k le_rfl le_rfl (hi.symm.trans hi')).1]
    · push Not at h
      by_cases hxt : x = ⟨t, emb_t_mem hS⟩
      · exact ⟨x, fun i hi => absurd hi (h i), fun h' => absurd hxt h'⟩
      · exact ⟨⟨par x, emb_par_mem hS x.2 (fun h' => hxt (Subtype.ext h')) h⟩,
          fun i hi => absurd hi (h i), fun _ _ => rfl⟩
  choose par' h1 h2 using hex
  refine ⟨par', fun x => dep x, fun x hx => ?_, fun x => ?_, h2⟩
  · by_cases h : ∃ i, (x : W) = β i k
    · obtain ⟨i, hi⟩ := h
      change dep (par' x) < dep x
      rw [h1 x i hi, hi, emb_dep_beta hS i le_rfl]
      omega
    · push Not at h
      change dep (par' x) < dep x
      rw [h2 x hx h, hS.dep_par x fun h' => hx (Subtype.ext h')]
      omega
  · by_cases h : ∃ i, (x : W) = β i 0
    · obtain ⟨i, hi⟩ := h
      have h3 : 1 ≤ Δ := by
        refine le_trans ?_ (hS.deg (β i 0))
        rw [Nat.succ_le_iff, card_pos]
        exact ⟨β i 1, by simpa using
          ⟨(hS.beta_notMem i 1 (by omega)).1, hS.beta_par i 0 (by omega)⟩⟩
      refine le_trans (card_le_card (t := {⟨β i k, emb_beta_mem hS i (Or.inr rfl)⟩})
        fun y hy => ?_) (by simpa using h3)
      simp only [mem_filter, mem_univ, true_and] at hy
      rw [mem_singleton]
      by_cases hy' : ∃ i', (y : W) = β i' k
      · obtain ⟨i', hi'⟩ := hy'
        have h4 := h1 y i' hi'
        rw [hy.2, hi] at h4
        have h5 := (hS.beta_inj i 0 i' 0 (by omega) (by omega) h4).1
        subst h5
        exact Subtype.ext hi'
      · push Not at hy'
        have h4 := h2 y hy.1 hy'
        rw [hy.2, hi] at h4
        have h5 := hS.beta_child i 0 (by omega) y (fun h' => hy.1 (Subtype.ext h')) h4.symm
        exact absurd h5 ((mem_embS.1 y.2).2.1 i 1 (by omega) (by omega))
    · push Not at h
      refine le_trans ?_ (hS.deg x)
      refine card_le_card_of_injOn (fun y => (y : W)) (fun y hy => ?_)
        fun y _ y' _ h => Subtype.ext h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      refine ⟨fun h' => hy.1 (Subtype.ext h'), ?_⟩
      have hy' : ∀ i, (y : W) ≠ β i k := fun i hi => h i (by rw [← hy.2, h1 y i hi])
      rw [← h2 y hy.1 hy', hy.2]

/-- Putting an embedding of the tree together from its four parts. -/
private lemma emb_glue {V : Type*} {G : SimpleGraph V} (hk : 2 ≤ k) (φ : W → V) (P : ι → List V)
    (L ψ : W → V) (hφ : Set.InjOn φ (embS k D3 β Q lf))
    (hφa : ∀ x ∈ embS k D3 β Q lf, x ≠ t → (∀ i, x ≠ β i k) → G.Adj (φ (par x)) (φ x))
    (hPl : ∀ i, (P i).length = k - 1) (hPn : ∀ i, (P i).Nodup)
    (hPd : ∀ i j, i ≠ j → (P i).Disjoint (P j))
    (hPr : ∀ i, Route G (φ (β i 0)) (φ (β i k)) (P i))
    (hL : Set.InjOn L Q) (hLa : ∀ q ∈ Q, G.Adj (φ q) (L q))
    (hψ : Set.InjOn ψ D3)
    (hψa : ∀ x ∈ D3, G.Adj (if par x = t then φ t else ψ (par x)) (ψ x))
    (d1 : ∀ x ∈ embS k D3 β Q lf, ∀ i, φ x ∉ P i)
    (d2 : ∀ x ∈ embS k D3 β Q lf, ∀ q ∈ Q, φ x ≠ L q)
    (d3 : ∀ x ∈ embS k D3 β Q lf, ∀ y ∈ D3, φ x ≠ ψ y)
    (d4 : ∀ q ∈ Q, ∀ i, L q ∉ P i) (d5 : ∀ q ∈ Q, ∀ y ∈ D3, L q ≠ ψ y)
    (d6 : ∀ y ∈ D3, ∀ i, ψ y ∉ P i) : TreeIn G t par := by
  -- the images of the vertices on the bare paths
  have hB : ∀ i j, 0 < j → j < k → ∃ v, (P i)[j - 1]? = some v := by
    intro i j h0 h1
    have : j - 1 < (P i).length := by rw [hPl]; omega
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have hex : ∀ x : W, ∃ v : V, (x ∈ embS k D3 β Q lf → v = φ x) ∧
      (∀ i j, 0 < j → j < k → x = β i j → (P i)[j - 1]? = some v) ∧
      (∀ q ∈ Q, x = lf q → v = L q) ∧ (x ∈ D3 → v = ψ x) := by
    intro x
    by_cases h1 : x ∈ embS k D3 β Q lf
    · obtain ⟨a, b, c⟩ := mem_embS.1 h1
      exact ⟨φ x, fun _ => rfl, fun i j h h' e => absurd e (b i j h h'),
        fun q hq e => absurd e (c q hq), fun h => absurd h a⟩
    by_cases h2 : ∃ i j, 0 < j ∧ j < k ∧ x = β i j
    · obtain ⟨i, j, h0, hj, rfl⟩ := h2
      obtain ⟨v, hv⟩ := hB i j h0 hj
      refine ⟨v, fun h => absurd h h1, fun i' j' h0' hj' e => ?_,
        fun q hq e => absurd e.symm (emb_lf_ne hS hq i hj.le),
        fun h => absurd h (hS.beta_notMem i j hj.le).2⟩
      obtain ⟨rfl, rfl⟩ := hS.beta_inj i j i' j' hj.le hj'.le e
      exact hv
    by_cases h3 : ∃ q ∈ Q, x = lf q
    · obtain ⟨q, hq, rfl⟩ := h3
      refine ⟨L q, fun h => absurd h h1, fun i j h0 hj e => absurd ⟨i, j, h0, hj, e⟩ h2,
        fun q' hq' e => ?_, fun h => absurd h (hS.Q_notMem q hq).2.2⟩
      rw [emb_lf_inj hS hq hq' e]
    · exact ⟨ψ x, fun h => absurd h h1, fun i j h0 hj e => absurd ⟨i, j, h0, hj, e⟩ h2,
        fun q hq e => absurd ⟨q, hq, e⟩ h3, fun _ => rfl⟩
  choose Ψ h1 h2 h3 h4 using hex
  have hmemP : ∀ i j, 0 < j → j < k → Ψ (β i j) ∈ P i := fun i j h0 hj =>
    List.mem_of_getElem? (h2 _ i j h0 hj rfl)
  -- the vertices of a whole bare path
  have hfull : ∀ i j, j ≤ k →
      (φ (β i 0) :: (P i ++ [φ (β i k)]))[j]? = some (Ψ (β i j)) := by
    intro i j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [h1 _ (emb_beta_mem hS i (Or.inl rfl))]
      rfl
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getElem?_cons_succ]
    rcases hj.lt_or_eq with hj | rfl
    · rw [List.getElem?_append_left (by rw [hPl]; omega)]
      exact h2 _ i (j + 1) h0 hj rfl
    · rw [List.getElem?_append_right (by rw [hPl]; omega), hPl,
        h1 _ (emb_beta_mem hS i (Or.inr rfl))]
      simp
  have hpath : ∀ i j, j < k → G.Adj (Ψ (β i j)) (Ψ (β i (j + 1))) := by
    intro i j hj
    have e1 := hfull i j hj.le
    have e2 := hfull i (j + 1) hj
    have hc := hPr i
    rw [Route, List.isChain_iff_getElem] at hc
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 e1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 e2
    have := hc j l2
    rwa [e1, e2] at this
  refine ⟨Ψ, ?_, ?_⟩
  · -- injectivity
    have key : ∀ x y, Ψ x = Ψ y → x ∈ embS k D3 β Q lf ∨ ((∃ i j, 0 < j ∧ j < k ∧ x = β i j) ∧
        y ∉ embS k D3 β Q lf) ∨ ((∃ q ∈ Q, x = lf q) ∧ y ∉ embS k D3 β Q lf ∧
        ¬ ∃ i j, 0 < j ∧ j < k ∧ y = β i j) ∨ (x ∈ D3 ∧ y ∈ D3) → x = y := by
      rintro x y h (hx | ⟨⟨i, j, h0, hj, rfl⟩, hy⟩ | ⟨⟨q, hq, rfl⟩, hy, hy'⟩ | ⟨hx, hy⟩)
      · rw [h1 x hx] at h
        rcases emb_cases k D3 β Q lf y with hy | ⟨i, j, h0, hj, rfl⟩ | ⟨q, hq, rfl⟩ | hy
        · rw [h1 y hy] at h
          exact hφ hx hy h
        · exact absurd (h ▸ hmemP i j h0 hj) (d1 x hx i)
        · exact absurd (h.trans (h3 _ q hq rfl)) (d2 x hx q hq)
        · exact absurd (h.trans (h4 _ hy)) (d3 x hx y hy)
      · rcases emb_cases k D3 β Q lf y with hy' | ⟨i', j', h0', hj', rfl⟩ | ⟨q, hq, rfl⟩ | hy'
        · exact absurd hy' hy
        · have e1 := h2 _ i j h0 hj rfl
          have e2 := h2 _ i' j' h0' hj' rfl
          by_cases hi : i = i'
          · subst hi
            rw [h, ← e2] at e1
            have := (List.Nodup.getElem?_inj (by rw [hPl]; omega) (hPn i)).1 e1
            have : j = j' := by omega
            rw [this]
          · exact absurd (hmemP i' j' h0' hj') fun h' =>
              hPd i i' hi (hmemP i j h0 hj) (by rw [h]; exact h')
        · exact absurd (hmemP i j h0 hj) (by rw [h, h3 _ q hq rfl]; exact d4 q hq i)
        · exact absurd (hmemP i j h0 hj) (by rw [h, h4 _ hy']; exact d6 y hy' i)
      · rw [h3 _ q hq rfl] at h
        rcases emb_cases k D3 β Q lf y with hy1 | hy1 | ⟨q', hq', rfl⟩ | hy1
        · exact absurd hy1 hy
        · exact absurd hy1 hy'
        · rw [h3 _ q' hq' rfl] at h
          rw [hL hq hq' h]
        · exact absurd (h.trans (h4 _ hy1)) (d5 q hq y hy1)
      · rw [h4 x hx, h4 y hy] at h
        exact hψ hx hy h
    intro x y h
    have hx := emb_cases k D3 β Q lf x
    have hy := emb_cases k D3 β Q lf y
    by_cases x1 : x ∈ embS k D3 β Q lf
    · exact key x y h (Or.inl x1)
    by_cases y1 : y ∈ embS k D3 β Q lf
    · exact (key y x h.symm (Or.inl y1)).symm
    by_cases x2 : ∃ i j, 0 < j ∧ j < k ∧ x = β i j
    · exact key x y h (Or.inr (Or.inl ⟨x2, y1⟩))
    by_cases y2 : ∃ i j, 0 < j ∧ j < k ∧ y = β i j
    · exact (key y x h.symm (Or.inr (Or.inl ⟨y2, x1⟩))).symm
    by_cases x3 : ∃ q ∈ Q, x = lf q
    · exact key x y h (Or.inr (Or.inr (Or.inl ⟨x3, y1, y2⟩)))
    by_cases y3 : ∃ q ∈ Q, y = lf q
    · exact (key y x h.symm (Or.inr (Or.inr (Or.inl ⟨y3, x1, x2⟩)))).symm
    exact key x y h (Or.inr (Or.inr (Or.inr ⟨((hx.resolve_left x1).resolve_left x2).resolve_left x3,
      ((hy.resolve_left y1).resolve_left y2).resolve_left y3⟩)))
  · -- adjacency
    intro x hxt
    rcases emb_cases k D3 β Q lf x with hx | ⟨i, j, h0, hj, rfl⟩ | ⟨q, hq, rfl⟩ | hx
    · by_cases h : ∃ i, x = β i k
      · obtain ⟨i, rfl⟩ := h
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hS.beta_par i j (by omega)]
        exact hpath i j (by omega)
      · push Not at h
        rw [h1 x hx, h1 _ (emb_par_mem hS hx hxt h)]
        exact hφa x hx hxt h
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hS.beta_par i j (by omega)]
      exact hpath i j (by omega)
    · rw [(hS.lf_par q hq).2, h3 _ q hq rfl, h1 q (emb_Q_mem hS hq)]
      exact hLa q hq
    · have := hψa x hx
      rw [h4 x hx]
      rcases hS.down x hx with h | h
      · simp only [h, ite_true] at this
        rwa [h, h1 t (emb_t_mem hS)]
      · have h' : par x ≠ t := fun e => hS.t_notMem (e ▸ h)
        simp only [h', ite_false] at this
        rwa [h4 _ h]

end
end EmbedBPart

/-! ### Restoring leaves and bare paths -/

section EmbedCPart
open Finset Filter
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma emb_cov_card {G : SimpleGraph V} {ι : Type*} [Fintype ι] {u v : ι → V}
    {mid : ι → List V}
    (h : RouteSys G u v mid) : (cov mid).card = ∑ i, (mid i).length := by
  classical
  rw [cov, card_biUnion]
  · exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (h.nodup i)
  · intro i _ j _ hij
    change Disjoint (mid i).toFinset (mid j).toFinset
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact h.disj i j hij (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')

omit [Fintype V] in
private lemma emb_mem_cov {ι : Type*} [Fintype ι] {mid : ι → List V} {x : V} :
    x ∈ cov mid ↔ ∃ i, x ∈ mid i := by
  simp [cov]

/-- `Ext.link_all` for an arbitrary finite index type and constant bounds on the capacities. -/
private lemma emb_link {G : SimpleGraph V} {m d D h c : ℕ} {A : Finset V} {r : V → ℕ}
    (hE : Ext G m A r) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 2 ≤ D)
    (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m) (hr : ∀ x, D ≤ r x) (hc : ∀ x, c + 1 ≤ r x)
    {J : Type*} [Fintype J] (a b : J → V)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : Function.Injective (Sum.elim a b))
    (q : J → ℕ) (hq : ∀ i, 2 * h ≤ q i)
    (hroom : A.card + ∑ i, q i + 12 * (d + D) * m ≤ Fintype.card V) :
    ∃ mid : J → List V, RouteSys G a b mid ∧ (∀ i, (mid i).length = q i) ∧
      Disjoint (cov mid) A ∧ Ext G m (A ∪ cov mid) (fun _ => c) := by
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  obtain ⟨mid, h1, h2, h3, r', h4, h5, h6, h7⟩ := hE.link_all hG hm hd hD hh hh'
    (fun x _ => hr x) (a ∘ e.symm) (b ∘ e.symm) (fun i => ha _) (fun i => hb _) (by
      have : Sum.elim (a ∘ e.symm) (b ∘ e.symm) = Sum.elim a b ∘ Sum.map e.symm e.symm := by
        ext x
        rcases x with x | x <;> rfl
      rw [this]
      exact hab.comp (e.symm.injective.sumMap e.symm.injective)) (fun i => hr _) (fun i => hr _)
    (q ∘ e.symm) (fun i => hq _) (by
      have : ∑ i, (q ∘ e.symm) i = ∑ i, q i := e.symm.sum_comp q
      rw [this]
      exact hroom)
  have hcov : cov (mid ∘ e) = cov mid := by
    ext x
    rw [emb_mem_cov, emb_mem_cov]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, by simpa using hi⟩
  refine ⟨mid ∘ e, ⟨fun i => ?_, fun i => h1.nodup _, fun i j hij => h1.disj _ _ fun h' =>
    hij (e.injective h')⟩, fun i => ?_, by rwa [hcov], ?_⟩
  · simpa using h1.route (e i)
  · simpa using h2 (e i)
  · rw [hcov]
    exact h4.mono le_rfl fun x => by
      have := h6 x
      have := hc x
      change c ≤ _
      omega

private lemma emb_ext_nbIn {G : SimpleGraph V} {m c : ℕ} {A : Finset V} :
    Ext G m A (fun _ => c) ↔
      ∀ U : Finset V, U.card ≤ 2 * m → c * U.card ≤ (nbIn G U (univ \ A)).card := by
  have h : ∀ U, nb G U \ A = nbIn G U (univ \ A) := by
    intro U
    ext y
    simp only [Finset.mem_sdiff, mem_nb, mem_nbIn, mem_univ, true_and]
    tauto
  unfold Ext
  refine forall_congr' fun U => ?_
  rw [h, sum_const, smul_eq_mul, Nat.mul_comm U.card c]

/-- From an embedding of the reduced tree to an embedding of the whole tree. -/
private lemma emb_finish {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    {Δ k : ℕ} {t : W} {par : W → W} {dep : W → ℕ} {D3 : Finset W} {β : ι → ℕ → W} {Q : Finset W}
    {lf : W → W} (hS : Shape Δ k t par dep D3 β Q lf) (hk : 2 ≤ k) {G₀ G : SimpleGraph V}
    (hG : G₀ ≤ G) {m D h f : ℕ} {s : V} {M Res F : Finset V} {u v : ι → V} {κ : ι → ℕ}
    (hm : 0 < m) (hD : 2 ≤ D) (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m) (hJ : Joined G₀ m)
    (huv : Function.Injective (Sum.elim u v))
    (hu : ∀ i, u i ∉ F ∧ u i ∉ Res ∧ u i ∉ M ∧ u i ≠ s)
    (hv : ∀ i, v i ∉ F ∧ v i ∉ Res ∧ v i ∉ M ∧ v i ≠ s)
    (hMF : Disjoint M F) (hMR : Disjoint M Res) (hRF : Disjoint Res F) (hsM : s ∉ M)
    (hsR : s ∉ Res) (hsF : s ∉ F)
    (hcard : F.card + Res.card + M.card + 2 * Fintype.card ι + 1 = Fintype.card V)
    (hcW : Fintype.card W = Fintype.card V) (hκ : ∀ i, κ i + 4 * h + 3 ≤ k)
    (hf : f + Res.card = D3.card + M.card + ∑ i, κ i)
    (hf' : 40 * (4 * D + 4 * Δ + 10) * m ≤ f)
    (hfin : Comp G F Res f u v κ
      (fun Z => ∀ U ⊆ insert s Z, U.card ≤ 2 * m → (Δ + 4) * U.card ≤ (nbIn G₀ U Z).card)
      (Fill G t par D3 s M))
    (φ : W → V) (hφ : Set.InjOn φ (embS k D3 β Q lf)) (hφt : φ t = s)
    (hφF : ∀ x ∈ embS k D3 β Q lf, x ≠ t → φ x ∈ F ∨ φ x ∈ M)
    (hφM : ∀ y ∈ M, ∃ x ∈ Q, φ x = y)
    (hφa : ∀ x ∈ embS k D3 β Q lf, x ≠ t → (∀ i, x ≠ β i k) → G₀.Adj (φ (par x)) (φ x))
    (hE : Ext G₀ m (univ \ F ∪ (embS k D3 β Q lf).image φ) (fun _ => 2 * D + Δ + 4)) :
    TreeIn G t par := by
  classical
  have hQS : Q ⊆ embS k D3 β Q lf := fun q hq => emb_Q_mem hS hq
  have hts := emb_t_mem hS
  have hβ0 := fun i => emb_beta_mem hS i (j := 0) (Or.inl rfl)
  have hβk := fun i => emb_beta_mem hS i (j := k) (Or.inr rfl)
  have hφ3 : ∀ x ∈ embS k D3 β Q lf, φ x ∈ F ∨ φ x ∈ M ∨ φ x = s := by
    intro x hx
    by_cases hxt : x = t
    · exact Or.inr (Or.inr (by rw [hxt, hφt]))
    · exact (hφF x hx hxt).imp id Or.inl
  -- counting
  have c1 := emb_card hS
  have cS : ((embS k D3 β Q lf).image φ).card = (embS k D3 β Q lf).card := card_image_of_injOn hφ
  have cQ : (Q.image φ).card = Q.card := card_image_of_injOn (hφ.mono (coe_subset.2 hQS))
  have hMQ : M ⊆ Q.image φ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hφM y hy
    exact mem_image_of_mem φ hx
  have cP : (Q.image φ \ M).card + M.card = Q.card := by
    rw [card_sdiff_add_card_eq_card hMQ, cQ]
  set B1 := univ \ F ∪ (embS k D3 β Q lf).image φ with hB1
  have cB1 : B1.card + F.card + M.card + 1 = Fintype.card V + (embS k D3 β Q lf).card := by
    have e1 : B1 = univ \ F ∪ ((embS k D3 β Q lf).image φ \ insert s M) := by
      rw [hB1]
      ext y
      simp only [mem_union, Finset.mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hy : y ∈ F
          · exact Or.inr ⟨h, fun e => hsF (e ▸ hy), fun h' => disjoint_left.1 hMF h' hy⟩
          · exact Or.inl hy
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.1
    have e2 : insert s M ⊆ (embS k D3 β Q lf).image φ := by
      rw [insert_subset_iff]
      exact ⟨by rw [← hφt]; exact mem_image_of_mem φ hts,
        hMQ.trans (image_subset_image hQS)⟩
    have e3 := card_sdiff_add_card_eq_card e2
    have e4 := card_sdiff_add_card_eq_card (subset_univ F)
    have e5 : Disjoint (univ \ F) ((embS k D3 β Q lf).image φ \ insert s M) := by
      rw [disjoint_left]
      intro y hy hy'
      simp only [mem_image, Finset.mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hy hy'
      obtain ⟨⟨x, hx, rfl⟩, h1, h2⟩ := hy'
      rcases hφ3 x hx with h | h | h
      exacts [hy h, h2 h, h1 h]
    rw [e1, card_union_of_disjoint e5]
    rw [cS, card_insert_of_notMem hsM] at e3
    rw [card_univ] at e4
    omega
  set q : ι ⊕ ι → ℕ := Sum.elim (fun _ => 2 * h) (fun i => k - 3 - κ i - 2 * h) with hq
  have cq : ∑ j, q j + ∑ i, κ i + 3 * Fintype.card ι = k * Fintype.card ι := by
    rw [hq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sum_add_distrib, ← sum_add_distrib]
    have : ∀ i ∈ (univ : Finset ι), 2 * h + (k - 3 - κ i - 2 * h) + κ i = k - 3 := by
      intro i _
      have := hκ i
      omega
    rw [sum_congr rfl this, sum_const, card_univ, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · simp [h0]
    · obtain ⟨i⟩ := Fintype.card_pos_iff.1 h0
      have := hκ i
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
  have ck : (k - 1) * Fintype.card ι + Fintype.card ι = k * Fintype.card ι := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have ctot : B1.card + (Q.image φ \ M).card + ∑ j, q j + f = Fintype.card V := by omega
  have r1 : 12 * (2 * D + Δ + 4 + D) * m ≤ f :=
    (Nat.mul_le_mul_right m (by omega)).trans hf'
  have r2 : 2 * (2 * D + Δ + 4) * m + 3 * m ≤ f := by
    rw [← add_mul]
    exact (Nat.mul_le_mul_right m (by omega)).trans hf'
  -- leaves
  obtain ⟨l, l1, l2, l3⟩ := emb_leaves hE hJ hm (fun _ => le_rfl) (Q.image φ \ M)
    (fun _ _ => by omega) (by omega)
  set B2 := B1 ∪ (Q.image φ \ M).image l with hB2
  have cB2 : B2.card = B1.card + (Q.image φ \ M).card := by
    rw [hB2, card_union_of_disjoint, card_image_of_injOn l1]
    rw [disjoint_right]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (l2 x hx).2
  have zF : ∀ y, y ∉ F → y ∈ B2 := fun y hy => by
    simp [hB2, hB1, hy]
  have zφ : ∀ x ∈ embS k D3 β Q lf, φ x ∈ B1 := fun x hx =>
    mem_union_right _ (mem_image_of_mem φ hx)
  have zφ2 : ∀ x ∈ embS k D3 β Q lf, φ x ∈ B2 := fun x hx => mem_union_left _ (zφ x hx)
  have zl : ∀ y ∈ Q.image φ \ M, l y ∉ B1 ∧ l y ∈ B2 ∧ l y ∈ F := by
    intro y hy
    refine ⟨(l2 y hy).2, mem_union_right _ (mem_image_of_mem l hy), ?_⟩
    by_contra hc
    exact (l2 y hy).2 (mem_union_left _ (by simp [hc]))
  -- links
  have huφ : ∀ i, ∀ x ∈ embS k D3 β Q lf, φ x ≠ u i := by
    intro i x hx e
    obtain ⟨a1, a2, a3, a4⟩ := hu i
    rw [← e] at a1 a3 a4
    rcases hφ3 x hx with h | h | h
    exacts [a1 h, a3 h, a4 h]
  have hvφ : ∀ i, ∀ x ∈ embS k D3 β Q lf, φ x ≠ v i := by
    intro i x hx e
    obtain ⟨a1, a2, a3, a4⟩ := hv i
    rw [← e] at a1 a3 a4
    rcases hφ3 x hx with h | h | h
    exacts [a1 h, a3 h, a4 h]
  have huu : ∀ i j, u i = u j → i = j := fun i j e => Sum.inl_injective (@huv (.inl i) (.inl j) e)
  have hvv : ∀ i j, v i = v j → i = j := fun i j e => Sum.inr_injective (@huv (.inr i) (.inr j) e)
  have huv' : ∀ i j, u i ≠ v j := fun i j e => nomatch (@huv (.inl i) (.inr j) e)
  have hββ : ∀ i i' j j', (j = 0 ∨ j = k) → (j' = 0 ∨ j' = k) → φ (β i j) = φ (β i' j') →
      i = i' ∧ j = j' := fun i i' j j' hj hj' e =>
    hS.beta_inj i j i' j' (by omega) (by omega)
      (hφ (emb_beta_mem hS i hj) (emb_beta_mem hS i' hj') e)
  obtain ⟨link, k1, k2, k3, k4⟩ := emb_link (c := Δ + 4) (h := h) l3 hJ hm
    (d := 2 * D + Δ + 4) (fun _ => Nat.sub_le _ _) hD hh hh'
    (fun x => by split_ifs <;> omega) (fun x => by split_ifs <;> omega)
    (Sum.elim (fun i => φ (β i 0)) v) (Sum.elim u (fun i => φ (β i k)))
    (by
      rintro (i | i)
      · exact zφ2 _ (hβ0 i)
      · exact zF _ (hv i).1)
    (by
      rintro (i | i)
      · exact zF _ (hu i).1
      · exact zφ2 _ (hβk i))
    (by
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) e <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at e
      · rw [(hββ i j 0 0 (Or.inl rfl) (Or.inl rfl) e).1]
      · exact absurd e (hvφ j _ (hβ0 i))
      · exact absurd e (huφ j _ (hβ0 i))
      · have := (hββ i j 0 k (Or.inl rfl) (Or.inr rfl) e).2
        omega
      · exact absurd e.symm (hvφ i _ (hβ0 j))
      · rw [hvv i j e]
      · exact absurd e.symm (huv' j i)
      · exact absurd e.symm (hvφ i _ (hβk j))
      · exact absurd e.symm (huφ i _ (hβ0 j))
      · exact absurd e (huv' i j)
      · rw [huu i j e]
      · exact absurd e.symm (huφ i _ (hβk j))
      · have := (hββ i j k 0 (Or.inr rfl) (Or.inl rfl) e).2
        omega
      · exact absurd e (hvφ j _ (hβk i))
      · exact absurd e (huφ j _ (hβk i))
      · rw [(hββ i j k k (Or.inr rfl) (Or.inr rfl) e).1])
    q (by
      rintro (i | i)
      · exact le_rfl
      · have := hκ i
        simp only [hq, Sum.elim_inr]
        omega) (by omega)
  have ccov : (cov link).card = ∑ j, q j := by
    rw [emb_cov_card k1]
    exact sum_congr rfl fun j _ => k2 j
  -- the unused part of `F`
  set Z := univ \ (B2 ∪ cov link) with hZ
  have cZ : Z.card = f := by
    have e1 := card_sdiff_add_card_eq_card (subset_univ (B2 ∪ cov link))
    rw [card_union_of_disjoint k3.symm, card_univ, ← hZ] at e1
    omega
  have hZm : ∀ y ∈ Z, y ∉ B2 ∧ y ∉ cov link := fun y hy => by
    simpa [hZ] using hy
  have hZF : Z ⊆ F := fun y hy => by
    by_contra hc
    exact (hZm y hy).1 (zF y hc)
  obtain ⟨mid, m1, m2, m3, μ, ψ, p1, p2, p3, p4, p5⟩ := hfin Z hZF cZ fun U _ hU =>
    emb_ext_nbIn.1 k4 U hU
  -- where the pieces live
  have zlink : ∀ y, y ∈ cov link → y ∈ F ∧ y ∉ B2 ∧ y ∉ Z ∧ y ∉ Res := by
    intro y hy
    have h1 : y ∉ B2 := disjoint_left.1 k3 hy
    have h2 : y ∈ F := by
      by_contra hc
      exact h1 (zF y hc)
    exact ⟨h2, h1, fun h => (hZm y h).2 hy, fun h => disjoint_left.1 hRF h h2⟩
  have zφZ : ∀ x ∈ embS k D3 β Q lf, φ x ∉ Z ∪ Res := by
    intro x hx h
    rcases mem_union.1 h with h | h
    · exact (hZm _ h).1 (zφ2 x hx)
    · rcases hφ3 x hx with h' | h' | h'
      · exact disjoint_left.1 hRF h h'
      · exact disjoint_left.1 hMR h' h
      · exact hsR (h' ▸ h)
  have zuv : ∀ y, y ∉ F → y ∉ Res → y ∉ Z ∪ Res ∧ y ∉ cov link := fun y h1 h2 =>
    ⟨fun h => (mem_union.1 h).elim (fun h => h1 (hZF h)) h2, fun h => h1 (zlink y h).1⟩
  have zlZ : ∀ y ∈ Q.image φ \ M, l y ∉ Z ∪ Res ∧ l y ∉ cov link := fun y hy =>
    ⟨fun h => (mem_union.1 h).elim (fun h => (hZm _ h).1 (zl y hy).2.1)
      (fun h => disjoint_left.1 hRF h (zl y hy).2.2), fun h => (zlink _ h).2.1 (zl y hy).2.1⟩
  have zcl : ∀ y ∈ Z ∪ Res, y ∉ cov link := fun y hy h =>
    (mem_union.1 hy).elim (zlink y h).2.2.1 (zlink y h).2.2.2
  have hlink : ∀ j, ∀ y ∈ link j, y ∈ cov link := fun j y hy => emb_mem_cov.2 ⟨j, hy⟩
  have hmid : ∀ i, ∀ y ∈ mid i, y ∈ cov mid := fun i y hy => emb_mem_cov.2 ⟨i, hy⟩
  have hPm : ∀ i y, y ∈ link (.inl i) ++ u i :: (mid i ++ v i :: link (.inr i)) ↔
      y ∈ link (.inl i) ∨ y = u i ∨ y ∈ mid i ∨ y = v i ∨ y ∈ link (.inr i) := by
    intro i y
    simp
  -- something in `cov link`, `u`, `v` or `cov mid`
  have hPz : ∀ i y, y ∈ link (.inl i) ++ u i :: (mid i ++ v i :: link (.inr i)) →
      y ∈ cov link ∨ (y ∉ F ∧ y ∉ Res ∧ y ∉ M ∧ y ≠ s) ∨ y ∈ cov mid := by
    intro i y hy
    rcases (hPm i y).1 hy with h | rfl | h | rfl | h
    exacts [Or.inl (hlink _ y h), Or.inr (Or.inl (hu i)), Or.inr (Or.inr (hmid i y h)),
      Or.inr (Or.inl (hv i)), Or.inl (hlink _ y h)]
  have hLz : ∀ y ∈ (Z ∪ Res) \ cov mid, ∀ i,
      y ∉ link (.inl i) ++ u i :: (mid i ++ v i :: link (.inr i)) := by
    intro y hy i h
    rw [Finset.mem_sdiff] at hy
    rcases hPz i y h with h | h | h
    · exact zcl y hy.1 h
    · exact (zuv y h.1 h.2.1).1 hy.1
    · exact hy.2 h
  have hQP : ∀ q ∈ Q, φ q ∉ M → φ q ∈ Q.image φ \ M := fun q hq h =>
    Finset.mem_sdiff.2 ⟨mem_image_of_mem φ hq, h⟩
  refine emb_glue hS hk φ (fun i => link (.inl i) ++ u i :: (mid i ++ v i :: link (.inr i)))
    (fun q => if φ q ∈ M then μ (φ q) else l (φ q)) ψ hφ
    (fun x hx hxt hxk => hG (hφa x hx hxt hxk)) ?_ ?_ ?_ ?_ ?_ ?_ p3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- lengths
    intro i
    have := hκ i
    simp only [List.length_append, List.length_cons, k2, m2, hq, Sum.elim_inl, Sum.elim_inr]
    omega
  · -- no repetition
    intro i
    have a1 := k1.nodup (.inl i)
    have a2 := k1.nodup (.inr i)
    have a3 := m1.nodup i
    have a4 := k1.disj (.inl i) (.inr i) (by simp)
    obtain ⟨b1, b2, _⟩ := hu i
    obtain ⟨b3, b4, _⟩ := hv i
    have b5 := zuv _ b1 b2
    have b6 := zuv _ b3 b4
    rw [List.nodup_append]
    refine ⟨a1, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_append, List.nodup_cons]
      refine ⟨?_, a3, ⟨fun h => b6.2 (hlink _ _ h), a2⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨fun h => b5.1 (m3 (hmid _ _ h)), huv' i i, fun h => b5.2 (hlink _ _ h)⟩
      · rintro x hx y hy rfl
        rcases List.mem_cons.1 hy with rfl | hy
        · exact b6.1 (m3 (hmid _ _ hx))
        · exact zcl _ (m3 (hmid _ _ hx)) (hlink _ _ hy)
    · rintro x hx y hy rfl
      simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | rfl | hy
      · exact b5.2 (hlink _ _ hx)
      · exact zcl _ (m3 (hmid _ _ hy)) (hlink _ _ hx)
      · exact b6.2 (hlink _ _ hx)
      · exact a4 hx hy
  · -- different bare paths
    intro i j hij y hy hy'
    have hld : ∀ x x' : ι ⊕ ι, x ≠ x' → y ∈ link x → y ∉ link x' := fun x x' hx h h' =>
      k1.disj x x' hx h h'
    have d1 : ∀ i, y = u i → y ∉ cov link ∧ y ∉ cov mid := by
      rintro i rfl
      have := zuv _ (hu i).1 (hu i).2.1
      exact ⟨this.2, fun h => this.1 (m3 h)⟩
    have d2 : ∀ i, y = v i → y ∉ cov link ∧ y ∉ cov mid := by
      rintro i rfl
      have := zuv _ (hv i).1 (hv i).2.1
      exact ⟨this.2, fun h => this.1 (m3 h)⟩
    have d3 : ∀ x i, y ∈ link x → y ∉ mid i := fun x i h h' =>
      zcl y (m3 (hmid _ _ h')) (hlink _ _ h)
    rcases (hPm i y).1 hy with h | h | h | h | h <;>
      rcases (hPm j y).1 hy' with h' | h' | h' | h' | h'
    · exact hld _ _ (by simpa using hij) h h'
    · exact (d1 j h').1 (hlink _ _ h)
    · exact d3 _ _ h h'
    · exact (d2 j h').1 (hlink _ _ h)
    · exact hld _ _ (by simp) h h'
    · exact (d1 i h).1 (hlink _ _ h')
    · exact hij (huu i j (h.symm.trans h'))
    · exact (d1 i h).2 (hmid _ _ h')
    · exact huv' i j (h.symm.trans h')
    · exact (d1 i h).1 (hlink _ _ h')
    · exact d3 _ _ h' h
    · exact (d1 j h').2 (hmid _ _ h)
    · exact m1.disj i j hij h h'
    · exact (d2 j h').2 (hmid _ _ h)
    · exact d3 _ _ h' h
    · exact (d2 i h).1 (hlink _ _ h')
    · exact huv' j i (h'.symm.trans h)
    · exact (d2 i h).2 (hmid _ _ h')
    · exact hij (hvv i j (h.symm.trans h'))
    · exact (d2 i h).1 (hlink _ _ h')
    · exact hld _ _ (by simp) h h'
    · exact (d1 j h').1 (hlink _ _ h)
    · exact d3 _ _ h h'
    · exact (d2 j h').1 (hlink _ _ h)
    · exact hld _ _ (by simpa using hij) h h'
  · -- the bare paths are paths
    intro i
    exact emb_route_append (emb_route_mono hG (k1.route (.inl i)))
      (emb_route_append (m1.route i) (emb_route_mono hG (k1.route (.inr i))))
  · -- leaves are different
    intro q hq q' hq' e
    have hq1 := hQS hq
    have hq1' := hQS hq'
    refine hφ hq1 hq1' ?_
    by_cases h1 : φ q ∈ M <;> by_cases h2 : φ q' ∈ M <;>
      simp only [h1, h2, ite_true, ite_false] at e
    · exact p1 h1 h2 e
    · exact absurd (Finset.mem_sdiff.1 (p2 _ h1).1).1 (by rw [e]; exact (zlZ _ (hQP q' hq' h2)).1)
    · exact absurd (Finset.mem_sdiff.1 (p2 _ h2).1).1 (by rw [← e]; exact (zlZ _ (hQP q hq h1)).1)
    · exact l1 (hQP q hq h1) (hQP q' hq' h2) e
  · intro q hq
    split_ifs with h1
    · exact (p2 _ h1).2
    · exact hG (l2 _ (hQP q hq h1)).1
  · intro x hx
    rw [hφt]
    exact p5 x hx
  · -- the reduced tree avoids the bare paths
    intro x hx i h
    rcases hPz i _ h with h | h | h
    · exact (zlink _ h).2.1 (zφ2 x hx)
    · rcases hφ3 x hx with h' | h' | h'
      exacts [h.1 h', h.2.2.1 h', h.2.2.2 h']
    · exact zφZ x hx (m3 h)
  · intro x hx q hq e
    split_ifs at e with h1
    · exact zφZ x hx (e ▸ (Finset.mem_sdiff.1 (p2 _ h1).1).1)
    · exact (zl _ (hQP q hq h1)).1 (e ▸ zφ x hx)
  · intro x hx y hy e
    exact zφZ x hx (e ▸ (Finset.mem_sdiff.1 (p4 y hy).1).1)
  · intro q hq i
    split_ifs with h1
    · exact hLz _ (p2 _ h1).1 i
    · intro h
      have h2 := hQP q hq h1
      rcases hPz i _ h with h | h | h
      · exact (zlZ _ h2).2 h
      · exact h.1 (zl _ h2).2.2
      · exact (zlZ _ h2).1 (m3 h)
  · intro q hq y hy e
    split_ifs at e with h1
    · exact (p4 y hy).2 _ h1 e.symm
    · exact (zlZ _ (hQP q hq h1)).1 (e ▸ (Finset.mem_sdiff.1 (p4 y hy).1).1)
  · intro y hy i
    exact hLz _ (p4 y hy).1 i
end EmbedCPart

/-! ### The main embedding -/

section EmbedPart
open Finset Filter

/-- Embedding a tree of a given shape. The vertices are split into the root image `s`, the set `M`
to be covered by parents of leaves, the ends `u i, v i` of the tasks, the reserve `Res`, and the
free region `F`. All tree vertices except the interiors of the bare paths, the leaves `lf q` and
the branches `D3` go into `F` and `M`; the bare paths are then led to the tasks, and `hfin`
completes everything. -/
private theorem embed_main (Δ : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (G₀ G : SimpleGraph (Fin n)) (m D h k f : ℕ) (s : Fin n) (M Res F : Finset (Fin n))
      (ι : Type) [Fintype ι] [DecidableEq ι] (u v : ι → Fin n) (κ : ι → ℕ)
      (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
      (β : ι → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
    Shape Δ k t par dep D3 β Q lf → 2 ≤ k → G₀ ≤ G →
    0 < m → m ≤ n → Real.log n ^ (1 / 4 : ℝ) ≤ D → m ≤ D ^ h → D ^ h ≤ D * m → Joined G₀ m →
    (∀ U : Finset (Fin n), U.card ≤ 2 * m →
      (4 * D + 4 * Δ + 10) * U.card ≤ (nbIn G₀ U F).card) →
    Function.Injective (Sum.elim u v) →
    (∀ i, u i ∉ F ∧ u i ∉ Res ∧ u i ∉ M ∧ u i ≠ s) →
    (∀ i, v i ∉ F ∧ v i ∉ Res ∧ v i ∉ M ∧ v i ≠ s) →
    Disjoint M F → Disjoint M Res → Disjoint Res F → s ∉ M → s ∉ Res → s ∉ F →
    F.card + Res.card + M.card + 2 * Fintype.card ι + 1 = n →
    (M = ∅ ∨ (n : ℝ) ≤ Q.card * Real.log n ^ 3 ∧ K * M.card ≤ Q.card) →
    (∀ i, κ i + 4 * h + 3 ≤ k) →
    f + Res.card = D3.card + M.card + ∑ i, κ i →
    40 * (4 * D + 4 * Δ + 10) * m ≤ f →
    Comp G F Res f u v κ
      (fun Z => ∀ U ⊆ insert s Z, U.card ≤ 2 * m → (Δ + 4) * U.card ≤ (nbIn G₀ U Z).card)
      (Fill G t par D3 s M) →
    TreeIn G t par := by
  obtain ⟨K, _, hK⟩ := cover_tree Δ
  refine ⟨K + 2, by omega, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log n ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2
  filter_upwards [hK, hlog] with n hK hlog
  intro G₀ G m D h k f s M Res F ι _ _ u v κ t par dep D3 β Q lf hS hk hG hm hmn hDn hh hh' hJ hexp
    huv hu hv hMF hMR hRF hsM hsR hsF hcard hMQ hκ hf hf' hfin
  have hD : 2 ≤ D := by exact_mod_cast hlog.trans hDn
  have hE : Ext G₀ m (univ \ F) (fun _ => 4 * D + 4 * Δ + 10) := by
    rw [emb_ext_nbIn]
    have : univ \ (univ \ F) = F := by simp
    rw [this]
    exact hexp
  have cF : (univ \ F).card + F.card = n := by
    rw [card_sdiff_add_card_eq_card (subset_univ F), card_univ, Fintype.card_fin]
  have hsA : s ∈ univ \ F := by simp [hsF]
  -- room for the reduced tree
  have c1 := emb_card hS
  rw [Fintype.card_fin] at c1
  have c2 : ∑ i, κ i + 3 * Fintype.card ι ≤ k * Fintype.card ι := by
    have : ∑ i, κ i + ∑ _i : ι, 3 ≤ ∑ _i : ι, k := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by have := hκ i; omega
    simpa [mul_comm] using this
  have c3 : (k - 1) * Fintype.card ι + Fintype.card ι = k * Fintype.card ι := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have c4 : 2 * M.card ≤ Q.card := by
    rcases hMQ with rfl | ⟨_, h2⟩
    · simp
    · exact (Nat.mul_le_mul_right _ (by omega)).trans h2
  have c5 : (univ \ F).card + (embS k D3 β Q lf).card + f ≤ n + 1 := by omega
  have c6 : 20 * (4 * D + 4 * Δ + 10) * m + 1 ≤ f := by
    have h1 : 1 ≤ 20 * (4 * D + 4 * Δ + 10) * m := Nat.succ_le_of_lt (by positivity)
    have h2 : 40 * (4 * D + 4 * Δ + 10) * m =
      20 * (4 * D + 4 * Δ + 10) * m + 20 * (4 * D + 4 * Δ + 10) * m := by ring
    omega
  have c7 : 2 * (4 * D + 4 * Δ + 10) * m + 3 * m ≤ 20 * (4 * D + 4 * Δ + 10) * m := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right m (by omega)
  -- the reduced tree
  obtain ⟨par', d, hd, hdeg, hpar'⟩ := emb_reduced hS hk
  obtain ⟨dep', hdep⟩ := emb_depth d hd
  have hroom : (univ \ F).card + Fintype.card {x // x ∈ embS k D3 β Q lf} +
      20 * (4 * D + 4 * Δ + 10) * m ≤ n := by
    rw [Fintype.card_coe]
    omega
  have hmain : ∃ φ : {x // x ∈ embS k D3 β Q lf} → Fin n, Function.Injective φ ∧
      φ ⟨t, emb_t_mem hS⟩ = s ∧ (∀ x, x ≠ ⟨t, emb_t_mem hS⟩ → φ x ∈ F ∨ φ x ∈ M) ∧
      (∀ y ∈ M, ∃ x : {x // x ∈ embS k D3 β Q lf}, (x : Fin n) ∈ Q ∧ φ x = y) ∧
      (∀ x, x ≠ ⟨t, emb_t_mem hS⟩ → G₀.Adj (φ (par' x)) (φ x)) ∧
      Ext G₀ m (univ \ F ∪ univ.image φ) (fun _ => 2 * D + Δ + 4) := by
    rcases hMQ with rfl | ⟨h1, h2⟩
    · obtain ⟨φ, a1, a2, a3, a4, a5⟩ := emb_grow (D := 2 * D + Δ + 4) hdep hdeg hm hJ hE hsA
        (by omega) (by rw [Fintype.card_fin]; omega)
      exact ⟨φ, a1, a2, fun x hx => Or.inl (by simpa using a3 x hx), by simp, a4, a5⟩
    · have hQc : (Q.subtype (· ∈ embS k D3 β Q lf)).card = Q.card := by
        rw [card_subtype, filter_true_of_mem fun q hq => emb_Q_mem hS hq]
      obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := hK (Fin n) {x // x ∈ embS k D3 β Q lf}
        (Fintype.card_fin n) G₀ m (2 * D + Δ + 4) (4 * D + 4 * Δ + 10) (univ \ F) M s
        ⟨t, emb_t_mem hS⟩ par' dep' (Q.subtype (· ∈ embS k D3 β Q lf)) hdep hdeg hm hmn
        (hDn.trans (by push_cast; linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D),
          (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)])) (by omega) hJ hE hsA hsM
        (fun y hy => by simpa using disjoint_left.1 hMF hy) (by rw [hQc]; exact h1)
        (by rw [hQc]; exact (Nat.mul_le_mul_right _ (by omega)).trans h2) hroom
      refine ⟨φ, a1, a2, fun x hx => (a3 x hx).imp (fun h => by simpa using h) And.right,
        fun y hy => ?_, a5, a6⟩
      obtain ⟨x, hx, hxy⟩ := a4 y hy
      exact ⟨x, by simpa using hx, hxy⟩
  obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := hmain
  have hφe : ∀ x (hx : x ∈ embS k D3 β Q lf),
      (fun x => if hx : x ∈ embS k D3 β Q lf then φ ⟨x, hx⟩ else s) x = φ ⟨x, hx⟩ := fun x hx => by
    simp [hx]
  generalize (fun x => if hx : x ∈ embS k D3 β Q lf then φ ⟨x, hx⟩ else s) = φ' at hφe
  refine emb_finish hS hk hG hm hD hh hh' hJ huv hu hv hMF hMR hRF hsM hsR hsF
    (by rw [Fintype.card_fin]; exact hcard) rfl hκ hf hf' hfin φ' ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy e
    rw [hφe x hx, hφe y hy] at e
    exact congrArg Subtype.val (a1 e)
  · rw [hφe t (emb_t_mem hS), a2]
  · intro x hx hxt
    rw [hφe x hx]
    exact a3 _ fun e => hxt (congrArg Subtype.val e)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := a4 y hy
    exact ⟨x, hx, by rw [hφe x x.property]; exact hxy⟩
  · intro x hx hxt hxk
    have hxt' : (⟨x, hx⟩ : {x // x ∈ embS k D3 β Q lf}) ≠ ⟨t, emb_t_mem hS⟩ :=
      fun e => hxt (congrArg Subtype.val e)
    have h1 := a5 ⟨x, hx⟩ hxt'
    have h2 := hpar' ⟨x, hx⟩ hxt' hxk
    change _ = par x at h2
    rw [hφe x hx, ← h2, hφe _ (par' ⟨x, hx⟩).2]
    exact h1
  · have : (embS k D3 β Q lf).image φ' = univ.image φ := by
      ext y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hφe x hx).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.property, hφe x x.property⟩
    rw [this]
    exact a6
end EmbedPart

/-! ### Rooted representations of a tree -/

section TreeAPart
open Finset Filter

/-- Every edge of `T` joins a vertex to its parent. -/
private def Compat {W : Type*} (T : SimpleGraph W) (t : W) (par : W → W) : Prop :=
  ∀ x y, T.Adj x y → (x ≠ t ∧ par x = y) ∨ (y ≠ t ∧ par y = x)

/-- `par`, `dep` represent `T` as a tree rooted at `t`. -/
private structure TreeRooted {W : Type*} (T : SimpleGraph W) (t : W) (par : W → W) (dep : W → ℕ) :
    Prop where
  dep_par : ∀ x, x ≠ t → dep x = dep (par x) + 1
  adj : ∀ x, x ≠ t → T.Adj x (par x)
  compat : Compat T t par
  root : par t = t

/-- `D` is a union of components of `T - t`. -/
private def TreeSide {W : Type*} (T : SimpleGraph W) (t : W) (D : Finset W) : Prop :=
  t ∉ D ∧ ∀ x y, T.Adj x y → x ∈ D → y = t ∨ y ∈ D

/-- `N` disjoint paths of `T` with `k + 1` vertices, all of degree two. -/
private structure TreeBare {W : Type*} (T : SimpleGraph W) (k N : ℕ) (β : Fin N → ℕ → W)
    : Prop where
  inj : ∀ i j i' j', j ≤ k → j' ≤ k → β i j = β i' j' → i = i' ∧ j = j'
  adj : ∀ i j, j < k → T.Adj (β i j) (β i (j + 1))
  deg : ∀ i j, j ≤ k → (T.neighborSet (β i j)).ncard = 2

private lemma tree_closer_unique {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {t x y z : W}
    (hy : T.Adj x y) (hz : T.Adj x z) (hdy : T.dist x t = T.dist y t + 1)
    (hdz : T.dist x t = T.dist z t + 1) : y = z := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist y t
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist z t
  have h1 : (SimpleGraph.Walk.cons hy p).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hp, hdy])
  have h2 : (SimpleGraph.Walk.cons hz q).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hq, hdz])
  have h := (hT.existsUnique_path x t).unique h1 h2
  have h' := congrArg SimpleGraph.Walk.snd h
  simpa using h'

private lemma tree_exists_rooted {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (t : W) :
    ∃ (par : W → W) (dep : W → ℕ), TreeRooted T t par dep := by
  classical
  have hex : ∀ x, x ≠ t → ∃ y, T.Adj x y ∧ T.dist x t = T.dist y t + 1 := by
    intro x hx
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x t
    cases p with
    | nil => exact absurd rfl hx
    | cons h q =>
      rename_i y
      refine ⟨y, h, ?_⟩
      have h1 := SimpleGraph.dist_le q
      have h2 := hT.connected.dist_triangle (u := x) (v := y) (w := t)
      have h3 : T.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  choose! f hf hfd using hex
  refine ⟨fun x => if x = t then t else f x, fun x => T.dist x t, ?_, ?_, ?_, by simp⟩
  · intro x hx
    simp only [hx, ite_false]
    exact hfd x hx
  · intro x hx
    simp only [hx, ite_false]
    exact hf x hx
  · have key : ∀ x y, T.Adj x y → T.dist x t = T.dist y t + 1 →
        x ≠ t ∧ (if x = t then t else f x) = y := by
      intro x y hxy hd
      have hx : x ≠ t := by
        rintro rfl
        simp at hd
      refine ⟨hx, ?_⟩
      simp only [hx, ite_false]
      exact tree_closer_unique hT (hf x hx) hxy (hfd x hx) hd
    intro x y hxy
    have h := hT.dist_eq_dist_add_one_of_adj t hxy
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := t) (v := y)] at h
    rcases h with h | h
    · exact Or.inl (key x y hxy h)
    · exact Or.inr (key y x hxy.symm h)

namespace TreeRooted
variable {W : Type*} {T : SimpleGraph W} {t : W} {par : W → W} {dep : W → ℕ}

private lemma par_ne (h : TreeRooted T t par dep) {x : W} (hx : x ≠ t) : par (par x) ≠ x := by
  intro he
  have h1 := h.dep_par x hx
  by_cases hp : par x = t
  · rw [hp, h.root] at he
    exact hx he.symm
  · have h2 := h.dep_par _ hp
    rw [he] at h2
    omega

/-- A vertex with a single neighbour `q` hangs at `q`. -/
private lemma leaf (h : TreeRooted T t par dep) {x q : W} (hx : x ≠ t) (hq : T.neighborSet x = {q})
    :
    par x = q ∧ ∀ y, y ≠ t → par y ≠ x := by
  have h1 : par x ∈ T.neighborSet x := h.adj x hx
  rw [hq] at h1
  have h1' : par x = q := h1
  refine ⟨h1', fun y hy hyx => ?_⟩
  have h2 : y ∈ T.neighborSet x := by
    have := h.adj y hy
    rw [hyx] at this
    exact this.symm
  rw [hq] at h2
  have h2' : y = q := h2
  apply h.par_ne hx
  rw [h1', ← h2', hyx]

/-- A vertex of degree two has a single child. -/
private lemma child_of_deg [Finite W] (h : TreeRooted T t par dep) {x y z : W}
    (hd : (T.neighborSet x).ncard = 2) (hx : x ≠ t) (hy : y ≠ t) (hyx : par y = x)
    (hz : z ≠ t) (hzx : par z = x) : y = z := by
  by_contra hne
  have h1 : par x ≠ y := fun he => h.par_ne hy (by rw [hyx, he])
  have h2 : par x ≠ z := fun he => h.par_ne hz (by rw [hzx, he])
  have hsub : ({par x, y, z} : Set W) ⊆ T.neighborSet x := by
    rintro a (rfl | rfl | rfl)
    · exact h.adj x hx
    · have := h.adj a hy
      rw [hyx] at this
      exact this.symm
    · have := h.adj a hz
      rw [hzx] at this
      exact this.symm
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hd, Set.ncard_insert_of_notMem (by simp [h1, h2]) (Set.toFinite _), Set.ncard_pair hne] at h3
  omega

private lemma exists_child_of_deg (h : TreeRooted T t par dep) {x : W}
    (hd : (T.neighborSet x).ncard = 2) : ∃ y, y ≠ t ∧ par y = x := by
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.1 hd
  have ha : T.Adj x a := by
    change a ∈ T.neighborSet x
    simp [he]
  have hb : T.Adj x b := by
    change b ∈ T.neighborSet x
    simp [he]
  rcases h.compat x a ha with h1 | h1
  · rcases h.compat x b hb with h2 | h2
    · exact absurd (h1.2.symm.trans h2.2) hab
    · exact ⟨b, h2⟩
  · exact ⟨a, h1⟩

/-- A path of vertices of degree two avoiding the root is vertical. -/
private lemma vertical [Finite W] (h : TreeRooted T t par dep) {k : ℕ} {γ : ℕ → W}
    (hinj : ∀ j j', j ≤ k → j' ≤ k → γ j = γ j' → j = j')
    (hadj : ∀ j, j < k → T.Adj (γ j) (γ (j + 1)))
    (hdeg : ∀ j, j ≤ k → (T.neighborSet (γ j)).ncard = 2) (hne : ∀ j, j ≤ k → γ j ≠ t) :
    (∀ j, j < k → par (γ (j + 1)) = γ j) ∨ (∀ j, j < k → par (γ j) = γ (j + 1)) := by
  by_cases hk : k = 0
  · left
    intro j hj
    omega
  rcases h.compat _ _ (hadj 0 (by omega)) with h0 | h0
  · right
    intro j
    induction j with
    | zero => intro _; exact h0.2
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rcases h.compat _ _ (hadj (j + 1) hj) with h2 | h2
      · exact h2.2
      · have h3 := h.child_of_deg (hdeg (j + 1) (by omega)) (hne _ (by omega))
          (hne j (by omega)) h1 h2.1 h2.2
        have := hinj _ _ (by omega) (by omega) h3
        omega
  · left
    intro j
    induction j with
    | zero => intro _; exact h0.2
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rcases h.compat _ _ (hadj (j + 1) hj) with h2 | h2
      · have := hinj j (j + 2) (by omega) (by omega) (h1.symm.trans h2.2)
        omega
      · exact h2.2

end TreeRooted

/-- Root-independent data give a `Shape` at any root `t`. -/
private lemma tree_shape {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {Δ : ℕ} (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ) {t : W} {D3 : Finset W}
    (hD : TreeSide T t D3) {k N : ℕ} {β : Fin N → ℕ → W} (hβ : TreeBare T k N β)
    (hβ' : ∀ i j, j ≤ k → β i j ≠ t ∧ β i j ∉ D3) {Q : Finset W} {lf : W → W}
    (hQ : ∀ q ∈ Q, q ≠ t ∧ q ∉ D3 ∧ lf q ≠ t ∧ T.neighborSet (lf q) = {q}) :
    ∃ (par : W → W) (dep : W → ℕ) (β' : Fin N → ℕ → W),
      Shape Δ k t par dep D3 β' Q lf ∧ Compat T t par := by
  classical
  obtain ⟨par, dep, h⟩ := tree_exists_rooted hT t
  have hor : ∀ i, ∃ σ : ℕ → ℕ, (∀ j, j ≤ k → σ j ≤ k) ∧
      (∀ j j', j ≤ k → j' ≤ k → σ j = σ j' → j = j') ∧
      ∀ j, j < k → par (β i (σ (j + 1))) = β i (σ j) := by
    intro i
    rcases h.vertical (γ := β i) (fun j j' hj hj' he => (hβ.inj i j i j' hj hj' he).2)
      (hβ.adj i) (hβ.deg i) (fun j hj => (hβ' i j hj).1) with h1 | h1
    · exact ⟨id, fun j hj => hj, fun j j' _ _ he => he, h1⟩
    · refine ⟨fun j => k - j, fun j _ => Nat.sub_le _ _, fun j j' hj hj' he => ?_, fun j hj => ?_⟩
      · simp only at he
        omega
      · have h2 := h1 (k - (j + 1)) (by omega)
        rwa [show k - (j + 1) + 1 = k - j by omega] at h2
  choose σ hσ hσi hσp using hor
  refine ⟨par, dep, fun i j => β i (σ i j), ⟨⟨h.dep_par, ?_, hD.1, ?_, ?_⟩, ?_, hσp, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, h.compat⟩
  · intro x
    refine le_trans ?_ (hdeg x)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    simp only [coe_filter, mem_univ, true_and] at hy
    have := h.adj y hy.1
    rw [hy.2] at this
    exact this.symm
  · intro x hx
    have hxt : x ≠ t := fun he => hD.1 (he ▸ hx)
    exact hD.2 x (par x) (h.adj x hxt) hx
  · intro x hx hxt hp
    rcases hD.2 (par x) x (h.adj x hxt).symm hp with h1 | h1
    · exact hxt h1
    · exact hx h1
  · intro i j i' j' hj hj' he
    obtain ⟨rfl, h2⟩ := hβ.inj _ _ _ _ (hσ i j hj) (hσ i' j' hj') he
    exact ⟨rfl, hσi i j j' hj hj' h2⟩
  · intro i j hj x hx hxp
    exact h.child_of_deg (hβ.deg i _ (hσ i j hj.le)) (hβ' i _ (hσ i j hj.le)).1 hx hxp
      (hβ' i _ (hσ i (j + 1) hj)).1 (hσp i j hj)
  · intro i j hj
    exact hβ' i _ (hσ i j hj)
  · intro i
    exact h.exists_child_of_deg (hβ.deg i _ (hσ i k le_rfl))
  · intro q hq
    obtain ⟨_, _, h3, h4⟩ := hQ q hq
    exact ⟨h3, (h.leaf h3 h4).1⟩
  · intro q hq
    obtain ⟨_, _, h3, h4⟩ := hQ q hq
    exact (h.leaf h3 h4).2
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hQ q hq
    refine ⟨h1, h2, fun h5 => ?_⟩
    have h6 : T.Adj (lf q) q := by
      change q ∈ T.neighborSet (lf q)
      simp [h4]
    rcases hD.2 _ _ h6 h5 with h7 | h7
    · exact h1 h7
    · exact h2 h7
end TreeAPart

/-! ### Chains of vertices with one child -/

section TreeBPart
open Finset Filter

private lemma tree_chain_count {W : Type*} (U : Finset W) (par : W → W)
    (pos : W → ℕ)
    (k : ℕ) (hinj : ∀ x ∈ U, ∀ y ∈ U, par x = par y → par x ∈ U → x = y)
    (hpos : ∀ x ∈ U, pos x ≠ 0 → par x ∈ U ∧ pos x = pos (par x) + 1) :
    U.card ≤ (k + 1) * ((U.filter fun x => pos x = 0).card +
      (U.filter fun x => pos x % (k + 1) = k).card) := by
  classical
  have hmaps : ∀ S : Finset W, S ⊆ U → (∀ x ∈ S, pos x ≠ 0) → ∀ R : Finset W,
      (∀ x ∈ S, par x ∈ R) → S.card ≤ R.card := by
    intro S hS h0 R hR
    refine card_le_card_of_injOn par hR ?_
    intro x hx y hy he
    exact hinj x (hS hx) y (hS hy) he (hpos x (hS hx) (h0 x hx)).1
  have key : ∀ r, r ≤ k → (U.filter fun x => pos x % (k + 1) = r).card ≤
      (U.filter fun x => pos x = 0).card + (U.filter fun x => pos x % (k + 1) = k).card := by
    intro r
    induction r with
    | zero =>
      intro _
      have h1 : (U.filter fun x => pos x % (k + 1) = 0) ⊆ (U.filter fun x => pos x = 0) ∪
          (U.filter fun x => pos x % (k + 1) = 0 ∧ pos x ≠ 0) := by
        intro x hx
        simp only [mem_filter, mem_union] at hx ⊢
        tauto
      refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left (hmaps _ (filter_subset _ _) ?_ _ ?_) _
      · intro x hx
        exact (mem_filter.1 hx).2.2
      · intro x hx
        obtain ⟨hxU, h2, h3⟩ := mem_filter.1 hx
        obtain ⟨h4, h5⟩ := hpos x hxU h3
        refine mem_filter.2 ⟨h4, ?_⟩
        rw [h5, Nat.succ_mod_succ_eq_zero_iff] at h2
        exact h2
    | succ r ih =>
      intro hr
      refine le_trans (hmaps _ (filter_subset _ _) ?_ _ ?_) (ih (by omega))
      · intro x hx h0
        have := (mem_filter.1 hx).2
        rw [h0] at this
        simp at this
      · intro x hx
        obtain ⟨hxU, h2⟩ := mem_filter.1 hx
        have h3 : pos x ≠ 0 := by
          intro h0
          rw [h0] at h2
          simp at h2
        obtain ⟨h4, h5⟩ := hpos x hxU h3
        refine mem_filter.2 ⟨h4, ?_⟩
        rw [h5] at h2
        have h6 := Nat.mod_lt (pos (par x)) (Nat.succ_pos k)
        rw [Nat.add_mod] at h2
        by_cases hk : k = 0
        · omega
        rw [Nat.mod_eq_of_lt (show 1 < k + 1 by omega)] at h2
        by_cases h7 : pos (par x) % (k + 1) + 1 < k + 1
        · rw [Nat.mod_eq_of_lt h7] at h2
          omega
        · have h8 : pos (par x) % (k + 1) + 1 = k + 1 := by
            have : pos (par x) % (k + 1) < k + 1 := h6
            omega
          rw [h8, Nat.mod_self] at h2
          omega
  have h1 := card_eq_sum_card_fiberwise (f := fun x => pos x % (k + 1)) (s := U)
    (t := range (k + 1)) (fun x _ => by simpa using Nat.mod_lt _ (Nat.succ_pos k))
  rw [h1]
  refine (sum_le_card_nsmul _ _ _ fun r hr => key r (by simpa [Nat.lt_succ_iff] using hr)).trans ?_
  simp

namespace TreeRooted
variable {W : Type*} {T : SimpleGraph W} {t : W} {par : W → W} {dep : W → ℕ}

private lemma iterate_root (h : TreeRooted T t par dep) (x : W) : ∃ j, par^[j] x = t := by
  have key : ∀ n x, dep x ≤ n → ∃ j, par^[j] x = t := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨0, ?_⟩
      by_contra hne
      have := h.dep_par x hne
      omega
    | succ n ih =>
      intro x hx
      by_cases hne : x = t
      · exact ⟨0, hne⟩
      · have := h.dep_par x hne
        obtain ⟨j, hj⟩ := ih (par x) (by omega)
        exact ⟨j + 1, hj⟩
  exact key _ x le_rfl

/-- Position of a vertex of `U` in its chain. -/
private lemma exists_pos (h : TreeRooted T t par dep) (U : Finset W) (ht : t ∉ U) :
    ∃ pos : W → ℕ, ∀ x ∈ U, (par x ∉ U → pos x = 0) ∧ (par x ∈ U → pos x = pos (par x) + 1) := by
  classical
  have hex : ∀ x, ∃ j, par^[j] x ∉ U := by
    intro x
    obtain ⟨j, hj⟩ := h.iterate_root x
    exact ⟨j, hj ▸ ht⟩
  refine ⟨fun x => Nat.find (hex (par x)), fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · exact (Nat.find_eq_zero _).2 h1
  · exact Nat.find_comp_succ (hex (par x)) (hex (par (par x))) (by simpa using h1)

/-- The vertices of a set `U` of vertices of degree two contain many disjoint paths. -/
private lemma blocks (h : TreeRooted T t par dep) [DecidableEq W] (U : Finset W) (ht : t ∉ U)
    (hinj : ∀ x ∈ U, ∀ y ∈ U, par x = par y → par x ∈ U → x = y)
    (hdeg : ∀ x ∈ U, (T.neighborSet x).ncard = 2) (k : ℕ) :
    ∃ (N : ℕ) (β : Fin N → ℕ → W), TreeBare T k N β ∧ (∀ i j, j ≤ k → β i j ∈ U) ∧
      U.card ≤ (k + 1) * ((U.filter fun x => par x ∉ U).card + N) := by
  obtain ⟨pos, hpos⟩ := h.exists_pos U ht
  have hpos' : ∀ x ∈ U, pos x ≠ 0 → par x ∈ U ∧ pos x = pos (par x) + 1 := by
    intro x hx h0
    have h1 : par x ∈ U := by
      by_contra h1
      exact h0 ((hpos x hx).1 h1)
    exact ⟨h1, (hpos x hx).2 h1⟩
  have hit : ∀ i x, x ∈ U → i ≤ pos x → par^[i] x ∈ U ∧ pos (par^[i] x) + i = pos x := by
    intro i
    induction i with
    | zero => intro x hx _; exact ⟨hx, rfl⟩
    | succ i ih =>
      intro x hx hi
      obtain ⟨h1, h2⟩ := hpos' x hx (by omega)
      obtain ⟨h3, h4⟩ := ih (par x) h1 (by omega)
      refine ⟨h3, ?_⟩
      rw [Function.iterate_succ_apply]
      omega
  have hitinj : ∀ i x y, x ∈ U → y ∈ U → i ≤ pos x → i ≤ pos y → par^[i] x = par^[i] y →
      x = y := by
    intro i
    induction i with
    | zero => intro x y _ _ _ _ he; exact he
    | succ i ih =>
      intro x y hx hy hix hiy he
      obtain ⟨h1, h2⟩ := hpos' x hx (by omega)
      obtain ⟨h3, h4⟩ := hpos' y hy (by omega)
      exact hinj x hx y hy (ih (par x) (par y) h1 h3 (by omega) (by omega) he) h1
  set E := U.filter fun x => pos x % (k + 1) = k with hE
  have hEpos : ∀ x ∈ E, x ∈ U ∧ k ≤ pos x := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    refine ⟨h1, ?_⟩
    have := Nat.mod_le (pos x) (k + 1)
    omega
  let e := E.equivFin.symm
  refine ⟨E.card, fun i j => par^[k - j] (e i).1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j i' j' hj hj' he
    obtain ⟨h1, h2⟩ := hEpos _ (e i).2
    obtain ⟨h1', h2'⟩ := hEpos _ (e i').2
    have h3 := (hit (k - j) _ h1 (by omega)).2
    have h3' := (hit (k - j') _ h1' (by omega)).2
    have h4 := (mem_filter.1 (e i).2).2
    have h4' := (mem_filter.1 (e i').2).2
    rw [← he] at h3'
    have h5 : k - j = k - j' := by
      have a1 := Nat.div_add_mod (pos (e i).1) (k + 1)
      have a2 := Nat.div_add_mod (pos (e i').1) (k + 1)
      rw [h4] at a1
      rw [h4'] at a2
      set c := pos (par^[k - j] (e i).1)
      have b1 : (c + (k - j)) % (k + 1) = k := by rw [h3]; exact h4
      have b2 : (c + (k - j')) % (k + 1) = k := by rw [h3']; exact h4'
      have b3 : (k - j) ≡ (k - j') [MOD (k + 1)] := by
        apply Nat.ModEq.add_left_cancel' c
        exact b1.trans b2.symm
      exact b3.eq_of_lt_of_lt (by omega) (by omega)
    refine ⟨?_, by omega⟩
    rw [← h5] at he
    have h6 := hitinj (k - j) _ _ h1 h1' (by omega) (by omega) he
    exact e.injective (Subtype.ext h6)
  · intro i j hj
    obtain ⟨h1, h2⟩ := hEpos _ (e i).2
    have h3 := (hit (k - (j + 1)) _ h1 (by omega)).1
    have h4 := h.adj _ (fun he => ht (he ▸ h3))
    rw [show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact h4.symm
  · intro i j hj
    obtain ⟨h1, h2⟩ := hEpos _ (e i).2
    exact hdeg _ (hit (k - j) _ h1 (by omega)).1
  · intro i j hj
    obtain ⟨h1, h2⟩ := hEpos _ (e i).2
    exact (hit (k - j) _ h1 (by omega)).1
  · have h1 := tree_chain_count U par pos k hinj hpos'
    have h2 : (U.filter fun x => pos x = 0) ⊆ U.filter fun x => par x ∉ U := by
      intro x hx
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h3, fun h5 => ?_⟩
      have := (hpos x h3).2 h5
      omega
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card h2) _))

/-- The part `A` of the tree above the branches `V \ A` has many childless vertices or many bare
paths. -/
private lemma count (h : TreeRooted T t par dep) [Fintype W] [DecidableEq W] {A : Finset W}
    (htA : t ∈ A)
    (hpar : ∀ x ∈ A, x ≠ t → par x ∈ A)
    (hchild : ∀ x, x ≠ t → par x ≠ t → par x ∈ A → x ∈ A) (k : ℕ) :
    ∃ (N : ℕ) (β : Fin N → ℕ → W), TreeBare T k N β ∧
      A.card ≤ (k + 1) * N +
        2 * (k + 2) * (A.filter fun x => x ≠ t ∧ ∀ y, y ≠ t → par y ≠ x).card + 1 := by
  set A' := A.erase t with hA'
  set ch : W → Finset W := fun x => A'.filter fun y => par y = x with hch
  have hchmem : ∀ x y, x ∈ A' → y ≠ t → par y = x → y ∈ ch x := by
    intro x y hx hy hyx
    obtain ⟨h1, h2⟩ := mem_erase.1 hx
    exact mem_filter.2 ⟨mem_erase.2 ⟨hy, hchild y hy (hyx ▸ h1) (hyx ▸ h2)⟩, hyx⟩
  set Λ := A'.filter fun x => (ch x).card = 0 with hΛ
  set U := A'.filter fun x => (ch x).card = 1 with hU
  set B := A'.filter fun x => 2 ≤ (ch x).card with hB
  have hcA : A.card = A'.card + 1 := (card_erase_add_one htA).symm
  have hcA' : A'.card = Λ.card + U.card + B.card := by
    have h1 := card_filter_add_card_filter_not (s := A') (fun x => (ch x).card = 0)
    have h2 := card_filter_add_card_filter_not (s := A'.filter fun x => ¬ (ch x).card = 0)
      (fun x => (ch x).card = 1)
    rw [filter_filter, filter_filter] at h2
    have h3 : (A'.filter fun x => ¬ (ch x).card = 0 ∧ (ch x).card = 1) = U := by
      apply filter_congr
      intro x _
      omega
    have h4 : (A'.filter fun x => ¬ (ch x).card = 0 ∧ ¬ (ch x).card = 1) = B := by
      apply filter_congr
      intro x _
      omega
    rw [h3, h4] at h2
    rw [← hΛ] at h1
    omega
  have hsum : A'.card = ∑ x ∈ A, (ch x).card :=
    card_eq_sum_card_fiberwise (f := par) (s := A') (t := A) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_erase.1 (mem_coe.1 hx)
      exact mem_coe.2 (hpar x h2 h1))
  have hsum2 : ∑ x ∈ A, (ch x).card = (ch t).card + U.card + ∑ x ∈ B, (ch x).card := by
    rw [← add_sum_erase _ _ htA, add_assoc]
    congr 1
    have h0 : ∀ x ∈ A', (ch x).card = (if (ch x).card = 1 then 1 else 0) +
        (if 2 ≤ (ch x).card then (ch x).card else 0) := by
      intro x _
      split_ifs <;> omega
    rw [sum_congr rfl h0, sum_add_distrib, hU, hB, card_filter, sum_filter]
  have hB2 : 2 * B.card ≤ ∑ x ∈ B, (ch x).card := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2
  have hUn : ∀ x ∈ U, ∃ y, ch x = {y} := fun x hx => card_eq_one.1 (mem_filter.1 hx).2
  have htU : t ∉ U := fun hx => notMem_erase t A (mem_filter.1 hx).1
  obtain ⟨N, β, hβ, _, hc⟩ := h.blocks U htU (by
    intro x hx y hy he hp
    obtain ⟨z, hz⟩ := hUn _ hp
    have h1 := hchmem _ x (mem_filter.1 hp).1 (fun h => htU (h ▸ hx)) rfl
    have h2 := hchmem _ y (mem_filter.1 hp).1 (fun h => htU (h ▸ hy)) he.symm
    rw [hz, mem_singleton] at h1 h2
    rw [h1, h2]) (by
    intro x hx
    obtain ⟨z, hz⟩ := hUn _ hx
    have hxt : x ≠ t := fun h => htU (h ▸ hx)
    have hzc : z ∈ ch x := by rw [hz]; exact mem_singleton_self z
    obtain ⟨h1, h2⟩ := mem_filter.1 hzc
    have hzt : z ≠ t := (mem_erase.1 h1).1
    have h3 : T.neighborSet x = {par x, z} := by
      ext y
      constructor
      · intro hy
        rcases h.compat x y hy with h4 | h4
        · exact Or.inl h4.2.symm
        · have := hchmem x y (mem_filter.1 hx).1 h4.1 h4.2
          rw [hz, mem_singleton] at this
          exact Or.inr this
      · rintro (rfl | rfl)
        · exact h.adj x hxt
        · have := h.adj y hzt
          rw [h2] at this
          exact this.symm
    rw [h3, Set.ncard_pair]
    intro he
    exact h.par_ne hzt (by rw [h2, he])) k
  refine ⟨N, β, hβ, ?_⟩
  have htop : (U.filter fun x => par x ∉ U).card ≤ (ch t).card + ∑ x ∈ B, (ch x).card := by
    have h1 : (U.filter fun x => par x ∉ U) ⊆ ch t ∪ B.biUnion ch := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have hxA := (mem_filter.1 h1).1
      obtain ⟨hxt, hxA'⟩ := mem_erase.1 hxA
      by_cases h3 : par x = t
      · exact mem_union_left _ (mem_filter.2 ⟨hxA, h3⟩)
      · have h4 : par x ∈ A' := mem_erase.2 ⟨h3, hpar x hxA' hxt⟩
        have h5 : x ∈ ch (par x) := mem_filter.2 ⟨hxA, rfl⟩
        refine mem_union_right _ (mem_biUnion.2 ⟨par x, mem_filter.2 ⟨h4, ?_⟩, h5⟩)
        have h6 : 0 < (ch (par x)).card := card_pos.2 ⟨x, h5⟩
        have h7 : (ch (par x)).card ≠ 1 := fun h7 => h2 (mem_filter.2 ⟨h4, h7⟩)
        omega
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hΛ2 : Λ.card ≤ (A.filter fun x => x ≠ t ∧ ∀ y, y ≠ t → par y ≠ x).card := by
    apply card_le_card
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_erase.1 h1
    refine mem_filter.2 ⟨h4, h3, fun y hy hyx => ?_⟩
    have := card_pos.2 ⟨y, hchmem x y h1 hy hyx⟩
    omega
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hΛ2) _) 1)
  have h1 : (U.filter fun x => par x ∉ U).card ≤ 2 * Λ.card := by omega
  have h2 : U.card ≤ (k + 1) * (2 * Λ.card + N) :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _))
  have h3 : A.card ≤ U.card + 2 * Λ.card + 1 := by omega
  have h4 : (k + 1) * (2 * Λ.card + N) + 2 * Λ.card = (k + 1) * N + 2 * (k + 2) * Λ.card := by
    ring
  omega

end TreeRooted
end TreeBPart

/-! ### Splitting a tree at a vertex -/

section TreeCPart
open Finset Filter

open scoped Classical in
/-- The descendants of `t`, with `t` itself. -/
private noncomputable def treeDesc {W : Type*} [Fintype W] (par : W → W) (t : W) : Finset W :=
  univ.filter fun x => ∃ j, par^[j] x = t

private lemma mem_treeDesc {W : Type*} [Fintype W] {par : W → W} {t x : W} :
    x ∈ treeDesc par t ↔ ∃ j, par^[j] x = t := by simp [treeDesc]

namespace TreeRooted
variable {W : Type*} {T : SimpleGraph W} {ρ : W} {par : W → W} {dep : W → ℕ} [Fintype W]

private lemma desc_par {t x : W} (hx : x ∈ treeDesc par t) (hxt : x ≠ t)
    : par x ∈ treeDesc par t := by
  obtain ⟨j, hj⟩ := mem_treeDesc.1 hx
  cases j with
  | zero => exact absurd hj hxt
  | succ j => exact mem_treeDesc.2 ⟨j, hj⟩

private lemma desc_of_par {t x : W} (hx : par x ∈ treeDesc par t) : x ∈ treeDesc par t := by
  obtain ⟨j, hj⟩ := mem_treeDesc.1 hx
  exact mem_treeDesc.2 ⟨j + 1, hj⟩

private lemma side_desc [DecidableEq W] (h : TreeRooted T ρ par dep) (t : W) :
    TreeSide T t ((treeDesc par t).erase t) := by
  refine ⟨notMem_erase _ _, fun x y hxy hx => ?_⟩
  obtain ⟨hxt, hx⟩ := mem_erase.1 hx
  by_cases hy : y = t
  · exact Or.inl hy
  refine Or.inr (mem_erase.2 ⟨hy, ?_⟩)
  rcases h.compat x y hxy with h1 | h1
  · rw [← h1.2]
    exact desc_par hx hxt
  · apply desc_of_par
    rw [h1.2]
    exact hx

private lemma side_compl [DecidableEq W] (h : TreeRooted T ρ par dep) (t : W) :
    TreeSide T t (univ \ treeDesc par t) := by
  refine ⟨fun ht => (mem_sdiff.1 ht).2 (mem_treeDesc.2 ⟨0, rfl⟩), fun x y hxy hx => ?_⟩
  have hx := (mem_sdiff.1 hx).2
  by_cases hy : y = t
  · exact Or.inl hy
  refine Or.inr (mem_sdiff.2 ⟨mem_univ _, fun hyd => ?_⟩)
  rcases h.compat x y hxy with h1 | h1
  · rw [← h1.2] at hyd
    exact hx (desc_of_par hyd)
  · have := desc_par hyd hy
    rw [h1.2] at this
    exact hx this

/-- Splitting `S` at a vertex `t` of maximal depth with more than `q` descendants in `S`. -/
private lemma split [DecidableEq W] (h : TreeRooted T ρ par dep) {Δ : ℕ}
    (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ) (S : Finset W) (q : ℕ) (hq : q + 1 ≤ S.card) :
    ∃ t, q + 1 ≤ (S ∩ treeDesc par t).card ∧ (S ∩ (treeDesc par t).erase t).card ≤ Δ * q := by
  have hne : (univ.filter fun t => q + 1 ≤ (S ∩ treeDesc par t).card).Nonempty := by
    refine ⟨ρ, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have h1 : treeDesc par ρ = univ :=
      eq_univ_of_forall fun x => mem_treeDesc.2 (h.iterate_root x)
    rwa [h1, inter_univ]
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ dep hne
  refine ⟨t, (mem_filter.1 ht).2, ?_⟩
  set C : Finset W := univ.filter fun y => y ≠ ρ ∧ par y = t with hC
  have hCc : C.card ≤ Δ := by
    refine le_trans ?_ (hdeg t)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    obtain ⟨_, hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
    have := h.adj y hy1
    rw [hy2] at this
    exact this.symm
  have hsub : S ∩ (treeDesc par t).erase t ⊆ C.biUnion fun c => S ∩ treeDesc par c := by
    intro x hx
    obtain ⟨hxS, hx⟩ := mem_inter.1 hx
    obtain ⟨hxt, hx⟩ := mem_erase.1 hx
    have hx := mem_treeDesc.1 hx
    classical
    have h1 := Nat.find_spec hx
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hx = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0] at h1
      exact hxt h1
    rw [hj, Function.iterate_succ_apply'] at h1
    have h2 : par^[j] x ≠ t := Nat.find_min hx (by omega)
    refine mem_biUnion.2 ⟨par^[j] x, mem_filter.2 ⟨mem_univ _, fun h3 => ?_, h1⟩,
      mem_inter.2 ⟨hxS, mem_treeDesc.2 ⟨j, rfl⟩⟩⟩
    rw [h3, h.root] at h1
    exact h2 (h3.trans h1)
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ q ?_).trans
    (Nat.mul_le_mul_right _ hCc))
  intro c hc
  obtain ⟨_, h1, h2⟩ := mem_filter.1 hc
  by_contra h3
  have h4 := hmax c (mem_filter.2 ⟨mem_univ _, by omega⟩)
  have h5 := h.dep_par c h1
  rw [h2] at h5
  omega

omit [Fintype W] in
/-- Parents of childless vertices. -/
private lemma leaf_parents [Finite W] [DecidableEq W] (h : TreeRooted T ρ par dep) {Δ : ℕ}
    (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ) (Λ : Finset W)
    (hΛ : ∀ x ∈ Λ, x ≠ ρ ∧ ∀ y, y ≠ ρ → par y ≠ x) :
    ∃ lf : W → W, Λ.card ≤ Δ * (Λ.image par).card ∧
      ∀ q ∈ Λ.image par, T.neighborSet (lf q) = {q} := by
  have := Fintype.ofFinite W
  have h1 : ∀ q, ∃ x, q ∈ Λ.image par → x ∈ Λ ∧ par x = q := by
    intro q
    by_cases hq : q ∈ Λ.image par
    · obtain ⟨x, hx⟩ := mem_image.1 hq
      exact ⟨x, fun _ => hx⟩
    · exact ⟨q, fun h => absurd h hq⟩
  choose lf hlf using h1
  refine ⟨lf, card_le_mul_card_image _ _ fun q _ => ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hdeg q)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
    have := h.adj y (hΛ y hy1).1
    rw [hy2] at this
    exact this.symm
  · obtain ⟨h2, h3⟩ := hlf q hq
    obtain ⟨h4, h5⟩ := hΛ _ h2
    ext y
    constructor
    · intro hy
      rcases h.compat _ y hy with h6 | h6
      · exact h6.2.symm.trans h3
      · exact absurd h6.2 (h5 y h6.1)
    · rintro rfl
      have := h.adj _ h4
      rwa [h3] at this

end TreeRooted

private lemma tree_trim_leaves {W : Type*} [DecidableEq W] {T : SimpleGraph W} {Q : Finset W}
    {lf : W → W} (hlf : ∀ q ∈ Q, T.neighborSet (lf q) = {q}) (t : W) (D S : Finset W)
    (hS : S ⊆ Q) :
    S.card ≤ (S ∩ D).card + (Q.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t).card + 2 := by
  have h1 : S ⊆ (S ∩ D) ∪ (Q.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t) ∪
      ({t} ∪ Q.filter fun q => lf q = t) := by
    intro q hq
    have := hS hq
    simp only [mem_union, mem_inter, mem_filter, mem_singleton]
    tauto
  have h2 : (Q.filter fun q => lf q = t).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    have h3 := hlf a ha1
    have h4 := hlf b hb1
    rw [ha2] at h3
    rw [hb2, h3] at h4
    exact Set.singleton_injective h4
  have h3 := card_le_card h1
  have h4 := card_union_le ((S ∩ D) ∪ (Q.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t))
    ({t} ∪ Q.filter fun q => lf q = t)
  have h5 := card_union_le (S ∩ D) (Q.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t)
  have h6 := card_union_le {t} (Q.filter fun q => lf q = t)
  rw [card_singleton] at h6
  omega

/-- The bare paths of a family that avoid `D` and `t`. -/
private lemma tree_filter_bare {W : Type*} {T : SimpleGraph W} {k N : ℕ}
    {β : Fin N → ℕ → W} (hβ : TreeBare T k N β) {t : W} {D : Finset W} (hD : TreeSide T t D) :
    ∃ I : Finset (Fin N), (∀ i ∈ I, ∀ j, j ≤ k → β i j ≠ t ∧ β i j ∉ D) ∧
      (k + 1) * N ≤ (k + 1) * (I.card + 1) + D.card := by
  classical
  set I : Finset (Fin N) := univ.filter fun i => ∀ j, j ≤ k → β i j ≠ t ∧ β i j ∉ D with hI
  set I₁ : Finset (Fin N) := univ.filter fun i => ∃ j, j ≤ k ∧ β i j = t with hI₁
  set I₂ : Finset (Fin N) := univ.filter fun i => ∀ j, j ≤ k → β i j ∈ D with hI₂
  refine ⟨I, fun i hi => (mem_filter.1 hi).2, ?_⟩
  have h1 : (univ : Finset (Fin N)) ⊆ I ∪ I₁ ∪ I₂ := by
    intro i _
    by_cases hi1 : i ∈ I₁
    · exact mem_union_left _ (mem_union_right _ hi1)
    have hnt : ∀ j, j ≤ k → β i j ≠ t := fun j hj he =>
      hi1 (mem_filter.2 ⟨mem_univ _, j, hj, he⟩)
    by_cases hi : i ∈ I
    · exact mem_union_left _ (mem_union_left _ hi)
    refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨j₀, hj₀, hj₀D⟩ : ∃ j, j ≤ k ∧ β i j ∈ D := by
      by_contra hno
      push Not at hno
      exact hi (mem_filter.2 ⟨mem_univ _, fun j hj => ⟨hnt j hj, hno j hj⟩⟩)
    have hstep : ∀ j, j < k → (β i j ∈ D ↔ β i (j + 1) ∈ D) := by
      intro j hj
      constructor
      · intro h
        exact (hD.2 _ _ (hβ.adj i j hj) h).resolve_left (hnt _ hj)
      · intro h
        exact (hD.2 _ _ (hβ.adj i j hj).symm h).resolve_left (hnt _ hj.le)
    have hall : ∀ j, j ≤ k → (β i j ∈ D ↔ β i 0 ∈ D) := by
      intro j
      induction j with
      | zero => intro _; exact Iff.rfl
      | succ j ih => intro hj; exact (hstep j hj).symm.trans (ih (by omega))
    intro j hj
    exact (hall j hj).2 ((hall j₀ hj₀).1 hj₀D)
  have h2 : I₁.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨_, j, hj, h3⟩ := mem_filter.1 ha
    obtain ⟨_, j', hj', h4⟩ := mem_filter.1 hb
    exact (hβ.inj a j b j' hj hj' (h3.trans h4.symm)).1
  have h3 : (k + 1) * I₂.card ≤ D.card := by
    have h4 : (I₂ ×ˢ range (k + 1)).card ≤ D.card := by
      refine card_le_card_of_injOn (fun p => β p.1 p.2) ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
        exact (mem_filter.1 hp1).2 p.2 (Nat.lt_succ_iff.1 (mem_range.1 hp2))
      · intro p hp p' hp' he
        obtain ⟨_, hp2⟩ := mem_product.1 (mem_coe.1 hp)
        obtain ⟨_, hp2'⟩ := mem_product.1 (mem_coe.1 hp')
        obtain ⟨h5, h6⟩ := hβ.inj p.1 p.2 p'.1 p'.2 (Nat.lt_succ_iff.1 (mem_range.1 hp2))
          (Nat.lt_succ_iff.1 (mem_range.1 hp2')) he
        exact Prod.ext h5 h6
    rwa [card_product, card_range, mul_comm] at h4
  have h5 := card_le_card h1
  have h6 := card_union_le (I ∪ I₁) I₂
  have h7 := card_union_le I I₁
  rw [card_univ, Fintype.card_fin] at h5
  have h8 : N ≤ (I.card + 1) + I₂.card := by omega
  calc (k + 1) * N ≤ (k + 1) * ((I.card + 1) + I₂.card) := Nat.mul_le_mul_left _ h8
    _ = (k + 1) * (I.card + 1) + (k + 1) * I₂.card := by ring
    _ ≤ _ := Nat.add_le_add_left h3 _

/-- Truncating and re-indexing a family of bare paths. -/
private lemma tree_truncate_bare {W : Type*} {T : SimpleGraph W} {k N : ℕ}
    {β : Fin N → ℕ → W} (hβ : TreeBare T k N β) (I : Finset (Fin N)) {M : ℕ} (hM : M ≤ I.card) :
    ∃ e : Fin M → Fin N, (∀ i, e i ∈ I) ∧ TreeBare T k M fun i => β (e i) := by
  let e : Fin M → Fin N := fun i => (I.equivFin.symm (Fin.castLE hM i)).1
  have he : Function.Injective e := fun a b hab =>
    Fin.castLE_injective hM (I.equivFin.symm.injective (Subtype.ext hab))
  refine ⟨e, fun i => (I.equivFin.symm (Fin.castLE hM i)).2, ?_, ?_, ?_⟩
  · intro i j i' j' hj hj' h
    obtain ⟨h1, h2⟩ := hβ.inj _ _ _ _ hj hj' h
    exact ⟨he h1, h2⟩
  · exact fun i j hj => hβ.adj _ j hj
  · exact fun i j hj => hβ.deg _ j hj
end TreeCPart

/-! ### Leaves and bare paths in bounded degree trees -/

section TreePart
open Finset Filter

/-- `T` has at least `n / (8 k)` disjoint bare paths of length `k`. -/
private def TreeMany {W : Type*} (T : SimpleGraph W) (n k : ℕ) : Prop :=
  ∃ (N : ℕ) (β : Fin N → ℕ → W), TreeBare T k N β ∧ n ≤ 8 * (k * N)

/-- Enough bare paths avoid `t` and `D`. -/
private lemma tree_paths {W : Type*} {T : SimpleGraph W} {n k b w Δ : ℕ}
    (hT : TreeMany T n k) (hb : b = 10000 * (Δ + 1) ^ 2) (hk : 1 ≤ k) (hbk : b * k ≤ n)
    (hw : b * w ≤ n) {t : W} {D : Finset W} (hD : TreeSide T t D) (hDc : D.card ≤ Δ * w) :
    ∃ β : Fin (n / (b * k)) → ℕ → W, TreeBare T k _ β ∧
      ∀ i j, j ≤ k → β i j ≠ t ∧ β i j ∉ D := by
  classical
  obtain ⟨N, β, hβ, hN⟩ := hT
  obtain ⟨I, hI, hc⟩ := tree_filter_bare hβ hD
  have h1 : 10000 * (Δ + 1) ≤ b := by rw [hb]; nlinarith
  have h2 : 10000 * (Δ * w) ≤ n := by
    have : 10000 * (Δ + 1) * w ≤ b * w := Nat.mul_le_mul_right _ h1
    nlinarith
  have h3 : 10000 * k ≤ n := by
    have : 10000 * k ≤ b * k := Nat.mul_le_mul_right _ (by omega)
    omega
  have h4 : (k + 1) * (I.card + 1) ≤ 2 * (k * I.card) + 2 * k := by nlinarith
  have h5 : n ≤ 10000 * (k * I.card) := by nlinarith
  have h6 : n / (b * k) ≤ I.card := by
    apply Nat.div_le_of_le_mul
    have : 10000 * (k * I.card) ≤ b * (k * I.card) := Nat.mul_le_mul_right _ (by omega)
    rw [mul_assoc]
    omega
  obtain ⟨e, he, hb'⟩ := tree_truncate_bare hβ I h6
  exact ⟨_, hb', fun i j hj => hI _ (he i) j hj⟩

private lemma tree_case_leaves {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree)
    {n k b Δ : ℕ} (hn : Fintype.card W = n) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ)
    (hP : ¬ TreeMany T n k) (hb : b = 10000 * (Δ + 1) ^ 2) (hk : 1 ≤ k) (hbk : b * k ≤ n) :
    ∃ (t : W) (par : W → W) (dep : W → ℕ) (D3 : Finset W) (β : Fin 0 → ℕ → W) (Q : Finset W)
      (lf : W → W), Shape Δ 2 t par dep D3 β Q lf ∧ n ≤ b * k * Q.card ∧ n ≤ 3 * D3.card ∧
        Compat T t par := by
  obtain ⟨ρ⟩ := hT.connected.nonempty
  obtain ⟨par, dep, h⟩ := tree_exists_rooted hT ρ
  obtain ⟨N, β, hβ, hc⟩ := h.count (A := univ) (mem_univ _) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ => mem_univ _) k
  have hN : 8 * (k * N) < n := by
    by_contra hN
    exact hP ⟨N, β, hβ, by omega⟩
  set Λ : Finset W := univ.filter fun x => x ≠ ρ ∧ ∀ y, y ≠ ρ → par y ≠ x with hΛ
  obtain ⟨lf, hl1, hl2⟩ := h.leaf_parents hdeg Λ fun x hx => (mem_filter.1 hx).2
  set Q₀ := Λ.image par with hQ₀
  rw [card_univ, hn] at hc
  have h1 : 10000 * (Δ + 1) ≤ b := by rw [hb]; nlinarith
  have hbn : b ≤ n := le_trans (Nat.le_mul_of_pos_right _ hk) hbk
  have h2 : n ≤ 12 * (k * Λ.card) := by nlinarith
  have h3 : n ≤ 12 * (Δ * (k * Q₀.card)) := by
    have : k * Λ.card ≤ k * (Δ * Q₀.card) := Nat.mul_le_mul_left _ hl1
    have e : k * (Δ * Q₀.card) = Δ * (k * Q₀.card) := by ring
    omega
  have h4 : b ≤ 12 * (Δ * Q₀.card) := by
    have : b * k ≤ 12 * (Δ * Q₀.card) * k := by
      have e : 12 * (Δ * Q₀.card) * k = 12 * (Δ * (k * Q₀.card)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right this hk
  have h5 : 800 * (Δ + 1) ≤ Q₀.card := by
    by_contra h5
    push Not at h5
    rw [hb] at h4
    have : Δ * Q₀.card ≤ (Δ + 1) * (800 * (Δ + 1)) := Nat.mul_le_mul (by omega) h5.le
    nlinarith
  obtain ⟨q, hq1, hq2⟩ : ∃ q, 2 * (Δ + 1) * q ≤ Q₀.card ∧ Q₀.card < 2 * (Δ + 1) * (q + 1) := by
    refine ⟨Q₀.card / (2 * (Δ + 1)), Nat.mul_div_le _ _, ?_⟩
    exact Nat.lt_mul_div_succ _ (by omega)
  have hq3 : 399 ≤ q := by
    by_contra hq
    have : 2 * (Δ + 1) * (q + 1) ≤ 2 * (Δ + 1) * 400 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq4 : q + 1 ≤ Q₀.card := by nlinarith
  obtain ⟨t, ht1, ht2⟩ := h.split hdeg Q₀ q hq4
  have hfin : ∀ D : Finset W, TreeSide T t D → n ≤ 3 * D.card →
      Q₀.card ≤ 4 * (Δ + 1) * (Q₀.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t).card →
      ∃ (t : W) (par : W → W) (dep : W → ℕ) (D3 : Finset W) (β : Fin 0 → ℕ → W) (Q : Finset W)
      (lf : W → W), Shape Δ 2 t par dep D3 β Q lf ∧ n ≤ b * k * Q.card ∧ n ≤ 3 * D3.card ∧
        Compat T t par := by
    intro D hD hDc hQc
    obtain ⟨par', dep', β', hs, hcm⟩ := tree_shape hT hdeg hD (k := 2) (N := 0)
      (β := fun i _ => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      (fun i => i.elim0) (Q := Q₀.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t) (lf := lf)
      (fun q hq => by
        obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 hq
        exact ⟨a2, a3, a4, hl2 q a1⟩)
    refine ⟨t, par', dep', D, β', _, lf, hs, ?_, hDc, hcm⟩
    set c := (Q₀.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t).card
    calc n ≤ 12 * (Δ * (k * Q₀.card)) := h3
      _ ≤ 12 * ((Δ + 1) * (k * (4 * (Δ + 1) * c))) := by gcongr; omega
      _ = 48 * (Δ + 1) ^ 2 * (k * c) := by ring
      _ ≤ 10000 * (Δ + 1) ^ 2 * (k * c) := by gcongr; omega
      _ = b * k * c := by rw [hb]; ring
  have hsz : (treeDesc par t).card + (univ \ treeDesc par t).card = n := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn]
    have := card_le_univ (treeDesc par t)
    omega
  have hsz2 : ((treeDesc par t).erase t).card + 1 = (treeDesc par t).card :=
    card_erase_add_one (mem_treeDesc.2 ⟨0, rfl⟩)
  by_cases hbig : n ≤ 3 * ((treeDesc par t).erase t).card
  · refine hfin _ (h.side_desc t) hbig ?_
    have h6 := tree_trim_leaves hl2 t ((treeDesc par t).erase t) Q₀ Subset.rfl
    have h7 : 2 * (Δ * q) ≤ Q₀.card := by nlinarith
    set c := (Q₀.filter fun q => q ≠ t ∧ q ∉ (treeDesc par t).erase t ∧ lf q ≠ t).card
    have h8 : Q₀.card ≤ 4 * c := by omega
    nlinarith
  · refine hfin _ (h.side_compl t) (by omega) ?_
    have h6 := tree_trim_leaves hl2 t (univ \ treeDesc par t) (Q₀ ∩ treeDesc par t)
      inter_subset_left
    have h7 : (Q₀ ∩ treeDesc par t) ∩ (univ \ treeDesc par t) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      exact (mem_sdiff.1 hx2).2 (mem_inter.1 hx1).2
    rw [h7, card_empty] at h6
    set c := (Q₀.filter fun q => q ≠ t ∧ q ∉ univ \ treeDesc par t ∧ lf q ≠ t).card
    have h8 : q + 1 ≤ 2 * c := by omega
    calc Q₀.card ≤ 2 * (Δ + 1) * (q + 1) := hq2.le
      _ ≤ 2 * (Δ + 1) * (2 * c) := Nat.mul_le_mul_left _ h8
      _ = _ := by ring

private lemma tree_case_mid {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree)
    {n k b Δ : ℕ} (hn : Fintype.card W = n) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ)
    (hP : TreeMany T n k) (hP' : ¬ TreeMany T n (k + 1)) (hb : b = 10000 * (Δ + 1) ^ 2)
    (hk : 3 ≤ k) (hbk : b * k ≤ n) (w : ℕ) (hw : b * w ≤ n) :
    ∃ (t : W) (par : W → W) (dep : W → ℕ) (D3 : Finset W) (β : Fin (n / (b * k)) → ℕ → W)
      (Q : Finset W) (lf : W → W), Shape Δ k t par dep D3 β Q lf ∧ n / (b * k) ≤ Q.card ∧
        w ≤ D3.card ∧ D3.card ≤ Δ * w ∧ Compat T t par := by
  obtain ⟨ρ⟩ := hT.connected.nonempty
  obtain ⟨par₀, dep₀, h₀⟩ := tree_exists_rooted hT ρ
  have h1 : 10000 * (Δ + 1) ≤ b := by rw [hb]; nlinarith
  have hbn : b ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hbk
  have hw' : w + 1 ≤ (univ : Finset W).card := by
    rw [card_univ, hn]
    have : 2 * w ≤ b * w := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨t, ht1, ht2⟩ := h₀.split hdeg univ w hw'
  rw [univ_inter] at ht1 ht2
  have hD := h₀.side_desc t
  have hsz2 : ((treeDesc par₀ t).erase t).card + 1 = (treeDesc par₀ t).card :=
    card_erase_add_one (mem_treeDesc.2 ⟨0, rfl⟩)
  set D := (treeDesc par₀ t).erase t with hDdef
  obtain ⟨par, dep, h⟩ := tree_exists_rooted hT t
  have hup : ∀ x ∈ univ \ D, x ≠ t → par x ∈ univ \ D := by
    intro x hx hxt
    refine mem_sdiff.2 ⟨mem_univ _, fun hp => ?_⟩
    rcases hD.2 (par x) x (h.adj x hxt).symm hp with h2 | h2
    · exact hxt h2
    · exact (mem_sdiff.1 hx).2 h2
  obtain ⟨N, β, hβ, hc⟩ := h.count (A := univ \ D) (mem_sdiff.2 ⟨mem_univ _, hD.1⟩) hup (by
    intro x hxt hpt hx
    refine mem_sdiff.2 ⟨mem_univ _, fun hxD => ?_⟩
    rcases hD.2 x (par x) (h.adj x hxt) hxD with h2 | h2
    · exact hpt h2
    · exact (mem_sdiff.1 hx).2 h2) (k + 1)
  have hN : 8 * ((k + 1) * N) < n := by
    by_contra hN
    exact hP' ⟨N, β, hβ, by omega⟩
  set Λ : Finset W := (univ \ D).filter fun x => x ≠ t ∧ ∀ y, y ≠ t → par y ≠ x with hΛ
  obtain ⟨lf, hl1, hl2⟩ := h.leaf_parents hdeg Λ fun x hx => (mem_filter.1 hx).2
  set Q₀ := Λ.image par with hQ₀
  have hQD : Q₀ ∩ D = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx1
    obtain ⟨hy1, hy2, _⟩ := mem_filter.1 hy
    exact (mem_sdiff.1 (hup y hy1 hy2)).2 hx2
  have hdc : (univ \ D).card + D.card = n := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn]
    have := card_le_univ D
    omega
  have h2 : 10000 * (Δ * w) ≤ n := by
    have : 10000 * (Δ + 1) * w ≤ b * w := Nat.mul_le_mul_right _ h1
    nlinarith
  have hkb : 10000 * (Δ + 1) * k ≤ n := (Nat.mul_le_mul_right _ h1).trans hbk
  have h3 : n ≤ 8 * (k * Λ.card) := by nlinarith
  have h4 := tree_trim_leaves hl2 t D Q₀ Subset.rfl
  rw [hQD, card_empty] at h4
  set Q := Q₀.filter fun q => q ≠ t ∧ q ∉ D ∧ lf q ≠ t with hQ
  have h5 : n ≤ b * k * Q.card := by
    have e1 : k * Λ.card ≤ k * (Δ * (Q.card + 2)) :=
      Nat.mul_le_mul_left _ (hl1.trans (Nat.mul_le_mul_left _ (by omega)))
    have e2 : k * (Δ * (Q.card + 2)) = Δ * k * Q.card + 2 * (Δ * k) := by ring
    have e3 : 10000 * (Δ * k) ≤ n := by nlinarith
    have e4 : n ≤ 10000 * (Δ * k * Q.card) := by omega
    have e5 : 10000 * (Δ * k * Q.card) ≤ b * k * Q.card := by
      have : 10000 * Δ * (k * Q.card) ≤ b * (k * Q.card) := Nat.mul_le_mul_right _ (by omega)
      calc _ = 10000 * Δ * (k * Q.card) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    omega
  obtain ⟨γ, hγ, hγ'⟩ := tree_paths hP hb (by omega) hbk hw hD ht2
  obtain ⟨par', dep', β', hs, hcm⟩ := tree_shape hT hdeg hD hγ hγ' (Q := Q) (lf := lf)
    (fun q hq => by
      obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 hq
      exact ⟨a2, a3, a4, hl2 q a1⟩)
  exact ⟨t, par', dep', D, β', Q, lf, hs, Nat.div_le_of_le_mul h5, by omega, ht2, hcm⟩

/-- A tree has many leaves (then it splits at a vertex `t` into large branches `D3` and a part with
many leaves), or for some `k` many bare paths of length `k` and many leaves, or many bare paths of
length `k₁`. -/
private theorem tree_cases (Δ : ℕ) : ∃ b : ℕ, 0 < b ∧ ∀ n k₀ k₁ : ℕ, b ≤ k₀ → k₀ ≤ k₁ → b * k₁ ≤ n →
    ∀ T : SimpleGraph (Fin n), T.IsTree → (∀ v, (T.neighborSet v).ncard ≤ Δ) →
    (∃ (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
      (β : Fin 0 → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
      Shape Δ 2 t par dep D3 β Q lf ∧ n ≤ b * k₀ * Q.card ∧ n ≤ 3 * D3.card ∧ Compat T t par) ∨
    (∃ k, k₀ ≤ k ∧ k < k₁ ∧ ∀ w, b * w ≤ n →
      ∃ (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
        (β : Fin (n / (b * k)) → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
        Shape Δ k t par dep D3 β Q lf ∧ n / (b * k) ≤ Q.card ∧ w ≤ D3.card ∧ D3.card ≤ Δ * w ∧
          Compat T t par) ∨
    ∃ (t : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (D3 : Finset (Fin n))
      (β : Fin (n / (b * k₁)) → ℕ → Fin n) (Q : Finset (Fin n)) (lf : Fin n → Fin n),
      Shape Δ k₁ t par dep D3 β Q lf ∧ D3 = ∅ ∧ Compat T t par := by
  obtain ⟨b, hb⟩ : ∃ b, b = 10000 * (Δ + 1) ^ 2 := ⟨_, rfl⟩
  have hb0 : 10000 ≤ b := by
    rw [hb]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨b, by omega, fun n k₀ k₁ h0 h01 h1 T hT hdeg => ?_⟩
  by_cases hP0 : TreeMany T n k₀
  swap
  · left
    exact tree_case_leaves hT (Fintype.card_fin n) hdeg hP0 hb (by omega)
      ((Nat.mul_le_mul_left _ h01).trans h1)
  right
  by_cases hP1 : TreeMany T n k₁
  · right
    obtain ⟨t⟩ := hT.connected.nonempty
    have hD : TreeSide T t ∅ := ⟨notMem_empty _, fun _ _ _ hx => absurd hx (notMem_empty _)⟩
    obtain ⟨γ, hγ, hγ'⟩ := tree_paths (w := 0) hP1 hb (by omega) h1 (by simp) hD (by simp)
    obtain ⟨par', dep', β', hs, hcm⟩ := tree_shape hT hdeg hD hγ hγ' (Q := ∅) (lf := id)
      (fun q hq => absurd hq (notMem_empty _))
    exact ⟨t, par', dep', ∅, β', ∅, id, hs, rfl, hcm⟩
  · left
    obtain ⟨k, hk0, hk1, hk, hk'⟩ : ∃ k, k₀ ≤ k ∧ k < k₁ ∧ TreeMany T n k ∧
        ¬ TreeMany T n (k + 1) := by
      by_contra hno
      push Not at hno
      have key : ∀ k, k₀ ≤ k → k ≤ k₁ → TreeMany T n k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; exact hP0
        | succ k hk ih => intro hk1; exact hno k hk hk1 (ih (by omega))
      exact hP1 (key k₁ h01 le_rfl)
    exact ⟨k, hk0, hk1, fun w hw => tree_case_mid hT (Fintype.card_fin n) hdeg hk hk' hb
      (by omega) ((Nat.mul_le_mul_left _ hk1.le).trans h1) w hw⟩
end TreePart

/-! ### Trees with many leaves -/

section CaseAPart
open Finset Filter unitInterval

private lemma cab_lep {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (h : C * Real.log n ≤ n) :
    ((logEdgeProb C n : I) : ℝ) = C * Real.log n / n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : C * Real.log n / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hC (Real.log_natCast_nonneg n)) h0, div_le_one_of_le₀ h h0⟩
  rw [logEdgeProb, Set.projIcc_of_mem zero_le_one h1]

private lemma cab_tendsto_logn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `X * log n ^ 4 ≤ n` for large `n`. -/
private lemma cab_log_pow (X : ℝ) : ∀ᶠ n : ℕ in atTop, X * Real.log n ^ 4 ≤ n := by
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have h3 := (h2.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul X
  rw [mul_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  simp only [Function.comp_apply] at hn
  rw [← mul_div_assoc, div_lt_one h0'] at hn
  exact hn.le

private lemma cab_pow_range {D m : ℕ} (hD : 2 ≤ D) (hm : 0 < m)
    : ∃ h, m ≤ D ^ h ∧ D ^ h ≤ D * m := by
  have hex : ∃ h, m ≤ D ^ h := ⟨m, (Nat.lt_pow_self (by omega)).le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero]
    exact Nat.mul_pos (by omega) hm
  · have h1 : ¬ m ≤ D ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel] at h1
    rw [hj, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma cab_pick (O : Finset V) (a : ℕ) (h : O.card + a ≤ Fintype.card V) :
    ∃ A : Finset V, Disjoint A O ∧ A.card = a := by
  classical
  have h1 : a ≤ (univ \ O).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h1
  exact ⟨A, disjoint_left.2 fun x hx => (mem_sdiff.1 (hA hx)).2, hAc⟩

omit [Fintype V] [DecidableEq V] in
private lemma cab_joined_of_cut {G : SimpleGraph V} {Ω : Finset V} {m : ℕ}
    (h : JoinedOn (cut id G) Ω m) : JoinedOn G Ω m := by
  intro X hX Y hY h1 h2 h3
  obtain ⟨x, hx, y, hy, hxy⟩ := h X hX Y hY h1 h2 h3
  exact ⟨x, hx, y, hy, hxy.1⟩

omit [Fintype V] [DecidableEq V] in
/-- `rf_joined` for the trivial classes. -/
private lemma cab_joined [Finite V] (p : I) (Ω : Finset V) (m : ℕ) (hm : 2 ≤ m)
    (hp : 4 * Real.log (Real.exp 1 * Ω.card / m) + 4 ≤ (p : ℝ) * m) :
    Fail p {G | JoinedOn G Ω m} ≤ Real.exp (-m) := by
  classical
  have := Fintype.ofFinite V
  refine (fail_anti fun G hG => cab_joined_of_cut hG).trans
    (rf_joined p Ω id 1 m (by omega) (fun x _ => ?_) (by omega) hp)
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  exact ha.2.trans hb.2.symm

/-- Bad vertices get private neighbours in a separate region. -/
private lemma cab_private {G : SimpleGraph V} {m : ℕ} {A R B : Finset V} (hAR : Disjoint A R)
    (hA : ∀ U ⊆ univ \ B, U.card ≤ 2 * m → U.card ≤ (nbIn G U (A \ B)).card)
    (hR : ∀ U ⊆ B, U.card ≤ (nbIn G U R).card) :
    ∃ P ⊆ R, P.card ≤ B.card ∧
      ∀ U : Finset V, U.card ≤ 2 * m → U.card ≤ (nbIn G U ((A \ B) ∪ P)).card := by
  obtain ⟨c, hc, hinj⟩ := stars (G := G) (J := B) (P := R) (q := 1)
    fun U hU => by simpa using hR U hU
  refine ⟨B.image fun i => c i 0, ?_, card_image_le, fun U hU => ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (hc i hi 0 one_pos).1
  have h1 : (U \ B).card ≤ (nbIn G (U \ B) (A \ B)).card :=
    hA _ (sdiff_subset_sdiff (subset_univ _) le_rfl) ((card_le_card sdiff_subset).trans hU)
  have h2 : ((U ∩ B).image fun i => c i 0).card = (U ∩ B).card :=
    card_image_of_injOn fun i hi j hj hij =>
      (hinj i (mem_inter.1 hi).2 j (mem_inter.1 hj).2 0 one_pos 0 one_pos hij).1
  have h3 : Disjoint (nbIn G (U \ B) (A \ B)) ((U ∩ B).image fun i => c i 0) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx'
    exact disjoint_left.1 hAR (mem_sdiff.1 (mem_nbIn.1 hx).1).1
      (hc i (mem_inter.1 hi).2 0 one_pos).1
  have h4 : nbIn G (U \ B) (A \ B) ∪ ((U ∩ B).image fun i => c i 0) ⊆
      nbIn G U ((A \ B) ∪ B.image fun i => c i 0) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h5, y, hy, hyx⟩ := mem_nbIn.1 hx
      exact mem_nbIn.2 ⟨mem_union_left _ h5, y, (mem_sdiff.1 hy).1, hyx⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      rw [mem_inter] at hi
      exact mem_nbIn.2 ⟨mem_union_right _ (mem_image_of_mem _ hi.2), i, hi.1,
        (hc i hi.2 0 one_pos).2⟩
  have h5 := card_le_card h4
  rw [card_union_of_disjoint h3, h2] at h5
  have h6 := card_sdiff_add_card_inter U B
  omega

/-- The sets `M` (to be covered by leaves) and `L` (the reserve). -/
private lemma cab_sets {G : SimpleGraph V} {m d a : ℕ} {A₁ A₂ R₁ R₂ : Finset V} (hm : 0 < m)
    (hd : 0 < d) (hJ : JoinedOn G univ m) (hA₁ : A₁.card = a * m) (ha : 13 ≤ a)
    (hA₂ : A₂.card = 13 * m) (h11 : Disjoint A₁ R₁) (h22 : Disjoint A₂ R₂)
    (hR₁ : ∀ U : Finset V, U.card ≤ 2 * m → d * U.card ≤ (nbIn G U (R₁ \ U)).card)
    (hR₂ : ∀ U : Finset V, U.card ≤ 2 * m → d * U.card ≤ (nbIn G U (R₂ \ U)).card) :
    ∃ M L : Finset V, M ⊆ A₁ ∪ R₁ ∧ L ⊆ A₂ ∪ R₂ ∧ M.card ≤ (a + 2) * m ∧
      L.card ≤ 15 * m ∧ a * m ≤ M.card + 2 * m ∧
      (∀ U : Finset V, U.card ≤ 2 * m → U.card ≤ (nbIn G U M).card) ∧
      ∀ U : Finset V, U.card ≤ 2 * m → U.card ≤ (nbIn G U L).card := by
  obtain ⟨B, -, hBc, hB⟩ := exists_expanding_fam (e := 2) hm hJ ![A₁, A₂] ![1, 1]
    (fun i => subset_univ _) (by
      intro i
      fin_cases i
      · simpa [hA₁] using Nat.mul_le_mul_right m ha
      · simp [hA₂])
  have hR : ∀ R : Finset V,
      (∀ U : Finset V, U.card ≤ 2 * m → d * U.card ≤ (nbIn G U (R \ U)).card) →
      ∀ U ⊆ B, U.card ≤ (nbIn G U R).card := by
    intro R hR U hU
    have h1 := hR U ((card_le_card hU).trans hBc)
    have h2 := card_le_card (nbIn_mono (le_refl G) (le_refl U) (sdiff_subset : R \ U ⊆ R))
    have h3 := Nat.le_mul_of_pos_left U.card hd
    omega
  obtain ⟨P₁, hP₁, hP₁c, h1⟩ := cab_private (G := G) (m := m) (B := B) h11
    (fun U hU hUc => by simpa using hB 0 U hU hUc) (hR R₁ hR₁)
  obtain ⟨P₂, hP₂, hP₂c, h2⟩ := cab_private (G := G) (m := m) (B := B) h22
    (fun U hU hUc => by simpa using hB 1 U hU hUc) (hR R₂ hR₂)
  refine ⟨(A₁ \ B) ∪ P₁, (A₂ \ B) ∪ P₂, union_subset_union sdiff_subset hP₁,
    union_subset_union sdiff_subset hP₂, ?_, ?_, ?_, h1, h2⟩
  · have h3 := card_union_le (A₁ \ B) P₁
    have h4 := card_le_card (sdiff_subset : A₁ \ B ⊆ A₁)
    rw [add_mul]
    omega
  · have h3 := card_union_le (A₂ \ B) P₂
    have h4 := card_le_card (sdiff_subset : A₂ \ B ⊆ A₂)
    omega
  · have h3 := card_le_card (subset_union_left : A₁ \ B ⊆ (A₁ \ B) ∪ P₁)
    have h4 := le_card_sdiff B A₁
    omega

end

/-- The asymptotic facts used in Case A, with `a = log n ^ (1 / 4)`. -/
private lemma cab_A_ev (Y : ℝ) : ∀ᶠ n : ℕ in atTop, Y ≤ Real.log n ^ (1 / 4 : ℝ) ∧
    (Real.log n ^ (1 / 4 : ℝ)) ^ 4 = Real.log n ∧ Y ≤ Real.log (Real.log n) ∧
    Real.log (Real.log n) ≤ 4 * Real.log n ^ (1 / 4 : ℝ) ∧ Y * Real.log n ^ 4 ≤ n := by
  have h1 : Tendsto (fun n : ℕ => Real.log n ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp cab_tendsto_logn
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp cab_tendsto_logn
  filter_upwards [h1.eventually_ge_atTop Y, h2.eventually_ge_atTop Y, cab_log_pow Y,
    cab_tendsto_logn.eventually_ge_atTop 1] with n h3 h4 h5 h6
  have h0 : (0 : ℝ) ≤ Real.log n := by linarith
  refine ⟨h3, ?_, h4, ?_, h5⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  · have h7 : Real.log (Real.log n ^ (1 / 4 : ℝ)) = 1 / 4 * Real.log (Real.log n) :=
      Real.log_rpow (by linarith) _
    have h8 := Real.log_le_self (Real.rpow_nonneg h0 (1 / 4 : ℝ))
    linarith

/-- The size `m` in Case A. -/
private lemma cab_A_m {n a L ℓ C : ℝ} (hn : 0 < n) (haL : a ^ 4 = L) (ha : 200 ≤ a) (hℓ : 1 ≤ ℓ)
    (hℓa : ℓ ≤ 4 * a) (hC : 220 ≤ C) (hCL : C * L ^ 2 ≤ n) :
    ∃ m : ℕ, L ≤ m ∧ a * m * 600 ≤ n ∧ 10 * (n * ℓ) ≤ m * (C * L) ∧
      m * (C * L) ≤ 11 * (n * ℓ) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by rw [← haL]; positivity
  have hC0 : 0 < C := by linarith
  have hCL0 : 0 < C * L := by positivity
  obtain ⟨q₀, hqe⟩ : ∃ q₀ : ℝ, q₀ * (C * L) = n * ℓ := ⟨n * ℓ / (C * L), by field_simp⟩
  have hL1 : 1 ≤ L := by
    rw [← haL]
    exact one_le_pow₀ (by linarith)
  have hqL : L ≤ q₀ := by
    refine le_of_mul_le_mul_right ?_ hCL0
    rw [hqe]
    calc L * (C * L) = C * L ^ 2 := by ring
      _ ≤ n := hCL
      _ = n * 1 := by ring
      _ ≤ n * ℓ := by gcongr
  have hm1 : 10 * q₀ ≤ (⌈10 * q₀⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈10 * q₀⌉₊ : ℝ) ≤ 11 * q₀ := by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 10 * q₀)).le
    linarith
  generalize (⌈10 * q₀⌉₊) = m at hm1 hm2
  have h2 : m * (C * L) ≤ 11 * (n * ℓ) := by
    calc m * (C * L) ≤ (11 * q₀) * (C * L) := by gcongr
      _ = _ := by rw [← hqe]; ring
  refine ⟨m, by linarith, ?_, ?_, h2⟩
  · have h3 : (a * m * 5) * a ^ 3 ≤ n * a := by
      have h4 : (m : ℝ) * (220 * L) ≤ m * (C * L) := by gcongr
      have h5 : 11 * (n * ℓ) ≤ 11 * (n * (4 * a)) := by gcongr
      have h6 : (a * m * 5) * a ^ 3 = m * L * 5 := by rw [← haL]; ring
      rw [h6]
      linarith
    have h4 : (a * m * 5) * a ^ 2 ≤ n := by
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h3) ha0
      ring
    have h5 : (a * m * 5) * 200 ^ 2 ≤ (a * m * 5) * a ^ 2 := by gcongr
    have h6 : 0 ≤ a * m := by positivity
    linarith
  · calc 10 * (n * ℓ) = (10 * q₀) * (C * L) := by rw [← hqe]; ring
      _ ≤ m * (C * L) := by gcongr

private lemma cab_kLo {n : ℕ} (h1 : 1 ≤ Real.log (Real.log n))
    (h2 : Real.log (Real.log n) ≤ Real.log n) :
    (kLo n : ℝ) ≤ 20000 * Real.log n / Real.log (Real.log n) := by
  set L := Real.log n
  set ℓ := Real.log L
  have hc : (kLo n : ℝ) ≤ 10 ^ 4 * L / ℓ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))).le
  have h3 : 1 ≤ L / ℓ := by rw [le_div_iff₀ (by linarith)]; linarith
  have h4 : 10 ^ 4 * L / ℓ = 10 ^ 4 * (L / ℓ) := by ring
  have h5 : 20000 * L / ℓ = 20000 * (L / ℓ) := by ring
  rw [h4] at hc
  rw [h5]
  linarith

/-- The size of `Q` in Case A. -/
private lemma cab_A_q {n b K m q : ℕ} {C : ℝ} {A : ℕ} (hC : 220000 * b * K * A ≤ C) (hC0 : 0 < C)
    (h1 : 1 ≤ Real.log (Real.log n)) (h2 : Real.log (Real.log n) ≤ Real.log n)
    (h3 : 20000 * b ≤ Real.log n) (hm : m * (C * Real.log n) ≤ 11 * (n * Real.log (Real.log n)))
    (hq : n ≤ b * kLo n * q) : (n : ℝ) ≤ q * Real.log n ^ 3 ∧ K * (A * m) ≤ q := by
  have hk := cab_kLo h1 h2
  set L := Real.log n
  set ℓ := Real.log L
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hq2 : (n : ℝ) * ℓ ≤ 20000 * b * L * q := by
    have h2 : (n : ℝ) ≤ b * kLo n * q := by exact_mod_cast hq
    have h4 : b * (20000 * L / ℓ) * q * ℓ = 20000 * b * L * q := by
      field_simp
    rw [← h4]
    gcongr
    exact h2.trans (by gcongr)
  constructor
  · calc (n : ℝ) = n * 1 := by ring
      _ ≤ n * ℓ := by gcongr
      _ ≤ 20000 * b * L * q := hq2
      _ ≤ L * L * q := by gcongr
      _ ≤ L ^ 2 * L * q := by
        have : L ≤ L ^ 2 := by nlinarith
        gcongr
      _ = _ := by ring
  · have h3 : ((K * (A * m) : ℕ) : ℝ) ≤ q := by
      push_cast
      have h4 : C * L * (K * (A * m)) ≤ C * L * q := by
        calc C * L * (K * (A * m)) = K * A * (m * (C * L)) := by ring
          _ ≤ K * A * (11 * (n * ℓ)) := by gcongr
          _ ≤ K * A * (11 * (20000 * b * L * q)) := by gcongr
          _ = (220000 * b * K * A) * L * q := by ring
          _ ≤ C * L * q := by gcongr
      exact le_of_mul_le_mul_left h4 (by positivity)
    exact_mod_cast h3

/-- The conditions of `rf_joined` in Case A. -/
private lemma cab_A_joined {n m L ℓ C : ℝ} (hn : 0 < n) (hm : 0 < m) (hL : 0 < L)
    (hℓL : ℓ = Real.log L)
    (hC : 220 ≤ C) (hℓC : Real.log C + 1 ≤ ℓ) (h1 : 10 * (n * ℓ) ≤ m * (C * L)) (hℓ : 1 ≤ ℓ) :
    4 * Real.log (Real.exp 1 * n / m) + 4 ≤ C * L / n * m := by
  have h2 : Real.exp 1 * n / m ≤ C * L := by
    rw [div_le_iff₀ hm]
    have h2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc Real.exp 1 * n ≤ 3 * n := by gcongr
      _ ≤ 10 * (n * 1) := by linarith
      _ ≤ 10 * (n * ℓ) := by gcongr
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by linarith) hL.ne', ← hℓL] at h3
  have h4 : 10 * ℓ ≤ C * L / n * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith
  linarith

/-- The conditions of `rf_expand` in Case A. -/
private lemma cab_A_expand {n a L ℓ C d r : ℝ} (hn : 0 < n) (haL : a ^ 4 = L) (ha : 200 ≤ a)
    (hℓL : ℓ = Real.log L) (hℓa : ℓ ≤ 4 * a) (hC : 220 ≤ C) (hℓC : Real.log C + 1 ≤ ℓ)
    (hd1 : 1 ≤ d) (hd : d + 1 ≤ 5 * a) (hr1 : r ≤ n / 10) (hr2 : n / 11 ≤ r) :
    d ≤ C * L / n * r ∧
      8 * L + 2 * d * Real.log (3 * (C * L / n) * r / d) ≤ C * L / n * r := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by rw [← haL]; positivity
  have hC0 : 0 < C := by linarith
  have ha2 : 200 ^ 2 ≤ a ^ 2 := by gcongr
  have hLa : 40000 * a ^ 2 ≤ L := by
    calc 40000 * a ^ 2 ≤ a ^ 2 * a ^ 2 := by gcongr; linarith
      _ = L := by rw [← haL]; ring
  have haa : a ≤ a ^ 2 := by nlinarith
  have hr0 : 0 < r := by
    have : 0 < n / 11 := by positivity
    linarith
  have hpr1 : 20 * L ≤ C * L / n * r := by
    calc 20 * L = 220 * L / 11 := by ring
      _ ≤ C * L / 11 := by gcongr
      _ = C * L / n * (n / 11) := by field_simp
      _ ≤ _ := by gcongr
  have hpr2 : C * L / n * r ≤ C * L / 10 := by
    calc C * L / n * r ≤ C * L / n * (n / 10) := by gcongr
      _ = _ := by field_simp
  have hd0 : 0 < d := by linarith
  have hCL0 : 0 < C * L := by positivity
  have h1 : 3 * (C * L / n) * r / d ≤ C * L := by
    rw [div_le_iff₀ hd0]
    calc 3 * (C * L / n) * r = 3 * (C * L / n * r) := by ring
      _ ≤ 3 * (C * L / 10) := by gcongr
      _ ≤ C * L * 1 := by linarith
      _ ≤ C * L * d := by gcongr
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hC0.ne' hL0.ne', ← hℓL] at h2
  have h3 : 2 * d * Real.log (3 * (C * L / n) * r / d) ≤ 2 * (5 * a) * (8 * a) := by
    calc _ ≤ 2 * d * (8 * a) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  constructor
  · linarith
  · have h4 : 2 * (5 * a) * (8 * a) = 80 * a ^ 2 := by ring
    linarith

private lemma cab_exp_neg {n m : ℕ} (hn : 0 < n) (h : Real.log n ≤ m) :
    Real.exp (-m) ≤ 1 / (n : ℝ) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.exp (-m) ≤ Real.exp (-Real.log n) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / n := by rw [Real.exp_neg, Real.exp_log hnr, one_div]

/-- The choice of the parameters in Case A. -/
private lemma cab_A_num (Δ b K : ℕ) : ∃ K₀ : ℕ, ∀ C : ℕ, K₀ ≤ C → ∀ᶠ n : ℕ in atTop,
    ∃ m D h : ℕ, 2 ≤ m ∧ m ≤ n ∧ Real.log n ^ (1 / 4 : ℝ) ≤ D ∧ m ≤ D ^ h ∧ D ^ h ≤ D * m ∧
      4 * Real.log (Real.exp 1 * n / m) + 4 ≤ ((logEdgeProb C n : I) : ℝ) * m ∧
      Real.exp (-m) + 3 * (2 / (n : ℝ) ^ 2) ≤ 1 / Real.log n ∧
      2 * (2 * m * ((4 * D + 4 * Δ + 10) + 1)) ≤ n / 10 ∧
      ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) ≤ ((logEdgeProb C n : I) : ℝ) * (n / 10 : ℕ) ∧
      8 * Real.log n + 2 * (4 * D + 4 * Δ + 10 : ℕ) * Real.log (3 * ((logEdgeProb C n : I) : ℝ) *
        (n / 10 : ℕ) / (4 * D + 4 * Δ + 10 : ℕ)) ≤ ((logEdgeProb C n : I) : ℝ) * (n / 10 : ℕ) ∧
      (2 * Δ + 30) * m + 13 * m + 3 * (n / 10) + 1 ≤ n ∧
      (∀ q : ℕ, n ≤ b * kLo n * q → (n : ℝ) ≤ q * Real.log n ^ 3 ∧
        K * ((2 * Δ + 32) * m) ≤ q) ∧
      ∀ q : ℕ, n ≤ 3 * q → 40 * (4 * D + 4 * Δ + 10) * m ≤ q := by
  refine ⟨220 + 220000 * b * K * (2 * Δ + 32), fun C hC => ?_⟩
  have hCr : (220 : ℝ) + 220000 * b * K * (2 * Δ + 32 : ℕ) ≤ C := by exact_mod_cast hC
  have hbK : (0 : ℝ) ≤ 220000 * b * K * (2 * Δ + 32 : ℕ) := by positivity
  have hC1 : (220 : ℝ) ≤ C := by linarith
  have hC2 : 220000 * b * K * (2 * Δ + 32 : ℕ) ≤ (C : ℝ) := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  filter_upwards [cab_A_ev (200 + C + 20000 * b + 4 * Δ + 43), eventually_gt_atTop 0]
    with n ⟨ha, haL, hℓ, hℓa, hn⟩ hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set L := Real.log n with hL
  set a := L ^ (1 / 4 : ℝ) with haa
  set ℓ := Real.log L with hℓℓ
  have ha200 : 200 ≤ a := by linarith
  have hℓ200 : 200 ≤ ℓ := by linarith
  have ha3 : 200 * a ≤ a ^ 4 := by
    calc 200 * a ≤ a * a := by gcongr
      _ = a ^ 2 := by ring
      _ ≤ a ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have haL' : 200 * a ≤ L := haL ▸ ha3
  have hℓL : ℓ ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hCL2 : (200 + C : ℝ) * L ^ 2 ≤ n := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num : 2 ≤ 4))
      (by linarith)) (le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hn)
    linarith
  have hCL2' : (C : ℝ) * L ^ 2 ≤ n := le_trans (by gcongr; linarith) hCL2
  have hCL : (C : ℝ) * L ≤ n := le_trans (by gcongr) hCL2'
  have hn200 : 200 * L ≤ (n : ℝ) := le_trans (by gcongr; linarith) hCL2
  have hlogC : Real.log C + 1 ≤ ℓ := by
    have := Real.log_le_self hC0.le
    linarith
  obtain ⟨m, hmL, hma, hm1, hm2⟩ := cab_A_m hnr haL ha200 (by linarith) hℓa hC1 hCL2'
  rw [cab_lep (Nat.cast_nonneg C) hCL]
  have hm0 : (0 : ℝ) < m := by linarith
  have ham : 200 * (m : ℝ) ≤ a * m := by gcongr
  obtain ⟨D, hD1, hD2⟩ : ∃ D : ℕ, a ≤ D ∧ (D : ℝ) ≤ a + 1 :=
    ⟨⌈a⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have hD2' : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hm2' : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨h, hh1, hh2⟩ := cab_pow_range hD2' (by omega : 0 < m)
  have hd : ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) + 1 ≤ 5 * a := by push_cast; linarith
  have hd1 : (1 : ℝ) ≤ ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hr1 : ((n / 10 : ℕ) : ℝ) ≤ n / 10 := Nat.cast_div_le
  have hr2 : (n : ℝ) / 11 ≤ ((n / 10 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) < 10 * ((n / 10 : ℕ) : ℝ) + 10 := by
      have : n < 10 * (n / 10) + 10 := by omega
      exact_mod_cast this
    linarith
  have hexp := cab_A_expand (d := (4 * D + 4 * Δ + 10 : ℕ)) (r := (n / 10 : ℕ))
    hnr haL ha200 hℓℓ hℓa hC1 hlogC hd1 hd hr1 hr2
  have hdm : ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) * m ≤ 5 * (a * m) - m := by
    have : (((4 * D + 4 * Δ + 10 : ℕ) : ℝ) + 1) * m ≤ 5 * a * m := by gcongr
    linarith
  refine ⟨m, D, h, hm2', ?_, hD1, hh1, hh2,
    cab_A_joined hnr hm0 hL0 hℓℓ hC1 hlogC hm1 (by linarith), ?_, ?_, hexp.1, hexp.2, ?_,
    fun q hq => cab_A_q hC2 hC0 (by linarith) hℓL (by linarith) hm2 hq, fun q hq => ?_⟩
  · have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have h1 := cab_exp_neg hn0 hmL
    have h2 : 3 * (2 / (n : ℝ) ^ 2) ≤ 6 / n := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hnr]
      have : (n : ℝ) * 1 ≤ n * n := by gcongr; linarith
      linarith
    calc _ ≤ 1 / (n : ℝ) + 6 / n := add_le_add h1 h2
      _ = 7 / n := by ring
      _ ≤ 1 / L := by
        rw [div_le_div_iff₀ hnr hL0]
        linarith
  · have h1 : ((2 * (2 * m * ((4 * D + 4 * Δ + 10) + 1)) : ℕ) : ℝ) ≤ (n / 10 : ℕ) := by
      push_cast at hdm ⊢
      linarith
    exact_mod_cast h1
  · have h1 : (((2 * Δ + 30) * m + 13 * m + 3 * (n / 10) + 1 : ℕ) : ℝ) ≤ n := by
      have h2 : (2 * (Δ : ℝ) + 30 + 13) * m ≤ a * m := by gcongr; linarith
      push_cast
      linarith
    exact_mod_cast h1
  · have h1 : ((40 * (4 * D + 4 * Δ + 10) * m : ℕ) : ℝ) ≤ q := by
      have h2 : (n : ℝ) ≤ 3 * q := by exact_mod_cast hq
      push_cast at hdm ⊢
      linarith
    exact_mod_cast h1

/-- Case A: trees with many leaves. -/
private theorem case_A (Δ b : ℕ) (_hb : 0 < b) : ∃ K : ℕ, ∀ C : ℕ, K ≤ C → ∀ᶠ n : ℕ in atTop,
    Fail (logEdgeProb C n) (GoodA n Δ b (kLo n)) ≤ 1 / Real.log n := by
  obtain ⟨K, hK, hemb⟩ := embed_main Δ
  obtain ⟨K₀, hK₀⟩ := cab_A_num Δ b K
  refine ⟨K₀, fun C hC => ?_⟩
  filter_upwards [hemb, hK₀ C hC] with n hemb ⟨m, D, h, hm2, hmn, hD, hh, hh', hJ, hP, hE1, hE2,
    hE3, hS, hQ, hf⟩
  set p := logEdgeProb C n
  set d := 4 * D + 4 * Δ + 10 with hd
  set r := n / 10
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- disjoint sets
  obtain ⟨A₁, -, hA₁⟩ := cab_pick (V := Fin n) ∅ ((2 * Δ + 30) * m)
    (by rw [hcard, card_empty]; omega)
  obtain ⟨A₂, hA₂', hA₂⟩ := cab_pick A₁ (13 * m) (by rw [hcard, hA₁]; omega)
  obtain ⟨R₁, hR₁', hR₁⟩ := cab_pick (A₁ ∪ A₂) r (by
    have := card_union_le A₁ A₂
    rw [hcard]; omega)
  obtain ⟨R₂, hR₂', hR₂⟩ := cab_pick (A₁ ∪ A₂ ∪ R₁) r (by
    have h1 := card_union_le A₁ A₂
    have h2 := card_union_le (A₁ ∪ A₂) R₁
    rw [hcard]; omega)
  obtain ⟨F₀, hF₀', hF₀⟩ := cab_pick (A₁ ∪ A₂ ∪ R₁ ∪ R₂) r (by
    have h1 := card_union_le A₁ A₂
    have h2 := card_union_le (A₁ ∪ A₂) R₁
    have h3 := card_union_le (A₁ ∪ A₂ ∪ R₁) R₂
    rw [hcard]; omega)
  obtain ⟨S, hS', hSc⟩ := cab_pick (A₁ ∪ A₂ ∪ R₁ ∪ R₂ ∪ F₀) 1 (by
    have h1 := card_union_le A₁ A₂
    have h2 := card_union_le (A₁ ∪ A₂) R₁
    have h3 := card_union_le (A₁ ∪ A₂ ∪ R₁) R₂
    have h4 := card_union_le (A₁ ∪ A₂ ∪ R₁ ∪ R₂) F₀
    rw [hcard]; omega)
  obtain ⟨s, rfl⟩ := card_eq_one.1 hSc
  simp only [disjoint_union_right, disjoint_singleton_left] at *
  -- the event
  let E : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun F =>
    {G | ∀ U : Finset (Fin n), U.card ≤ 2 * m → d * U.card ≤ (nbIn G U (F \ U)).card}
  have hEp : ∀ F : Finset (Fin n), F.card = r → Fail p (E F) ≤ 2 / (n : ℝ) ^ 2 := by
    intro F hF
    have h1 := rf_expand p F (2 * m) d (by omega) (by rw [hF]; exact hE1)
      (by rw [hF]; exact hE2) (by rw [hF, hcard]; exact hE3)
    rwa [hcard] at h1
  have hJp : Fail p {G : SimpleGraph (Fin n) | JoinedOn G univ m} ≤ Real.exp (-m) :=
    cab_joined p univ m hm2 (by rw [card_univ, hcard]; exact hJ)
  have hsub : ({G : SimpleGraph (Fin n) | JoinedOn G univ m} ∩ (E R₁ ∩ (E R₂ ∩ E F₀))) ⊆
      GoodA n Δ b (kLo n) := by
    rintro G ⟨hGJ, hG1, hG2, hGF⟩ t par dep D3 β Q lf hSh hQn hD3
    simp only [E, Set.mem_ofPred_eq] at hGJ hG1 hG2 hGF
    obtain ⟨M, L, hM, hL, hMc, hLc, hMc', hMU, hLU⟩ := cab_sets (a := 2 * Δ + 30) (by omega)
      (by omega) hGJ hA₁ (by omega) hA₂ hR₁'.1.symm hR₂'.1.2.symm hG1 hG2
    obtain ⟨hQ1, hQ2⟩ := hQ _ hQn
    have hf' := hf _ hD3
    have hML : Disjoint M L := by
      refine Disjoint.mono hM hL ?_
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hA₂'.symm, hR₂'.1.1.symm⟩, hR₁'.2, hR₂'.2.symm⟩
    have hsM : s ∉ M := fun hs => by
      rcases mem_union.1 (hM hs) with h1 | h1 <;> tauto
    have hsL : s ∉ L := fun hs => by
      rcases mem_union.1 (hL hs) with h1 | h1 <;> tauto
    have hFM : Disjoint F₀ M := by
      refine Disjoint.mono_right hM ?_
      rw [disjoint_union_right]
      exact ⟨hF₀'.1.1.1, hF₀'.1.2⟩
    have hFL : Disjoint F₀ L := by
      refine Disjoint.mono_right hL ?_
      rw [disjoint_union_right]
      exact ⟨hF₀'.1.1.2, hF₀'.2⟩
    set F : Finset (Fin n) := univ \ insert s (M ∪ L) with hF
    have hF₀F : F₀ ⊆ F := by
      intro x hx
      rw [hF, Finset.mem_sdiff, mem_insert, mem_union]
      refine ⟨mem_univ _, ?_⟩
      rintro (rfl | h1 | h1)
      · tauto
      · exact disjoint_left.1 hFM hx h1
      · exact disjoint_left.1 hFL hx h1
    have hFc : F.card + L.card + M.card + 1 = n := by
      have h1 : (insert s (M ∪ L)).card = M.card + L.card + 1 := by
        rw [card_insert_of_notMem (by rw [mem_union]; tauto), card_union_of_disjoint hML]
      have h2 := card_sdiff_add_card_eq_card (subset_univ (insert s (M ∪ L)))
      rw [← hF, card_univ, hcard, h1] at h2
      omega
    have hFd : ∀ x ∈ F, x ≠ s ∧ x ∉ M ∧ x ∉ L := by
      intro x hx
      rw [hF, Finset.mem_sdiff, mem_insert, mem_union] at hx
      tauto
    have hdM : Disjoint M F := disjoint_right.2 fun x hx => (hFd x hx).2.1
    have hdL : Disjoint L F := disjoint_right.2 fun x hx => (hFd x hx).2.2
    have hLM : L.card + (2 * (Δ + 4) + 4) * m ≤ M.card := by
      have e1 : (2 * Δ + 30) * m = 15 * m + (2 * (Δ + 4) + 4) * m + 3 * m := by ring
      omega
    refine hemb G G m D h 2 (D3.card + M.card - L.card) s M L F (Fin 0) Fin.elim0 Fin.elim0
      Fin.elim0 t par dep D3 β Q lf hSh le_rfl le_rfl (by omega) hmn hD hh hh' ?_ ?_ ?_
      (fun i => i.elim0) (fun i => i.elim0) hdM hML hdL hsM hsL
      (fun hs => (hFd s hs).1 rfl) (by simpa using hFc) (Or.inr ⟨hQ1, ?_⟩)
      (fun i => i.elim0) (by simp; omega) (hf'.trans (by omega)) ?_
    · intro X Y h1 h2 h3
      exact hGJ X (subset_univ _) Y (subset_univ _) h1 h2 h3
    · intro U hU
      exact (hGF U hU).trans (card_le_card (nbIn_mono le_rfl le_rfl
        (sdiff_subset.trans hF₀F)))
    · intro i
      rcases i with i | i <;> exact i.elim0
    · exact (Nat.mul_le_mul_left K hMc).trans hQ2
    · intro Z hZF hZc hZ
      have hcov : cov (Fin.elim0 : Fin 0 → List (Fin n)) = ∅ := by simp [cov]
      refine ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
        fun i => i.elim0, by rw [hcov]; exact empty_subset _, ?_⟩
      rw [hcov, sdiff_empty]
      exact finish3 (hGJ.mono le_rfl (subset_univ _) le_rfl) (by omega)
        (hdL.symm.mono_left hZF) (hdM.symm.mono_left hZF) hML.symm
        (fun hs => (hFd s (hZF hs)).1 rfl) hsL hsM hZ
        (fun U _ hU => hMU U (by omega)) (fun U _ hU => hLU U (by omega)) hSh.toBranches
        (by omega) hLM
  refine (fail_anti hsub).trans (((fail_inter _ _ _).trans (add_le_add hJp
    ((fail_inter _ _ _).trans (add_le_add (hEp R₁ hR₁) ((fail_inter _ _ _).trans
      (add_le_add (hEp R₂ hR₂) (hEp F₀ hF₀))))))).trans (le_trans (le_of_eq ?_) hP))
  ring
end CaseAPart

/-! ### Passing one level -/

section LevelsAPart
open Finset Filter

private theorem lev_lengths (S N : ℕ) (hN : 0 < N) : ∃ κ : Fin N → ℕ, ∑ i, κ i = S ∧
    ∀ i, S / N ≤ κ i ∧ κ i ≤ S / N + 1 := by
  refine ⟨fun i => S / N + if i.1 < S % N then 1 else 0, ?_, fun i => ?_⟩
  · rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => if i < S % N then 1 else 0) N,
      sum_ite, sum_const_zero, add_zero, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      card_univ, Fintype.card_fin]
    have h : (range N).filter (fun i => i < S % N) = range (S % N) := by
      ext i
      simp only [mem_filter, mem_range]
      have := Nat.mod_lt S hN
      omega
    rw [h, card_range, Nat.div_add_mod]
  · dsimp only
    split_ifs <;> omega

/-- Arithmetic of one level: `w` is the size of the zone, `N` the number of new tasks. -/
private theorem lev_num {w a z z' h k N : ℕ} (h1 : 4 * w ≤ z') (h2 : z' ≤ 5 * w) (h3 : a ≤ w)
    (h4 : 9 * w ≤ 10 * a) (h5 : 2 * z ≤ w) (h6 : 200 * h + 500 ≤ k) (h7 : 1000 * k ≤ w)
    (hN : N = (z' + a - z) / (k / 2) + 1) :
    2 * N ≤ z' ∧ k * N ≤ 15 * w ∧ 4 * N + 4 ≤ w ∧ z' / N + 4 * h + 4 ≤ (z' + a - z) / N ∧
      (z' + a - z) / N + 1 ≤ k / 2 + 1 := by
  set S := z' + a - z with hS
  have hS1 : S ≤ 6 * w := by omega
  have hS2 : 5 * S ≥ 5 * z' + 2 * w := by omega
  have hq : 250 ≤ k / 2 := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = S / (k / 2) := ⟨_, rfl⟩
  have hM1 : k / 2 * M ≤ S := hM ▸ Nat.mul_div_le _ _
  have hM2 : S < k / 2 * (M + 1) := by
    rw [hM]; exact Nat.lt_mul_div_succ _ (by omega)
  rw [← hM] at hN
  have hM3 : 250 * M ≤ S := (Nat.mul_le_mul_right _ hq).trans hM1
  have hk2 : k ≤ 2 * (k / 2) + 1 := by omega
  have hkM : k * M ≤ 2 * S + M := by
    calc k * M ≤ (2 * (k / 2) + 1) * M := Nat.mul_le_mul_right _ hk2
      _ = 2 * (k / 2 * M) + M := by ring
      _ ≤ _ := by omega
  have hkN : k * N ≤ 13 * w := by
    rw [hN, mul_add, mul_one]; omega
  have hN0 : 0 < N := by omega
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hN0]
    have e1 : z' / N * N ≤ z' := Nat.div_mul_le_self _ _
    have e2 : 50 * ((4 * h + 4) * N) ≤ 13 * w := by
      calc 50 * ((4 * h + 4) * N) = (200 * h + 200) * N := by ring
        _ ≤ k * N := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := hkN
    have e3 : (z' / N + 4 * h + 4) * N = z' / N * N + (4 * h + 4) * N := by ring
    omega
  · have : S / N < k / 2 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hN0, hN]
      calc S < k / 2 * (M + 1) := hM2
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state of the construction before the zone `A` is used. -/
private def LevState (G : SimpleGraph V) (k q c₀ : ℕ) (Φ : Finset V → Prop) (A Res used : Finset V)
    (z B : ℕ) (Ψ : Finset V → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u v : ι → V) (κ : ι → ℕ),
    Function.Injective (Sum.elim u v) ∧ (used = univ.image u ∪ univ.image v) ∧
    k * Fintype.card ι ≤ B ∧ (∀ i, κ i ≤ q) ∧ z + Res.card = c₀ + ∑ i, κ i ∧
    Comp G A Res z u v κ Ψ Φ

omit [Fintype V] in
private theorem lev_enum (E : Finset V) {N : ℕ} (hE : E.card = 2 * N) : ∃ u v : Fin N → V,
    Function.Injective (Sum.elim u v) ∧ E = univ.image u ∪ univ.image v := by
  obtain ⟨e⟩ : Nonempty (Fin N ⊕ Fin N ≃ E) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp [hE, two_mul]
  refine ⟨fun i => e (.inl i), fun i => e (.inr i), ?_, ?_⟩
  · have : (Sum.elim (fun i => (e (.inl i) : V)) fun i => (e (.inr i) : V)) =
        fun x => (e x : V) := by
      ext x; cases x <;> rfl
    rw [this]
    exact Subtype.val_injective.comp e.injective
  · ext x
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      rcases h : e.symm ⟨x, hx⟩ with i | i
      · exact .inl ⟨i, by rw [← h]; simp⟩
      · exact .inr ⟨i, by rw [← h]; simp⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact (e _).2

omit [Fintype V] in
private theorem lev_step [Finite V] {G G₀ Gh : SimpleGraph V} {A S Res A' used E : Finset V}
    {m d h zmin z z' N k q c₀ B B' w : ℕ} {Ψ Φ : Finset V → Prop}
    (hSt : LevState G k q c₀ Φ A Res used z B Ψ) (hL : LevelOK G₀ Gh A S m d h zmin)
    (hG₀ : G₀ ≤ G) (hE : E.card = 2 * N) (hES : E ⊆ S \ A') (hEu : Disjoint E used)
    (hA' : A' ⊆ S) (hRes : Disjoint Res (A ∪ A'))
    (hΨ : ∀ Z ⊆ A, Z.card = z → HamOn Gh Z →
      (∀ U ⊆ Z ∪ (S \ (A' ∪ E)), U.card ≤ 2 * m → d * U.card ≤ (nbIn G₀ U Z).card) → Ψ Z)
    (h1 : 4 * w ≤ z') (h2 : z' ≤ 5 * w) (h3 : A.card ≤ w)
    (h4 : 9 * w ≤ 10 * A.card) (h5 : 2 * z ≤ w) (h6 : 200 * h + 500 ≤ k) (h7 : 1000 * k ≤ w)
    (hN : N = (z' + A.card - z) / (k / 2) + 1) (hq : k / 2 + 1 ≤ q) (hB : B + 15 * w ≤ B')
    (hz : zmin ≤ z) (hz' : 24 * d * m ≤ z) :
    LevState G k q c₀ Φ A' (Res ∪ A) (used ∪ E) z' B' (HamOn G) := by
  have := Fintype.ofFinite V
  obtain ⟨ι, _, _, u, v, κ, huv, hused, hBc, hκ, hcount, hC⟩ := hSt
  obtain ⟨n1, n2, n3, n4, n5⟩ := lev_num h1 h2 h3 h4 h5 h6 h7 hN
  have hN0 : 0 < N := by rw [hN]; exact Nat.succ_pos _
  obtain ⟨u', v', huv', hE'⟩ := lev_enum E hE
  obtain ⟨κ', hκ1, hκ2⟩ := lev_lengths (z' + A.card - z) N hN0
  have hsum : ∑ i, κ' i + z = z' + A.card := by omega
  have hu' : ∀ i, u' i ∈ E := fun i => by
    rw [hE']; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hv' : ∀ i, v' i ∈ E := fun i => by
    rw [hE']; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hu : ∀ i, u i ∈ used := fun i => by
    rw [hused]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hv : ∀ i, v i ∈ used := fun i => by
    rw [hused]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hne : ∀ x ∈ E, ∀ y ∈ used, x ≠ y := fun x hx y hy h => disjoint_left.1 hEu hx (h ▸ hy)
  have hdRA : Disjoint Res A := hRes.mono_right subset_union_left
  refine ⟨ι ⊕ Fin N, inferInstance, inferInstance, Sum.elim u u', Sum.elim v v', Sum.elim κ κ',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu1 := huv.comp Sum.inl_injective
    have hv1 := huv.comp Sum.inr_injective
    have hu2 := huv'.comp Sum.inl_injective
    have hv2 := huv'.comp Sum.inr_injective
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · rw [hu1 (show (Sum.elim u v ∘ Sum.inl) i = (Sum.elim u v ∘ Sum.inl) j from hij)]
    · exact absurd hij.symm (hne _ (hu' j) _ (hu i))
    · have := @huv (.inl i) (.inr j) hij
      simp at this
    · exact absurd hij.symm (hne _ (hv' j) _ (hu i))
    · exact absurd hij (hne _ (hu' i) _ (hu j))
    · rw [hu2 (show (Sum.elim u' v' ∘ Sum.inl) i = (Sum.elim u' v' ∘ Sum.inl) j from hij)]
    · exact absurd hij (hne _ (hu' i) _ (hv j))
    · have := @huv' (.inl i) (.inr j) hij
      simp at this
    · have := @huv (.inr i) (.inl j) hij
      simp at this
    · exact absurd hij.symm (hne _ (hu' j) _ (hv i))
    · rw [hv1 (show (Sum.elim u v ∘ Sum.inr) i = (Sum.elim u v ∘ Sum.inr) j from hij)]
    · exact absurd hij.symm (hne _ (hv' j) _ (hv i))
    · exact absurd hij (hne _ (hv' i) _ (hu j))
    · have := @huv' (.inr i) (.inl j) hij
      simp at this
    · exact absurd hij (hne _ (hv' i) _ (hv j))
    · rw [hv2 (show (Sum.elim u' v' ∘ Sum.inr) i = (Sum.elim u' v' ∘ Sum.inr) j from hij)]
  · rw [hused, hE']
    ext x
    simp only [mem_union, mem_image, mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    tauto
  · rw [Fintype.card_sum, Fintype.card_fin, mul_add]
    omega
  · rintro (i | i)
    · exact hκ i
    · have := hκ2 i
      simp only [Sum.elim_inr]
      omega
  · rw [Fintype.sum_sum_type, card_union_of_disjoint hdRA]
    simp only [Sum.elim_inl, Sum.elim_inr]
    omega
  · refine hC.step hL hG₀ u' v' κ' hN0 n1 (fun i => hES (hu' i)) (fun i => hES (hv' i)) huv' hA'
      hRes ?_ hsum (fun i => n4.trans (hκ2 i).1) hz hz'
    intro Z hZ hZc hH hU
    refine hΨ Z hZ hZc hH ?_
    rw [hE', ← union_assoc]
    exact hU

end
end LevelsAPart

/-! ### Induction over the nested zones -/

section LevelsBPart
open Finset Filter

/-- The classes used at the levels: those of the base at level `0`, trivial ones later. -/
private def levCl {V : Type*} (cls : V → V) : ℕ → V → V
  | 0 => cls
  | _ + 1 => id

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem lev_cut_le (cls : V → V) (G : SimpleGraph V) : cut cls G ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
private theorem lev_cut_mono (cls : V → V) {G G' : SimpleGraph V} (h : G ≤ G')
    : cut cls G ≤ cut cls G' :=
  fun _ _ h' => ⟨h h'.1, h'.2⟩

omit [Fintype V] [DecidableEq V] in
private theorem lev_cut_id (G : SimpleGraph V) : cut id G = G :=
  le_antisymm (lev_cut_le _ _) fun _ _ h => ⟨h, h.ne⟩

/-- The data of all levels. Colours `c`: `0` for the base, `2 j + 1` for the zone `A j` and
`2 j + 2` for the entry set `E j`. -/
private structure LevData (Δ k d α a : ℕ) (cls : V → V) (G₀ G : SimpleGraph V) (A E : ℕ → Finset V)
    (m h zm : ℕ → ℕ) (c : V → ℕ) : Prop where
  hd : Δ + 4 ≤ d
  hG : G₀ ≤ G
  hα : 1 ≤ α
  hak : 1000 * k ≤ a
  cA : ∀ j ≤ α, ∀ x ∈ A j, c x = 2 * j + 1
  cE : ∀ j ≤ α, ∀ x ∈ E j, c x = 2 * j + 2
  Ac1 : ∀ j ≤ α, (A j).card ≤ 10 ^ j * a
  Ac2 : ∀ j ≤ α, 9 * (10 ^ j * a) ≤ 10 * (A j).card
  Ec : ∀ j ≤ α, 10 ^ j * a ≤ 2 * (E j).card
  hh : ∀ j ≤ α, 200 * h j + 500 ≤ k
  hzm : ∀ j ≤ α, 100 * (Δ + 1) * zm j ≤ 10 ^ j * a
  hmz : ∀ j ≤ α, 24 * d * m j ≤ zm j
  lev : ∀ j < α, LevelOK (cut (levCl cls j) G₀) (cut (levCl cls j) G) (A j) (A (j + 1) ∪ E j)
    (m j) d (h j) (zm j)
  last : ∀ S, Disjoint (A α) S → LevelOK G₀ G (A α) S (m α) d (h α) (zm α)

/-- The number of vertices left over in zone `j`. -/
private def levZ (z₀ : ℕ) (A : ℕ → Finset V) : ℕ → ℕ
  | 0 => z₀
  | j + 1 => (A (j + 1)).card / 2

/-- The property of the left over vertices in zone `j`. -/
private def levPsi (Ψ₀ : Finset V → Prop) (G : SimpleGraph V) : ℕ → Finset V → Prop
  | 0 => Ψ₀
  | _ + 1 => HamOn G

variable {Δ k d α a z₀ c₀ B : ℕ} {cls : V → V} {G₀ G : SimpleGraph V} {A E : ℕ → Finset V}
  {m h zm : ℕ → ℕ} {c : V → ℕ} {Ψ₀ Φ : Finset V → Prop} {Res used : Finset V} {s : V}

omit [Fintype V] in
private theorem LevData.z_le (hD : LevData Δ k d α a cls G₀ G A E m h zm c)
    (hz1 : a ≤ 100 * (Δ + 1) * z₀) (hz2 : 2 * z₀ ≤ a) {j : ℕ} (hj : j ≤ α) :
    2 * levZ z₀ A j ≤ 10 ^ j * a ∧ zm j ≤ levZ z₀ A j := by
  cases j with
  | zero =>
    refine ⟨by simpa [levZ] using hz2, ?_⟩
    have h1 := hD.hzm 0 hj
    simp only [pow_zero, one_mul] at h1
    exact Nat.le_of_mul_le_mul_left (h1.trans hz1) (by positivity)
  | succ j =>
    have h1 := hD.hzm _ hj
    have h2 := hD.Ac1 _ hj
    have h3 := hD.Ac2 _ hj
    have h4 : 100 * 1 * zm (j + 1) ≤ 100 * (Δ + 1) * zm (j + 1) := by gcongr; omega
    simp only [levZ]
    omega

omit [Fintype V] in
private theorem LevData.induct [Finite V] (hD : LevData Δ k d α a cls G₀ G A E m h zm c)
    (hz1 : a ≤ 100 * (Δ + 1) * z₀) (hz2 : 2 * z₀ ≤ a) (hR : ∀ x ∈ Res, c x = 0)
    (hs : s ∈ E 0)
    (hΨ : ∀ Z ⊆ A 0, HamOn (cut cls G) Z → (∀ U ⊆ insert s Z, U.card ≤ 2 * m 0 →
      (Δ + 4) * U.card ≤ (nbIn G U Z).card) → Ψ₀ Z)
    (hused : ∀ x ∈ used, c x = 0)
    (h0 : LevState G k (k / 2 + 1) c₀ Φ (A 0) Res used z₀ B Ψ₀) (i : ℕ) (hi : i ≤ α) :
    ∃ used' : Finset V,
      (∀ x ∈ used', x ≠ s ∧ c x % 2 = 0 ∧ c x ≤ 2 * i ∧ (c x = 0 → x ∈ used)) ∧
      LevState G k (k / 2 + 1) c₀ Φ (A i) (Res ∪ (range i).biUnion A) used' (levZ z₀ A i)
        (B + 2 * (10 ^ i * a)) (levPsi Ψ₀ G i) := by
  have := Fintype.ofFinite V
  induction i with
  | zero =>
    refine ⟨used, fun x hx => ⟨?_, by simp [hused x hx], by simp [hused x hx], fun _ => hx⟩, ?_⟩
    · rintro rfl
      have := hD.cE 0 hi x hs
      have := hused x hx
      omega
    · obtain ⟨ι, i1, i2, u, v, κ, h1, h2, h3, h4, h5, h6⟩ := h0
      refine ⟨ι, i1, i2, u, v, κ, h1, h2, h3.trans (Nat.le_add_right _ _), h4, ?_, ?_⟩
      · simpa [levZ] using h5
      · simpa [levZ, levPsi] using h6
  | succ i ih =>
    obtain ⟨used', hu', hSt⟩ := ih (by omega)
    have hi' : i ≤ α := by omega
    obtain ⟨hz3, hz4⟩ := hD.z_le hz1 hz2 hi'
    have hAc1 := hD.Ac1 i hi'
    have hAc2 := hD.Ac2 i hi'
    have hAc3 := hD.Ac1 (i + 1) hi
    have hAc4 := hD.Ac2 (i + 1) hi
    have hEc := hD.Ec i hi'
    have hpow : 10 ^ (i + 1) * a = 10 * (10 ^ i * a) := by ring
    have haw : a ≤ 10 ^ i * a := Nat.le_mul_of_pos_left _ (by positivity)
    have hk := hD.hak
    rw [hpow] at hAc3 hAc4
    set z := levZ z₀ A i with hz
    have hz' : levZ z₀ A (i + 1) = (A (i + 1)).card / 2 := rfl
    set w := 10 ^ i * a with hw
    set N := (levZ z₀ A (i + 1) + (A i).card - z) / (k / 2) + 1 with hN
    obtain ⟨-, -, n3, -, -⟩ := lev_num (w := w) (a := (A i).card) (z := z)
      (z' := levZ z₀ A (i + 1)) (h := h i) (k := k) (N := N) (by omega) (by omega) hAc1 hAc2 hz3
      (hD.hh i hi') (by omega) hN
    obtain ⟨E', hE', hE'c⟩ : ∃ E' ⊆ (E i).erase s, E'.card = 2 * N := by
      refine exists_subset_card_eq ?_
      have := pred_card_le_card_erase (s := E i) (a := s)
      omega
    have hE'E : ∀ x ∈ E', x ≠ s ∧ x ∈ E i := fun x hx => mem_erase.1 (hE' hx)
    have hE'A : ∀ x ∈ E', x ∉ A (i + 1) := fun x hx hx' => by
      have := hD.cE i hi' x (hE'E x hx).2
      have := hD.cA _ hi x hx'
      omega
    have hEe : Disjoint E' used' := by
      rw [disjoint_left]
      intro x hx hx'
      have := hD.cE i hi' x (hE'E x hx).2
      have := (hu' x hx').2.2.1
      omega
    refine ⟨used' ∪ E', ?_, ?_⟩
    · intro x hx
      rcases mem_union.1 hx with hx | hx
      · have := hu' x hx
        exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
      · have := hD.cE i hi' x (hE'E x hx).2
        exact ⟨(hE'E x hx).1, by omega, by omega, by omega⟩
    · have hRes : Res ∪ (range (i + 1)).biUnion A = Res ∪ (range i).biUnion A ∪ A i := by
        rw [range_add_one, biUnion_insert, union_comm (A i), union_assoc]
      rw [hRes]
      refine lev_step (w := w) hSt (hD.lev i hi) ((lev_cut_le _ _).trans hD.hG) hE'c ?_ hEe
        subset_union_left ?_ ?_ (by omega) (by omega) hAc1 hAc2 hz3 (hD.hh i hi') (by omega) hN
        le_rfl (by omega) hz4 ((hD.hmz i hi').trans hz4)
      · intro x hx
        exact mem_sdiff.2 ⟨mem_union_right _ (hE'E x hx).2, hE'A x hx⟩
      · rw [disjoint_left]
        intro x hx hx'
        have h1 : c x = 2 * i + 1 ∨ c x = 2 * (i + 1) + 1 := by
          rcases mem_union.1 hx' with hx' | hx'
          · exact .inl (hD.cA i hi' x hx')
          · exact .inr (hD.cA _ hi x hx')
        rcases mem_union.1 hx with hx | hx
        · have := hR x hx
          omega
        · obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
          have := mem_range.1 hj
          have := hD.cA j (by omega) x hx
          omega
      · intro Z hZ _ hH hU
        cases i with
        | zero =>
          refine hΨ Z hZ hH fun U hU' hUc => ?_
          refine (Nat.mul_le_mul_right _ hD.hd).trans ((hU U ?_ hUc).trans (card_le_card
            (nbIn_mono ((lev_cut_le _ _).trans hD.hG) subset_rfl subset_rfl)))
          intro x hx
          rcases mem_insert.1 (hU' hx) with rfl | hx
          · refine mem_union_right _ (mem_sdiff.2 ⟨mem_union_right _ hs, ?_⟩)
            rw [mem_union]
            rintro (hx' | hx')
            · have := hD.cE 0 hi' x hs
              have := hD.cA _ hi x hx'
              omega
            · exact (hE'E x hx').1 rfl
          · exact mem_union_left _ hx
        | succ i => exact hH.mono (lev_cut_le _ _)

end

/-- The deterministic theorem: embedding a tree when all the data of the levels are given. -/
private theorem levels_det (Δ : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (b k d α a w m₀ m' D H qn : ℕ) (cls : Fin n → Fin n) (Gb G₀ G : SimpleGraph (Fin n))
      (A E : ℕ → Finset (Fin n)) (m h zm : ℕ → ℕ) (c : Fin n → ℕ)
      (W₀ Res M F₀ : Finset (Fin n)) (ι : Type) [Fintype ι] [DecidableEq ι]
      (u v : ι → Fin n) (κ : ι → ℕ),
    LevData Δ k d α a cls G₀ G A E m h zm c → Gb ≤ G → 0 < b →
    -- base
    Function.Injective (Sum.elim u v) → Disjoint Res M → A 0 ⊆ W₀ →
    (∀ x ∈ W₀, c x = 1) → (∀ x ∈ Res, c x = 0) → (∀ x ∈ M, c x = 0) →
    (∀ i, c (u i) = 0 ∧ c (v i) = 0) → (∀ i, u i ∉ Res ∧ u i ∉ M ∧ v i ∉ Res ∧ v i ∉ M) →
    (∀ x ∈ F₀, 2 * α + 3 ≤ c x) → (∀ i, 2 * κ i ≤ k) →
    (∀ τ, w ≤ τ → τ ≤ Δ * w → ∃ z₀, z₀ + Res.card = τ + M.card + ∑ i, κ i ∧
      a ≤ 100 * (Δ + 1) * z₀ ∧ 2 * z₀ ≤ a) →
    BaseOK Δ w m₀ Gb cls W₀ Res M u v κ → m₀ ≤ m 0 →
    8 * b * k * Fintype.card ι ≤ n → 200 * b * (10 ^ α * a) ≤ n →
    -- embedding
    0 < m' → m' ≤ n → Real.log n ^ (1 / 4 : ℝ) ≤ D → m' ≤ D ^ H → D ^ H ≤ D * m' →
    JoinedOn G₀ univ m' →
    (∀ U : Finset (Fin n), U.card ≤ 2 * m' →
      (4 * D + 4 * Δ + 10) * U.card ≤ (nbIn G₀ U F₀).card) →
    8 * H + 10 ≤ k → 40 * (4 * D + 4 * Δ + 10) * m' ≤ 5 * (10 ^ α * a) →
    (∀ Z, 5 * (10 ^ α * a) ≤ Z.card → Expander G₀ Z → HamOn G Z) →
    (M = ∅ ∨ K * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) →
    G ∈ GoodT n Δ b k w qn := by
  obtain ⟨K, hK, hemb⟩ := embed_main Δ
  refine ⟨K, hK, hemb.mono fun n hemb => ?_⟩
  intro b k d α a w m₀ m' D H qn cls Gb G₀ G A E m h zm c W₀ Res M F₀ ι _ _ u v κ hD hGb hb huv hRM
    hA0 cW cR cM cuv huvn cF hκ hcounts hbase hm₀ hιc hbn hm' hm'n hDl hDH hDH' hJ hF₀ hHk hf hham
    hMq t par dep D3 β Q lf hShape hQ hw1 hw2
  obtain ⟨z₀, hz0, hz1, hz2⟩ := hcounts D3.card hw1 hw2
  -- the root
  have hk := hD.hak
  have hk5 := hD.hh 0 (Nat.zero_le _)
  obtain ⟨s, hs⟩ : (E 0).Nonempty := by
    rw [← card_pos]
    have := hD.Ec 0 (Nat.zero_le _)
    omega
  have cs : c s = 2 := hD.cE 0 (Nat.zero_le _) s hs
  have hsn : ∀ x, c x ≠ 2 → x ≠ s := by rintro x hx rfl; exact hx cs
  set Φ := Fill G t par D3 s M with hΦ
  set Ψ₀ : Finset (Fin n) → Prop := fun Z => HamOn (cut cls G) Z ∧ ∀ U ⊆ insert s Z,
    U.card ≤ 2 * m₀ → (Δ + 4) * U.card ≤ (nbIn G U Z).card with hΨ₀
  have h0 : LevState G k (k / 2 + 1) (D3.card + M.card) Φ (A 0) Res
      (univ.image u ∪ univ.image v) z₀ (k * Fintype.card ι) Ψ₀ := by
    refine ⟨ι, inferInstance, inferInstance, u, v, κ, huv, rfl, le_rfl, fun i => ?_, hz0, ?_⟩
    · have := hκ i
      omega
    · intro Z hZ hZc hZΨ
      refine hbase G hGb s ?_ ?_ ?_ ?_ Z (hZ.trans hA0) hZΨ.1 hZΨ.2 _ t par dep D3
        hShape.toBranches hw1 hw2 (by omega)
      · exact fun hx => hsn s (by rw [cW s hx]; decide) rfl
      · exact fun hx => hsn s (by rw [cR s hx]; decide) rfl
      · exact fun hx => hsn s (by rw [cM s hx]; decide) rfl
      · exact fun i => ⟨hsn _ (by rw [(cuv i).1]; decide), hsn _ (by rw [(cuv i).2]; decide)⟩
  obtain ⟨used, hused, hSt⟩ := hD.induct hz1 hz2 cR hs
    (fun Z hZ hH hU => ⟨hH, fun U hU' hUc => hU U hU' (hUc.trans (by omega))⟩)
    (by
      intro x hx
      rcases mem_union.1 hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exacts [(cuv i).1, (cuv i).2]) h0 α le_rfl
  -- the last level
  obtain ⟨hz3, hz4⟩ := hD.z_le hz1 hz2 le_rfl
  have hAc1 := hD.Ac1 α le_rfl
  have hAc2 := hD.Ac2 α le_rfl
  have hEc := hD.Ec α le_rfl
  have haw : a ≤ 10 ^ α * a := Nat.le_mul_of_pos_left _ (by positivity)
  set z := levZ z₀ A α with hz
  set W := 10 ^ α * a with hW
  set N := (5 * W + (A α).card - z) / (k / 2) + 1 with hN
  obtain ⟨-, -, n3, -, -⟩ := lev_num (w := W) (a := (A α).card) (z := z)
    (z' := 5 * W) (h := h α) (k := k) (N := N) (by omega) (by omega) hAc1 hAc2 hz3
    (hD.hh α le_rfl) (by omega) hN
  obtain ⟨E', hE', hE'c⟩ : ∃ E' ⊆ (E α).erase s, E'.card = 2 * N := by
    refine exists_subset_card_eq ?_
    have := pred_card_le_card_erase (s := E α) (a := s)
    omega
  have hE'E : ∀ x ∈ E', x ≠ s ∧ c x = 2 * α + 2 := fun x hx =>
    ⟨(mem_erase.1 (hE' hx)).1, hD.cE α le_rfl x (mem_erase.1 (hE' hx)).2⟩
  set R := Res ∪ (range α).biUnion A with hR
  have hRc : ∀ x ∈ R, (x ∈ Res ∧ c x = 0) ∨ (c x % 2 = 1 ∧ c x < 2 * α + 1) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact .inl ⟨hx, cR x hx⟩
    · obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
      have := mem_range.1 hj
      have := hD.cA j (by omega) x hx
      exact .inr (by omega)
  have hAα : ∀ x ∈ A α, c x = 2 * α + 1 := hD.cA α le_rfl
  have hEe : Disjoint E' used := by
    rw [disjoint_left]
    intro x hx hx'
    have := (hE'E x hx).2
    have := (hused x hx').2.2
    omega
  set P := insert s (R ∪ A α ∪ M ∪ (used ∪ E')) with hP
  set F := univ \ P with hF
  have hFP : ∀ x ∈ F, x ∉ P := fun x hx => (mem_sdiff.1 hx).2
  have hF₀F : F₀ ⊆ F := by
    intro x hx
    have hcx := cF x hx
    refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
    simp only [hP, mem_insert, mem_union]
    rintro (rfl | ((hx | hx) | hx) | (hx | hx))
    · omega
    · have := hRc x hx
      omega
    · have := hAα x hx
      omega
    · have := cM x hx
      omega
    · have := (hused x hx).2.2
      omega
    · have := (hE'E x hx).2
      omega
  have hRA : Disjoint R (A α) := by
    rw [disjoint_left]
    intro x hx hx'
    have := hAα x hx'
    have := hRc x hx
    omega
  have hSt' := lev_step (w := W) (E := E') (A' := F) (S := F ∪ E') (N := N) (z' := 5 * W)
    (B' := k * Fintype.card ι + 2 * W + 15 * W) (q := k / 2 + 1) hSt
    (hD.last (F ∪ E') (by
      rw [disjoint_left]
      intro x hx hx'
      rcases mem_union.1 hx' with hx' | hx'
      · exact hFP x hx' (by simp [hP, hx])
      · have := hAα x hx
        have := (hE'E x hx').2
        omega)) hD.hG hE'c
    (fun x hx => mem_sdiff.2 ⟨mem_union_right _ hx, fun hx' => hFP x hx' (by simp [hP, hx])⟩) hEe
    subset_union_left (by
      rw [disjoint_union_right]
      refine ⟨hRA, disjoint_left.2 fun x hx hx' => hFP x hx' (by simp [hP, hx])⟩) (by
      intro Z hZ _ hH _
      obtain ⟨i, hi⟩ : ∃ i, α = i + 1 := ⟨α - 1, by have := hD.hα; omega⟩
      rw [hi]
      exact hH) (by omega) (by omega) hAc1 hAc2 hz3 (hD.hh α le_rfl) (by omega) hN le_rfl le_rfl
    hz4 ((hD.hmz α le_rfl).trans hz4)
  obtain ⟨ι', _, _, u', v', κ', huv', hused', hBc, hκ', hcount, hC⟩ := hSt'
  -- positions
  have hue : ∀ x ∈ used ∪ E', x ≠ s ∧ x ∉ F ∧ x ∉ R ∪ A α ∧ x ∉ M := by
    intro x hx
    refine ⟨?_, fun hx' => hFP x hx' (by rw [hP]; exact mem_insert_of_mem (mem_union_right _ hx)),
      ?_⟩
    · rcases mem_union.1 hx with hx | hx
      exacts [(hused x hx).1, (hE'E x hx).1]
    · have h1 : c x % 2 = 0 ∧ (c x = 0 → x ∉ Res ∧ x ∉ M) := by
        rcases mem_union.1 hx with hx | hx
        · obtain ⟨-, h1, -, h2⟩ := hused x hx
          refine ⟨h1, fun h3 => ?_⟩
          rcases mem_union.1 (h2 h3) with h4 | h4 <;> obtain ⟨i, -, rfl⟩ := mem_image.1 h4
          exacts [⟨(huvn i).1, (huvn i).2.1⟩, (huvn i).2.2]
        · have := (hE'E x hx).2
          exact ⟨by omega, by omega⟩
      refine ⟨fun hx' => ?_, fun hx' => (h1.2 (cM x hx')).2 hx'⟩
      rcases mem_union.1 hx' with hx' | hx'
      · rcases hRc x hx' with h2 | h2
        · exact (h1.2 h2.2).1 h2.1
        · omega
      · have := hAα x hx'
        omega
  have hcu : (used ∪ E').card = 2 * Fintype.card ι' := by
    have : used ∪ E' = univ.image (Sum.elim u' v') := by
      rw [hused']
      ext x
      simp
    rw [this, card_image_of_injective _ huv', card_univ, Fintype.card_sum, two_mul]
  have hRM' : Disjoint (R ∪ A α) M := by
    rw [disjoint_left]
    intro x hx hx'
    have h1 := cM x hx'
    rcases mem_union.1 hx with hx | hx
    · rcases hRc x hx with h2 | h2
      · exact disjoint_left.1 hRM h2.1 hx'
      · omega
    · have := hAα x hx
      omega
  have hPc : P.card = (R ∪ A α).card + M.card + 2 * Fintype.card ι' + 1 := by
    rw [hP, card_insert_of_notMem, card_union_of_disjoint, card_union_of_disjoint hRM', hcu]
    · rw [disjoint_left]
      intro x hx hx'
      rcases mem_union.1 hx with hx | hx
      exacts [(hue x hx').2.2.1 hx, (hue x hx').2.2.2 hx]
    · intro hs'
      rcases mem_union.1 hs' with hs' | hs'
      · rcases mem_union.1 hs' with hs' | hs'
        · rcases mem_union.1 hs' with hs' | hs'
          · have := hRc s hs'
            omega
          · have := hAα s hs'
            omega
        · have := cM s hs'
          omega
      · exact (hue s hs').1 rfl
  have hFc : F.card + (R ∪ A α).card + M.card + 2 * Fintype.card ι' + 1 = n := by
    have h1 : F.card = n - P.card := by
      rw [hF, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h2 : P.card ≤ n := by
      simpa using card_le_univ P
    omega
  have hcardι : Fintype.card ι' ≤ n / (b * k) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hb (by omega))]
    have h1 : b * (k * Fintype.card ι') ≤ b * (k * Fintype.card ι + 2 * W + 15 * W) :=
      Nat.mul_le_mul_left _ hBc
    have h2 : b * (k * Fintype.card ι + 2 * W + 15 * W) =
        b * k * Fintype.card ι + 17 * (b * W) := by ring
    have h3 : 8 * b * k * Fintype.card ι = 8 * (b * k * Fintype.card ι) := by ring
    have h4 : 200 * b * W = 200 * (b * W) := by ring
    have h5 : Fintype.card ι' * (b * k) = b * (k * Fintype.card ι') := by ring
    omega
  obtain ⟨g⟩ : Nonempty (ι' ↪ Fin (n / (b * k))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcardι)
  have hS' : Shape Δ k t par dep D3 (fun i => β (g i)) Q lf :=
    { hShape with
      beta_inj := fun i j i' j' hj hj' he => by
        obtain ⟨h1, h2⟩ := hShape.beta_inj _ _ _ _ hj hj' he
        exact ⟨g.injective h1, h2⟩
      beta_par := fun i => hShape.beta_par _
      beta_child := fun i => hShape.beta_child _
      beta_notMem := fun i => hShape.beta_notMem _
      beta_last := fun i => hShape.beta_last _ }
  have hu'm : ∀ i, u' i ∈ used ∪ E' := fun i => by
    rw [hused']; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hv'm : ∀ i, v' i ∈ used ∪ E' := fun i => by
    rw [hused']; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hsP : s ∈ P := mem_insert_self _ _
  have hm8 : 40 * 10 * m' ≤ 40 * (4 * D + 4 * Δ + 10) * m' := by gcongr; omega
  refine hemb G₀ G m' D H k (5 * W) s M (R ∪ A α) F ι' u' v' κ' t par dep D3
    (fun i => β (g i)) Q lf hS' (by omega) hD.hG hm' hm'n hDl hDH hDH' ?_ ?_ huv' ?_ ?_ ?_
    hRM'.symm ?_ ?_ ?_ ?_ hFc ?_ ?_ (by omega) hf ?_
  · exact fun X Y h1 h2 h3 => hJ X (subset_univ _) Y (subset_univ _) h1 h2 h3
  · exact fun U hU => (hF₀ U hU).trans (card_le_card (nbIn_mono le_rfl subset_rfl hF₀F))
  · exact fun i => have h1 := hue _ (hu'm i); ⟨h1.2.1, h1.2.2.1, h1.2.2.2, h1.1⟩
  · exact fun i => have h1 := hue _ (hv'm i); ⟨h1.2.1, h1.2.2.1, h1.2.2.2, h1.1⟩
  · exact disjoint_left.2 fun x hx hx' => hFP x hx' (by simp [hP, hx])
  · refine disjoint_left.2 fun x hx hx' => hFP x hx' ?_
    rw [hP, mem_insert, mem_union, mem_union]
    exact .inr (.inl (.inl hx))
  · intro hx
    have := cM s hx
    omega
  · intro hx
    rcases mem_union.1 hx with hx | hx
    · have := hRc s hx
      omega
    · have := hAα s hx
      omega
  · exact fun hx => hFP s hx hsP
  · rcases hMq with hMq | ⟨h1, h2⟩
    · exact .inl hMq
    · refine .inr ⟨h2.trans ?_, h1.trans hQ⟩
      have hQ' : (qn : ℝ) ≤ Q.card := by exact_mod_cast hQ
      exact mul_le_mul_of_nonneg_right hQ' (pow_nonneg (Real.log_natCast_nonneg n) 3)
  · intro i
    have := hκ' i
    omega
  · intro Z hZ hZc hZΨ
    refine hC Z hZ hZc (hham Z hZc.ge (expander_of (m := m') (hJ.mono le_rfl (subset_univ _) le_rfl)
      ?_ (by omega)))
    intro U hU hUc
    exact (Nat.mul_le_mul_right _ (by omega)).trans (hZΨ U (hU.trans (subset_insert _ _)) hUc)
end LevelsBPart

/-! ### Removing bad vertices, and the numerical conditions -/

section LevelsCPart
open Finset Filter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of one colour. -/
private def levCol (c : V → ℕ) (i : ℕ) : Finset V := univ.filter fun x => c x = i

/-- The vertices of three colours used at level `j`. -/
private def levOm (c : V → ℕ) (j : ℕ)
    : Finset V := univ.filter fun x => 2 * j + 1 ≤ c x ∧ c x ≤ 2 * j + 3

omit [DecidableEq V] in
private theorem mem_levCol {c : V → ℕ} {i : ℕ} {x : V} : x ∈ levCol c i ↔ c x = i := by simp
    [levCol]

omit [DecidableEq V] in
private theorem mem_levOm {c : V → ℕ} {j : ℕ} {x : V} :
    x ∈ levOm c j ↔ 2 * j + 1 ≤ c x ∧ c x ≤ 2 * j + 3 := by simp [levOm]

omit [DecidableEq V] in
private theorem lev_card_Om (c : V → ℕ) (j : ℕ) : (levOm c j).card =
    (levCol c (2 * j + 1)).card + (levCol c (2 * j + 2)).card + (levCol c (2 * j + 3)).card := by
  classical
  have h : levOm c j = levCol c (2 * j + 1) ∪ levCol c (2 * j + 2) ∪ levCol c (2 * j + 3) := by
    ext x
    simp only [mem_levOm, mem_union, mem_levCol]
    omega
  rw [h, card_union_of_disjoint, card_union_of_disjoint]
  · rw [disjoint_left]; intro x; simp only [mem_levCol]; omega
  · rw [disjoint_left]; intro x; simp only [mem_union, mem_levCol]; omega

/-- Removing few vertices from the zones and entry sets makes small sets expand. -/
private theorem lev_clean {cls : V → V} {G : SimpleGraph V} {α d : ℕ} {m : ℕ → ℕ} {c : V → ℕ}
    (hJ : ∀ j < α, JoinedOn (cut (levCl cls j) G) (levOm c j) (m j)) (hm : ∀ j ≤ α, 0 < m j)
    (hmono : ∀ j, m j ≤ m (j + 1))
    (hbig : ∀ j ≤ α, (3 * d + 9) * m j ≤ (levCol c (2 * j + 1)).card) :
    ∃ A E : ℕ → Finset V, (∀ j ≤ α, A j ⊆ levCol c (2 * j + 1) ∧
        (levCol c (2 * j + 1)).card ≤ (A j).card + 2 * m j) ∧
      (∀ j ≤ α, E j ⊆ levCol c (2 * j + 2) ∧
        (levCol c (2 * j + 2)).card ≤ (E j).card + m j) ∧
      ∀ j < α, ∀ U ⊆ A j ∪ (A (j + 1) ∪ E j), U.card ≤ 2 * m j →
        d * U.card ≤ (nbIn (cut (levCl cls j) G) U (A j)).card := by
  have key : ∀ j P, ∃ B : Finset V, j < α → P.card ≤ m j → B ⊆ levOm c j ∧ B.card ≤ m j ∧
      ∀ U ⊆ (levOm c j \ P) \ B, U.card ≤ 2 * m j →
        d * U.card ≤ (nbIn (cut (levCl cls j) G) U ((levCol c (2 * j + 1) \ P) \ B)).card := by
    intro j P
    by_cases h : j < α ∧ P.card ≤ m j
    · obtain ⟨B, h1, h2, h3⟩ := exists_expanding_fam (e := 1) (hm j h.1.le)
        ((hJ j h.1).mono le_rfl (Ω' := levOm c j \ P) sdiff_subset le_rfl)
        (fun _ => levCol c (2 * j + 1) \ P) (fun _ => d)
        (fun _ => sdiff_subset_sdiff (fun x hx => by
          rw [mem_levCol] at hx; rw [mem_levOm]; omega) subset_rfl) (fun _ => by
          have h1 := le_card_sdiff P (levCol c (2 * j + 1))
          have h2 := hbig j h.1.le
          have h3 : (3 * d + 9) * m j = (3 * d + 2 * 1 + 6) * m j + m j := by ring
          omega)
      exact ⟨B, fun _ _ => ⟨h1.trans sdiff_subset, by omega, h3 0⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using key
  let B : ℕ → Finset V := fun j => Nat.rec ∅ (fun j P => if j < α then f j P else ∅) j
  have hB0 : B 0 = ∅ := rfl
  have hB1 : ∀ j < α, B (j + 1) = f j (B j) := fun j hj => ite_eq_left hj
  have hB2 : ∀ j, α ≤ j → B (j + 1) = ∅ := fun j hj => ite_eq_right (by omega)
  have hBc : ∀ j ≤ α, (B j).card ≤ m j := by
    intro j hj
    induction j with
    | zero => simp [hB0]
    | succ j ih =>
      rw [hB1 j hj]
      exact (hf j _ hj (ih (by omega))).2.1.trans (hmono j)
  have hB : ∀ j < α, B (j + 1) ⊆ levOm c j ∧ (B (j + 1)).card ≤ m j ∧
      ∀ U ⊆ (levOm c j \ B j) \ B (j + 1), U.card ≤ 2 * m j →
        d * U.card ≤ (nbIn (cut (levCl cls j) G) U
          ((levCol c (2 * j + 1) \ B j) \ B (j + 1))).card := by
    intro j hj
    rw [hB1 j hj]
    exact hf j _ hj (hBc j hj.le)
  have hBs : ∀ j ≤ α, ∀ x ∈ B j, c x ≤ 2 * j + 1 := by
    intro j hj x hx
    cases j with
    | zero => simp [hB0] at hx
    | succ j =>
      have := mem_levOm.1 ((hB j hj).1 hx)
      omega
  have hBc' : ∀ j ≤ α, (B (j + 1)).card ≤ m j := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact (hB j hj).2.1
    · simp [hB2 _ le_rfl]
  refine ⟨fun j => (levCol c (2 * j + 1) \ B j) \ B (j + 1),
    fun j => levCol c (2 * j + 2) \ B (j + 1),
    fun j hj => ⟨sdiff_subset.trans sdiff_subset, ?_⟩, fun j hj => ⟨sdiff_subset, ?_⟩, ?_⟩
  · have h1 := le_card_sdiff (B j) (levCol c (2 * j + 1))
    have h2 := le_card_sdiff (B (j + 1)) (levCol c (2 * j + 1) \ B j)
    have h3 := hBc j hj
    have h4 := hBc' j hj
    dsimp only
    omega
  · have h1 := le_card_sdiff (B (j + 1)) (levCol c (2 * j + 2))
    have h4 := hBc' j hj
    dsimp only
    omega
  · intro j hj U hU hUc
    refine (hB j hj).2.2 U (fun x hx => ?_) hUc
    have h1 := hU hx
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_levOm]
    simp only [mem_union, Finset.mem_sdiff, mem_levCol] at h1
    rcases h1 with h1 | h1 | h1
    · exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
    · refine ⟨⟨by omega, fun h2 => ?_⟩, h1.1.2⟩
      have := hBs j hj.le x h2
      omega
    · refine ⟨⟨by omega, fun h2 => ?_⟩, h1.2⟩
      have := hBs j hj.le x h2
      omega

end

/-- All numerical conditions. -/
private structure LevNum (n Δ b k d α a q R R' m' D H : ℕ) (P : ℝ) (m h zm : ℕ → ℕ) : Prop where
  hn : 8 ≤ n
  hd : Δ + 4 ≤ d
  hα : 1 ≤ α
  hak : 1000 * k ≤ a
  ha : 0 < a
  hw : 200 * b * (10 ^ α * a) ≤ n
  hq : 1 ≤ q
  m_mono : ∀ j, m j ≤ m (j + 1)
  m_pos : ∀ j, 0 < m j
  m_big : ∀ j ≤ α, 3 * Real.log n ≤ m j
  hdh : ∀ j ≤ α, m j ≤ d ^ h j
  hdh' : ∀ j ≤ α, d ^ h j ≤ d * m j
  hh : ∀ j ≤ α, 200 * h j + 500 ≤ k
  hzm : ∀ j ≤ α, 100 * (Δ + 1) * zm j ≤ 10 ^ j * a
  hmz : ∀ j ≤ α, 24 * d * m j ≤ zm j
  zm_big : ∀ j ≤ α, 3 * Real.log n ≤ zm j
  q_m : ∀ j ≤ α, 2 * q ≤ m j
  q_zm : ∀ j ≤ α, 1000 * (q + 1) ≤ zm j
  join : ∀ j ≤ α, 4 * Real.log (Real.exp 1 * (12 * (10 ^ j * a) : ℕ) / m j) + 4 ≤ P * m j
  R_zm : ∀ j ≤ α, 10 ^ j * a ≤ R * zm j
  boost : ∀ j ≤ α, 100 * (3 * Real.log (3 * P * zm j) + 2 * R + 10) ≤ P * zm j ∧ 300 ≤ P * zm j
  m'0 : 2 ≤ m'
  m'n : m' ≤ n
  m'm : m' ≤ m α
  m'big : 3 * Real.log n ≤ m'
  D1 : Real.log n ^ (1 / 4 : ℝ) ≤ D
  DH : m' ≤ D ^ H
  DH' : D ^ H ≤ D * m'
  Hk : 8 * H + 10 ≤ k
  hf : 40 * (4 * D + 4 * Δ + 10) * m' ≤ 5 * (10 ^ α * a)
  join' : 4 * Real.log (Real.exp 1 * n / m') + 4 ≤ P * m'
  hR' : n ≤ R' * (5 * (10 ^ α * a))
  boost' : 100 * (3 * Real.log (3 * P * (5 * (10 ^ α * a) : ℕ)) + 2 * R' + 10) ≤
    P * (5 * (10 ^ α * a) : ℕ) ∧ 300 ≤ P * (5 * (10 ^ α * a) : ℕ)
  expF : ∀ x : ℕ, n ≤ 2 * x → x ≤ n → 2 * (2 * m' * (4 * D + 4 * Δ + 10 + 1)) ≤ x ∧
    ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) ≤ P * x ∧ 8 * Real.log n + 2 * (4 * D + 4 * Δ + 10 : ℕ) *
      Real.log (3 * P * x / (4 * D + 4 * Δ + 10 : ℕ)) ≤ P * x
  expA : ∀ x : ℕ, 9 * (10 ^ α * a) ≤ 10 * x → x ≤ 10 ^ α * a → 2 * (2 * m α * (d + 1)) ≤ x ∧
    (d : ℝ) ≤ P * x ∧ 8 * Real.log n + 2 * d * Real.log (3 * P * x / d) ≤ P * x
end LevelsCPart

/-! ### Three rounds of exposure -/

section LevelsDPart
open Finset Filter unitInterval

private theorem lev_exp {n : ℕ} (hn : 8 ≤ n) {x : ℝ} (hx : 3 * Real.log n ≤ x) :
    Real.exp (-x) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc Real.exp (-x) ≤ Real.exp (-(3 * Real.log n)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (n : ℝ) ^ 3 := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn0, one_div]
      norm_cast

variable {n Δ b k d α a q R R' m' D H : ℕ} {P : I} {m h zm : ℕ → ℕ}

private theorem LevNum.w_le (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm) (hb : 0 < b) :
    200 * (10 ^ α * a) ≤ n := by
  refine le_trans ?_ hN.hw
  gcongr
  omega

private theorem LevNum.α_le (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm) (hb : 0 < b) :
    α + 1 ≤ n := by
  have h1 := hN.w_le hb
  have h2 : α < 10 ^ α := Nat.lt_pow_self (by norm_num)
  have h3 : 10 ^ α * 1 ≤ 10 ^ α * a := Nat.mul_le_mul_left _ hN.ha
  omega

private theorem LevNum.a_le (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm) (j : ℕ) :
    0 < 10 ^ j * a := Nat.mul_pos (by positivity) hN.ha

/-- Classes have at most `q` elements. -/
private theorem lev_cl_card {V : Type*} [Finite V] [DecidableEq V] {cls : V → V} {W₀ : Finset V}
    {q : ℕ}
    (hq : 1 ≤ q) (h1 : ∀ x ∈ W₀, (W₀.filter fun y => cls y = cls x).card ≤ q)
    (h2 : ∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y) (j : ℕ) (Ω : Finset V) (x : V) :
    (Ω.filter fun y => levCl cls j y = levCl cls j x).card ≤ q := by
  have := Fintype.ofFinite V
  have h3 : ∀ s : Finset V, (∀ y ∈ s, y = x) → s.card ≤ q := fun s hs =>
    (card_le_card (fun y hy => mem_singleton.2 (hs y hy))).trans ((card_singleton x).trans_le hq)
  cases j with
  | zero =>
    simp only [levCl]
    by_cases hx : x ∈ W₀
    · refine (card_le_card fun y hy => ?_).trans (h1 x hx)
      have hy' := (mem_filter.1 hy).2
      refine mem_filter.2 ⟨?_, hy'⟩
      by_contra hyW
      exact hyW (h2 y hyW x hy' ▸ hx)
    · exact h3 _ fun y hy => (h2 x hx y (mem_filter.1 hy).2.symm).symm
  | succ j => exact h3 _ fun y hy => (mem_filter.1 hy).2

section
variable {cls : Fin n → Fin n} {c : Fin n → ℕ}

/-- First round. -/
private def levR1 (cls : Fin n → Fin n) (c : Fin n → ℕ) (m : ℕ → ℕ) (α : ℕ) : Set
    (SimpleGraph (Fin n)) :=
  {G | ∀ j ∈ range α, G ∈ {G : SimpleGraph (Fin n) |
    JoinedOn (cut (levCl cls j) G) (levOm c j) (m j)}}

private theorem lev_round1 (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm) (hb : 0 < b)
    (hcl : ∀ j (Ω : Finset (Fin n)) x,
      (Ω.filter fun y => levCl cls j y = levCl cls j x).card ≤ q)
    (hOm : ∀ j < α, (levOm c j).card = 12 * (10 ^ j * a)) :
    Fail P (levR1 cls c m α) ≤ n * (1 / (n : ℝ) ^ 3) := by
  refine (fail_biInter P (range α) _).trans ?_
  have h1 : ∀ j ∈ range α, Fail P {G : SimpleGraph (Fin n) |
      JoinedOn (cut (levCl cls j) G) (levOm c j) (m j)} ≤ 1 / (n : ℝ) ^ 3 := by
    intro j hj
    have hj := mem_range.1 hj
    refine (rf_joined P (levOm c j) (levCl cls j) q (m j) (hN.m_pos j) (fun x _ => hcl j _ x)
      (hN.q_m j hj.le) ?_).trans (lev_exp hN.hn (hN.m_big j hj.le))
    rw [hOm j hj]
    exact hN.join j hj.le
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [card_range, nsmul_eq_mul]
  have := hN.α_le hb
  gcongr
  omega

/-- Second round. -/
private def levR2 (A F₀ : Finset (Fin n)) (m' l mα d : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | JoinedOn (cut id G) univ m'} ∩
    ({G | ∀ U : Finset (Fin n), U.card ≤ 2 * m' → l * U.card ≤ (nbIn G U (F₀ \ U)).card} ∩
    {G | ∀ U : Finset (Fin n), U.card ≤ 2 * mα → d * U.card ≤ (nbIn G U (A \ U)).card})

private theorem lev_round2 (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm)
    {A F₀ : Finset (Fin n)}
    (hA : 9 * (10 ^ α * a) ≤ 10 * A.card) (hA' : A.card ≤ 10 ^ α * a) (hF₀ : n ≤ 2 * F₀.card) :
    Fail P (levR2 A F₀ m' (4 * D + 4 * Δ + 10) (m α) d) ≤
      1 / (n : ℝ) ^ 3 + (2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2) := by
  have hm' := hN.m'0
  refine (fail_inter _ _ _).trans (add_le_add ?_ ((fail_inter _ _ _).trans (add_le_add ?_ ?_)))
  · refine (rf_joined P univ id 1 m' (by omega) (fun x _ => ?_) (by omega) ?_).trans
      (lev_exp hN.hn hN.m'big)
    · exact (card_le_card (t := {x}) fun y hy => by simpa using hy).trans (by simp)
    · simpa using hN.join'
  · obtain ⟨h1, h2, h3⟩ := hN.expF F₀.card hF₀ (by simpa using card_le_univ F₀)
    simpa using rf_expand P F₀ (2 * m') (4 * D + 4 * Δ + 10) (by omega) h1 h2 (by simpa using h3)
  · obtain ⟨h1, h2, h3⟩ := hN.expA A.card hA hA'
    have := hN.hd
    simpa using rf_expand P A (2 * m α) d (by omega) h1 h2 (by simpa using h3)

/-- Third round. -/
private def levR3 (cls : Fin n → Fin n) (c : Fin n → ℕ) (G₀ : SimpleGraph (Fin n)) (zm : ℕ → ℕ)
    (α f : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ j ∈ range (α + 1), G ∈ {G : SimpleGraph (Fin n) | ∀ Z ⊆ levCol c (2 * j + 1),
    zm j ≤ Z.card → Expander (cut (levCl cls j) G₀) Z → HamOn (cut (levCl cls j) (G₀ ⊔ G)) Z}} ∩
  {G | ∀ Z ⊆ univ, f ≤ Z.card → Expander (cut id G₀) Z → HamOn (cut id (G₀ ⊔ G)) Z}

private theorem lev_round3 (hN : LevNum n Δ b k d α a q R R' m' D H P m h zm) (hb : 0 < b)
    (hcl : ∀ j (Ω : Finset (Fin n)) x,
      (Ω.filter fun y => levCl cls j y = levCl cls j x).card ≤ q)
    (hW : ∀ j ≤ α, (levCol c (2 * j + 1)).card = 10 ^ j * a) (G₀ : SimpleGraph (Fin n)) :
    Fail P (levR3 cls c G₀ zm α (5 * (10 ^ α * a))) ≤ n * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3 := by
  refine (fail_inter _ _ _).trans (add_le_add ?_ ?_)
  · refine (fail_biInter P (range (α + 1)) _).trans ?_
    have h1 : ∀ j ∈ range (α + 1), Fail P {G : SimpleGraph (Fin n) | ∀ Z ⊆ levCol c (2 * j + 1),
        zm j ≤ Z.card → Expander (cut (levCl cls j) G₀) Z →
          HamOn (cut (levCl cls j) (G₀ ⊔ G)) Z} ≤ 1 / (n : ℝ) ^ 3 := by
      intro j hj
      have hj : j ≤ α := by have := mem_range.1 hj; omega
      have h1 := hN.q_zm j hj
      obtain ⟨h2, h3⟩ := hN.boost j hj
      exact (rf_boost P G₀ (levCol c (2 * j + 1)) (levCl cls j) q (zm j) R (by omega)
        (by rw [hW j hj]; exact hN.R_zm j hj) (fun x _ => hcl j _ x) h1 h2 h3).trans
        (lev_exp hN.hn (hN.zm_big j hj))
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [card_range, nsmul_eq_mul]
    have := hN.α_le hb
    gcongr
  · have h1 := hN.q_zm α le_rfl
    have h2 := hN.hzm α le_rfl
    have h4 : 100 * 1 * zm α ≤ 100 * (Δ + 1) * zm α := by gcongr; omega
    have h5 : zm α ≤ 5 * (10 ^ α * a) := by omega
    refine (rf_boost P G₀ univ id 1 (5 * (10 ^ α * a)) R' (by omega)
      (by simpa using hN.hR') (fun x _ => ?_) (by omega) hN.boost'.1 hN.boost'.2).trans
      (lev_exp hN.hn ((hN.zm_big α le_rfl).trans (by exact_mod_cast h5)))
    exact (card_le_card (t := {x}) fun y hy => by simpa using hy).trans (by simp)

private theorem lev_sum (hn : 8 ≤ n) : (n : ℝ) * (1 / (n : ℝ) ^ 3) + ((1 / (n : ℝ) ^ 3 +
    (2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2)) + (n * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3)) ≤ 1 / n := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) * (1 / (n : ℝ) ^ 3) + ((1 / (n : ℝ) ^ 3 +
      (2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2)) + (n * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3)) =
      (6 * n + 2) / (n : ℝ) ^ 3 := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) hn0]
  nlinarith [mul_nonneg hn0.le hn0.le]

end

private theorem lev_upper (n Δ b k w qn : ℕ) (Gb : SimpleGraph (Fin n)) :
    IsUpperSet {G | Gb ⊔ G ∈ GoodT n Δ b k w qn} := by
  intro G G' h hG t par dep D3 β Q lf hS h1 h2 h3
  obtain ⟨ψ, hψ, hadj⟩ := hG t par dep D3 β Q lf hS h1 h2 h3
  exact ⟨ψ, hψ, fun x hx => sup_le_sup_left h Gb (hadj x hx)⟩

/-- The three rounds together. -/
private theorem lev_prob (Δ : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (b k d α a w m₀ m' D H qn q R R' : ℕ) (cls : Fin n → Fin n) (Gb : SimpleGraph (Fin n))
      (m h zm : ℕ → ℕ) (c : Fin n → ℕ) (P P₂ p : I)
      (W₀ Res M : Finset (Fin n)) (ι : Type) [Fintype ι] [DecidableEq ι]
      (u v : ι → Fin n) (κ : ι → ℕ),
    LevNum n Δ b k d α a q R R' m' D H P m h zm → 0 < b →
    (P₂ : ℝ) = 2 * P → 3 * (P : ℝ) ≤ p →
    -- colours
    levCol c 1 = W₀ → (∀ j ≤ α, (levCol c (2 * j + 1)).card = 10 ^ j * a) →
    (∀ j ≤ α, (levCol c (2 * j + 2)).card = 10 ^ j * a) →
    n ≤ 2 * (univ.filter fun x => 2 * α + 3 ≤ c x).card →
    (∀ x ∈ Res, c x = 0) → (∀ x ∈ M, c x = 0) → (∀ i, c (u i) = 0 ∧ c (v i) = 0) →
    -- base
    Function.Injective (Sum.elim u v) → Disjoint Res M →
    (∀ i, u i ∉ Res ∧ u i ∉ M ∧ v i ∉ Res ∧ v i ∉ M) → (∀ i, 2 * κ i ≤ k) →
    (∀ x ∈ W₀, (W₀.filter fun y => cls y = cls x).card ≤ q) →
    (∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y) →
    (∀ τ, w ≤ τ → τ ≤ Δ * w → ∃ z₀, z₀ + Res.card = τ + M.card + ∑ i, κ i ∧
      a ≤ 100 * (Δ + 1) * z₀ ∧ 2 * z₀ ≤ a) →
    BaseOK Δ w m₀ Gb cls W₀ Res M u v κ → m₀ ≤ m 0 →
    8 * b * k * Fintype.card ι ≤ n →
    (M = ∅ ∨ K * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) →
    Fail p {G | Gb ⊔ G ∈ GoodT n Δ b k w qn} ≤ 1 / n := by
  obtain ⟨K, hK, hdet⟩ := levels_det Δ
  refine ⟨K, hK, hdet.mono fun n hdet => ?_⟩
  intro b k d α a w m₀ m' D H qn q R R' cls Gb m h zm c P P₂ p W₀ Res M ι _ _ u v κ hN hb hP₂ hp
    cW hW hEn hF₀ cR cM cuv huv hRM huvn hκ hcl1 hcl2 hcounts hbase hm₀ hιc hMq
  have hcl := lev_cl_card hN.hq hcl1 hcl2
  have hOm : ∀ j < α, (levOm c j).card = 12 * (10 ^ j * a) := by
    intro j hj
    have h1 := hW (j + 1) hj
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_succ] at h1
    rw [lev_card_Om, hW j hj.le, hEn j hj.le, h1]
    ring
  have hP0 : (0 : ℝ) ≤ P := P.2.1
  refine le_trans (sprinkle (p₁ := P) (p₂ := P₂) (by rw [hP₂]; linarith) (lev_upper n Δ b k w qn Gb)
    (lev_round1 hN hb hcl hOm) (δ₂ := ((1 / (n : ℝ) ^ 3 +
    (2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2)) + (n * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3))) ?_
    (by positivity)) (lev_sum hN.hn)
  intro G₁ hG₁
  have hmd : ∀ j ≤ α, 24 * d * m j * 100 ≤ 10 ^ j * a := by
    intro j hj
    have h1 := hN.hmz j hj
    have h2 := hN.hzm j hj
    have h3 : 100 * 1 * zm j ≤ 100 * (Δ + 1) * zm j := by gcongr; omega
    omega
  have hd := hN.hd
  have hdm : ∀ j, 4 * m j ≤ d * m j := fun j => Nat.mul_le_mul_right _ (by omega)
  obtain ⟨A, E, hA, hE, hexp⟩ := lev_clean (cls := cls) (G := G₁) (α := α) (d := d) (m := m)
    (c := c) (fun j hj => hG₁ j (mem_range.2 hj)) (fun j _ => hN.m_pos j) hN.m_mono (by
      intro j hj
      rw [hW j hj]
      have h1 := hmd j hj
      have h2 := hdm j
      have h3 : (3 * d + 9) * m j = 3 * (d * m j) + 9 * m j := by ring
      have h4 : 24 * d * m j * 100 = 2400 * (d * m j) := by ring
      omega)
  have hA2 : ∀ j ≤ α, 9 * (10 ^ j * a) ≤ 10 * (A j).card := by
    intro j hj
    have h1 := (hA j hj).2
    rw [hW j hj] at h1
    have h2 := hmd j hj
    have h3 := hdm j
    have h4 : 24 * d * m j * 100 = 2400 * (d * m j) := by ring
    omega
  have hA1 : ∀ j ≤ α, (A j).card ≤ 10 ^ j * a := by
    intro j hj
    rw [← hW j hj]
    exact card_le_card (hA j hj).1
  have hE2 : ∀ j ≤ α, 10 ^ j * a ≤ 2 * (E j).card := by
    intro j hj
    have h1 := (hE j hj).2
    rw [hEn j hj] at h1
    have h2 := hmd j hj
    have h3 := hdm j
    have h4 : 24 * d * m j * 100 = 2400 * (d * m j) := by ring
    omega
  set F₀ := univ.filter fun x => 2 * α + 3 ≤ c x with hF₀def
  refine sprinkle (p₁ := P) (p₂ := P) (by rw [hP₂]; linarith)
    (𝒜 := {G₂ | G₁ ⊔ G₂ ∈ {G | Gb ⊔ G ∈ GoodT n Δ b k w qn}})
    (fun G G' h hG => lev_upper n Δ b k w qn Gb (sup_le_sup_left h G₁) hG)
    (lev_round2 hN (hA2 α le_rfl) (hA1 α le_rfl) hF₀) ?_ (by positivity)
  intro G₂ hG₂
  refine le_trans (fail_anti ?_) (lev_round3 hN hb hcl hW (G₁ ⊔ G₂))
  intro G₃ hG₃
  obtain ⟨hJ2, hF2, hA2'⟩ := hG₂
  obtain ⟨hH1, hH2⟩ := hG₃
  set G₀ := G₁ ⊔ G₂ with hG₀
  set G := Gb ⊔ (G₀ ⊔ G₃) with hG
  have hG₀G : G₀ ≤ G := le_sup_left.trans le_sup_right
  have hJ2' : JoinedOn G₀ univ m' := by
    have h1 : JoinedOn (cut id G₂) univ m' := hJ2
    rw [lev_cut_id] at h1
    exact h1.mono le_sup_right subset_rfl le_rfl
  have hEA : ∀ U : Finset (Fin n), U.card ≤ 2 * m α → d * U.card ≤ (nbIn G₀ U (A α)).card :=
    fun U hU => (hA2' U hU).trans (card_le_card (nbIn_mono le_sup_right subset_rfl sdiff_subset))
  have cA : ∀ j ≤ α, ∀ x ∈ A j, c x = 2 * j + 1 := fun j hj x hx => mem_levCol.1 ((hA j hj).1 hx)
  have cE : ∀ j ≤ α, ∀ x ∈ E j, c x = 2 * j + 2 := fun j hj x hx => mem_levCol.1 ((hE j hj).1 hx)
  have hham : ∀ j ≤ α, ∀ Z ⊆ A j, zm j ≤ Z.card → Expander (cut (levCl cls j) G₀) Z →
      HamOn (cut (levCl cls j) G) Z := fun j hj Z hZ hZc hZE =>
    (hH1 j (mem_range.2 (by omega)) Z (hZ.trans (hA j hj).1) hZc hZE).mono
      (lev_cut_mono _ le_sup_right)
  have hD : LevData Δ k d α a cls G₀ G A E m h zm c := by
    refine ⟨hN.hd, hG₀G, hN.hα, hN.hak, cA, cE, hA1, hA2, hE2, hN.hh, hN.hzm, hN.hmz, ?_, ?_⟩
    · intro j hj
      refine ⟨?_, ?_, ?_, hham j hj.le, by omega, hN.m_pos j, hN.hdh j hj.le, hN.hdh' j hj.le⟩
      · rw [disjoint_left]
        intro x hx hx'
        have h1 := cA j hj.le x hx
        rcases mem_union.1 hx' with hx' | hx'
        · have := cA (j + 1) hj x hx'
          omega
        · have := cE j hj.le x hx'
          omega
      · refine JoinedOn.mono (hG₁ j (mem_range.2 hj)) (lev_cut_mono _ le_sup_left) ?_ le_rfl
        intro x hx
        rw [mem_levOm]
        rcases mem_union.1 hx with hx | hx
        · have := cA j hj.le x hx
          omega
        rcases mem_union.1 hx with hx | hx
        · have := cA (j + 1) hj x hx
          omega
        · have := cE j hj.le x hx
          omega
      · exact fun U hU hUc => (hexp j hj U hU hUc).trans
          (card_le_card (nbIn_mono (lev_cut_mono _ le_sup_left) subset_rfl subset_rfl))
    · intro S hS
      refine ⟨hS, hJ2'.mono le_rfl (subset_univ _) hN.m'm, fun U _ hU => hEA U hU, ?_, by omega,
        hN.m_pos α, hN.hdh α le_rfl, hN.hdh' α le_rfl⟩
      intro Z hZ hZc hZE
      obtain ⟨i, hi⟩ : ∃ i, α = i + 1 := ⟨α - 1, by have := hN.hα; omega⟩
      have h1 := hham α le_rfl Z hZ hZc
      have h2 : levCl cls α = id := by rw [hi]; rfl
      rw [h2, lev_cut_id, lev_cut_id] at h1
      exact h1 hZE
  have hfin : G ∈ GoodT n Δ b k w qn := by
    refine hdet b k d α a w m₀ m' D H qn cls Gb G₀ G A E m h zm c W₀ Res M F₀ ι u v κ hD le_sup_left
      hb huv hRM ?_ ?_ cR cM cuv huvn (fun x hx => (mem_filter.1 hx).2) hκ hcounts hbase hm₀ hιc
      hN.hw (by have := hN.m'0; omega) hN.m'n hN.D1 hN.DH hN.DH' hJ2' ?_ hN.Hk hN.hf ?_ hMq
    · rw [← cW]
      exact (hA 0 (Nat.zero_le _)).1
    · intro x hx
      rw [← cW] at hx
      exact mem_levCol.1 hx
    · exact fun U hU => (hF2 U hU).trans
        (card_le_card (nbIn_mono le_sup_right subset_rfl sdiff_subset))
    · intro Z hZ hZE
      have h1 := hH2 Z (subset_univ _) hZ
      rw [lev_cut_id, lev_cut_id] at h1
      exact (h1 hZE).mono le_sup_right
  have e : G = Gb ⊔ (G₁ ⊔ (G₂ ⊔ G₃)) := by rw [hG, hG₀, sup_assoc]
  rw [e] at hfin
  exact hfin
end LevelsDPart

/-! ### Fixed disjoint sets and geometric sums -/

section LevelsEPart
open Finset Filter unitInterval

/-- A colouring with prescribed class sizes. -/
private theorem lev_color {n : ℕ} (W₀ B₀ : Finset (Fin n)) (hd : Disjoint W₀ B₀) (s : ℕ → ℕ) (N : ℕ)
    (hs : W₀.card + B₀.card + ∑ i ∈ range N, s i ≤ n) :
    ∃ c : Fin n → ℕ, levCol c 1 = W₀ ∧ (∀ x ∈ B₀, c x = 0) ∧
      (∀ i < N, (levCol c (i + 2)).card = s i) ∧
      (univ.filter fun x => N + 2 ≤ c x).card + (W₀.card + B₀.card + ∑ i ∈ range N, s i) = n := by
  induction N with
  | zero =>
    refine ⟨fun x => if x ∈ W₀ then 1 else if x ∈ B₀ then 0 else 2, ?_, ?_, by simp, ?_⟩
    · ext x
      rw [mem_levCol]
      split_ifs <;> simp_all
    · intro x hx
      have : x ∉ W₀ := fun h => disjoint_left.1 hd h hx
      simp [this, hx]
    · have h1 : (univ.filter fun x => 0 + 2 ≤ if x ∈ W₀ then 1 else if x ∈ B₀ then 0 else 2) =
          univ \ (W₀ ∪ B₀) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.mem_sdiff, mem_union]
        split_ifs <;> simp_all
      have h2 : (W₀ ∪ B₀).card ≤ n := by simpa using card_le_univ (W₀ ∪ B₀)
      rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        ← card_union_of_disjoint hd]
      simp only [range_zero, sum_empty, add_zero]
      omega
  | succ N ih =>
    rw [sum_range_succ] at hs ⊢
    obtain ⟨c, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := univ.filter fun x => N + 2 ≤ c x)
      (n := s N) (by omega)
    have hT' : ∀ x ∈ T, N + 2 ≤ c x := fun x hx => (mem_filter.1 (hT hx)).2
    refine ⟨fun x => if x ∈ T then N + 2 else if N + 2 ≤ c x then N + 3 else c x, ?_, ?_, ?_, ?_⟩
    · rw [← h1]
      ext x
      simp only [mem_levCol]
      by_cases hx : x ∈ T
      · have := hT' x hx
        rw [ite_eq_left hx]
        omega
      · rw [ite_eq_right hx]
        split_ifs <;> omega
    · intro x hx
      have h5 := h2 x hx
      have h6 : x ∉ T := fun h => by have := hT' x h; omega
      dsimp only
      rw [ite_eq_right h6, ite_eq_right (by omega), h5]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [← h3 i hi]
        congr 1
        ext x
        simp only [mem_levCol]
        by_cases hx : x ∈ T
        · have := hT' x hx
          rw [ite_eq_left hx]
          omega
        · rw [ite_eq_right hx]
          split_ifs <;> omega
      · rw [← hTc]
        congr 1
        ext x
        simp only [mem_levCol]
        by_cases hx : x ∈ T
        · simp [hx]
        · rw [ite_eq_right hx]
          simp only [hx, iff_false]
          split_ifs <;> omega
    · have h5 : (univ.filter fun x => N + 1 + 2 ≤ if x ∈ T then N + 2 else
          if N + 2 ≤ c x then N + 3 else c x) = (univ.filter fun x => N + 2 ≤ c x) \ T := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.mem_sdiff]
        by_cases hx : x ∈ T
        · simp [hx]
        · rw [ite_eq_right hx]
          simp only [hx, not_false_iff, and_true]
          split_ifs <;> omega
      rw [h5, card_sdiff_of_subset hT, hTc]
      omega

private theorem lev_geom (α : ℕ) : ∑ i ∈ range (2 * α + 1), 10 ^ ((i + 1) / 2) ≤ 3 * 10 ^ α := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [show 2 * (α + 1) + 1 = 2 * α + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      show (2 * α + 1 + 1) / 2 = α + 1 by omega, show (2 * α + 1 + 1 + 1) / 2 = α + 1 by omega,
      pow_succ]
    omega

private theorem lev_clog {d m n : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hmn : m ≤ n) :
    m ≤ d ^ Nat.clog d m ∧ d ^ Nat.clog d m ≤ d * m ∧
      ∀ t : ℝ, 0 ≤ t → Real.log n ≤ t * Real.log d → (Nat.clog d m : ℝ) ≤ t + 1 := by
  have hd1 : 1 < d := by omega
  refine ⟨Nat.le_pow_clog hd1 m, ?_, ?_⟩
  · rcases Nat.lt_or_ge 1 m with h | h
    · have h1 := Nat.pow_pred_clog_lt_self d h
      have h2 : 0 < Nat.clog d m := Nat.clog_pos hd1 h
      calc d ^ Nat.clog d m = d * d ^ (Nat.clog d m).pred := by
            rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
        _ ≤ _ := Nat.mul_le_mul_left _ h1.le
    · have : m = 1 := by omega
      subst this
      simp
      omega
  · intro t ht hlog
    rcases Nat.lt_or_ge 1 m with h | h
    · have h1 := Nat.pow_pred_clog_lt_self d h
      have h2 : 0 < Nat.clog d m := Nat.clog_pos hd1 h
      have hdl : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd1)
      have h3 : ((Nat.clog d m).pred : ℝ) * Real.log d < t * Real.log d := by
        refine lt_of_lt_of_le ?_ hlog
        rw [← Real.log_pow]
        exact Real.log_lt_log (by positivity) (by exact_mod_cast h1.trans_le hmn)
      have h4 := lt_of_mul_lt_mul_right h3 hdl.le
      have h5 : ((Nat.clog d m).pred : ℝ) = Nat.clog d m - 1 := by
        rw [Nat.pred_eq_sub_one, Nat.cast_sub h2, Nat.cast_one]
      linarith
    · have : m = 1 := by omega
      subst this
      simp
      linarith

/-- The boosting condition for large `x`. -/
private theorem lev_boost_num {x R : ℝ} (hR : 0 ≤ R) (hx : 6000000 + 400 * R ≤ x) :
    100 * (3 * Real.log (3 * x) + 2 * R + 10) ≤ x ∧ 300 ≤ x := by
  have hx0 : 0 < x := by linarith
  refine ⟨?_, by linarith⟩
  have h1 : Real.log (3 * x) ≤ 2 * Real.sqrt (3 * x) := by
    have h2 : Real.log (3 * x) = 2 * Real.log (Real.sqrt (3 * x)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    rw [h2]
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : 0 < 3 * x))
    linarith
  have h3 : 1200 * Real.sqrt (3 * x) ≤ x - 3000 := by
    have h4 : Real.sqrt (3 * x) ≤ (x - 3000) / 1200 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  linarith
end LevelsEPart

/-! ### Estimates for large `n` -/

section LevelsFPart
open Finset Filter unitInterval

/-- What is used about large `n`; `y` is `(log n) ^ (1 / 4)`. -/
private theorem lev_large (Y C : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ y : ℝ, y ^ 4 = Real.log n ∧
    y = Real.log n ^ (1 / 4 : ℝ) ∧ (Y : ℝ) ≤ y ∧ Real.log (Real.log n) ≤ y ∧
    Real.log (C * Real.log n) ≤ y ∧ C * y ^ 44 ≤ n := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => Real.log n ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hL
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1 / 2 * x ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have h2 : ∀ᶠ x : ℝ in atTop, (C + 1) * Real.log x ^ 11 ≤ x := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 11)).bound
      (by positivity : (0 : ℝ) < 1 / (C + 1))
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _), id,
      Real.norm_of_nonneg (by linarith), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
    linarith
  filter_upwards [hL.eventually h1, hL.eventually_ge_atTop 1, hy.eventually_ge_atTop (Y : ℝ),
    hy.eventually_ge_atTop (2 * Real.log (C + 1)), hy.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually h2] with n h3 h4 h5 h6 h7 h8
  have hy4 : (Real.log n ^ (1 / 4 : ℝ)) ^ 4 = Real.log n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ⟨_, hy4, rfl, h5, ?_, ?_, ?_⟩
  · linarith
  · have h9 : Real.log (C * Real.log n) ≤ Real.log ((C + 1) * Real.log n) := by
      rcases Nat.eq_zero_or_pos C with hC | hC
      · subst hC
        simpa using Real.log_nonneg h4
      · have : (0 : ℝ) < C := by exact_mod_cast hC
        apply Real.log_le_log (by positivity)
        gcongr
        linarith
    have h10 : Real.log ((C + 1) * Real.log n) = Real.log (C + 1) + Real.log (Real.log n) :=
      Real.log_mul (by positivity) (by linarith)
    linarith
  · have h9 : (Real.log n ^ (1 / 4 : ℝ)) ^ 44 = Real.log n ^ 11 := by
      rw [show 44 = 4 * 11 by norm_num, pow_mul, hy4]
    rw [h9]
    refine le_trans ?_ h8
    gcongr
    linarith

/-- Bounds for the branching number. -/
private theorem lev_dOf {Δ n k : ℕ} {y : ℝ} (hy : y ^ 4 = Real.log n)
    (hy' : y = Real.log n ^ (1 / 4 : ℝ))
    (hy1 : 11 * ((Δ : ℝ) + 4) ≤ y) (hk : kLo n ≤ k) :
    0 < Real.log (Real.log n) ∧ 10 ^ 4 * (Real.log n / Real.log (Real.log n)) ≤ k ∧
    10 * (Δ + 4) ≤ dOf Δ n k ∧ (dOf Δ n k : ℝ) ≤ y ^ 2 ∧
      1000 * Real.log n / k ≤ Real.log (dOf Δ n k) := by
  have hy44 : (44 : ℝ) ≤ y := le_trans (by nlinarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]) hy1
  have hL : (44 : ℝ) ≤ Real.log n := by
    rw [← hy]
    calc (44 : ℝ) ≤ y := hy44
      _ = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hl : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hk1 : 10 ^ 4 * (Real.log n / Real.log (Real.log n)) ≤ k := by
    rw [← mul_div_assoc]
    exact Nat.ceil_le.1 hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hexp : 1000 * Real.log n / k ≤ 1 / 10 * Real.log (Real.log n) := by
    rw [div_le_iff₀ hk0]
    have := mul_le_mul_of_nonneg_left hk1 hl.le
    have h2 : Real.log (Real.log n) * (10 ^ 4 * (Real.log n / Real.log (Real.log n))) =
        10 ^ 4 * Real.log n := by field_simp
    linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp (1000 * Real.log n / k) := Real.one_le_exp (by positivity)
  refine ⟨hl, hk1, ?_, ?_, ?_⟩
  · have h1 : (10 * ((Δ : ℝ) + 4)) ≤ dOf Δ n k := by
      refine le_trans ?_ (Nat.le_ceil _)
      exact le_mul_of_one_le_right (by positivity) hexp1
    exact_mod_cast h1
  · have h1 : (dOf Δ n k : ℝ) ≤ 10 * (Δ + 4) * Real.exp (1000 * Real.log n / k) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.exp (1000 * Real.log n / k) ≤ y := by
      calc Real.exp (1000 * Real.log n / k) ≤ Real.exp (1 / 4 * Real.log (Real.log n)) :=
            Real.exp_le_exp.2 (hexp.trans (by nlinarith))
        _ = y := by rw [hy', Real.rpow_def_of_pos (by linarith), mul_comm]
    have h3 : 10 * ((Δ : ℝ) + 4) * Real.exp (1000 * Real.log n / k) + 1 ≤
        11 * (Δ + 4) * Real.exp (1000 * Real.log n / k) := by
      nlinarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
    calc (dOf Δ n k : ℝ) ≤ 11 * (Δ + 4) * Real.exp (1000 * Real.log n / k) := h1.trans h3
      _ ≤ y * y := by gcongr
      _ = y ^ 2 := by ring
  · rw [Real.le_log_iff_exp_le]
    · refine le_trans ?_ (Nat.le_ceil _)
      exact le_mul_of_one_le_left (by positivity) (by nlinarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)])
    · exact_mod_cast Nat.ceil_pos.2 (by positivity)
end LevelsFPart

/-! ### Estimates for one level -/

section LevelsGPart
open Finset Filter unitInterval

/-- The inequalities at one level, over the reals. -/
private theorem lev_core_real {η δ d A a K y P m z : ℝ} (hδ1 : 1 ≤ δ) (hηδ : η = 9600 * δ)
    (hd' : 2 ≤ d)
    (hy : 2000 ≤ y) (hK1' : 160 * η ^ 2 ≤ K) (hK2' : 600 * δ * (6000000 + 80000 * δ) ≤ K)
    (haA' : a ≤ A) (m1' : A < η * d * m) (m2' : η * d * m ≤ A + η * d)
    (z2' : A < 100 * δ * (z + 1)) (ha : K * d ^ 2 * y ^ 40 ≤ a) (hP : 0 ≤ P)
    (hPa : K * d ^ 2 ≤ 3 * P * a) :
    3 * y ^ 4 ≤ m ∧ 3 * y ^ 4 ≤ z ∧ 24 * d * m ≤ z ∧ A ≤ 200 * δ * z ∧
    1000 * (y ^ 4 + 1) ≤ z ∧ 4 * Real.log (Real.exp 1 * (12 * A) / m) + 4 ≤ P * m ∧
    100 * (3 * Real.log (3 * P * z) + 2 * (200 * δ) + 10) ≤ P * z ∧ 300 ≤ P * z := by
  have hη0' : 9600 ≤ η := by linarith
  have hηK : η ≤ K := by nlinarith
  have hδK : 10000 * δ ≤ K := by nlinarith
  have hy40 : 0 < y ^ 40 := by positivity
  have hyy : 2000 * (y ^ 4 + 1) ≤ y ^ 40 := by
    have h1 : 1 ≤ y ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (4000 : ℝ) ≤ y ^ 36 := by
      calc (4000 : ℝ) ≤ y * y := by nlinarith
        _ = y ^ 2 := by ring
        _ ≤ y ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 2000 * (y ^ 4 + 1) ≤ 4000 * y ^ 4 := by linarith
      _ ≤ y ^ 36 * y ^ 4 := by gcongr
      _ = y ^ 40 := by ring
  have hy4 : 0 < y ^ 4 := by positivity
  have hK0 : 0 < K := by linarith
  have hA1 : K * d * y ^ 40 ≤ A := by
    refine le_trans ?_ (ha.trans haA')
    have : d ≤ d ^ 2 := by nlinarith
    gcongr
  have hAη : η * d * y ^ 40 ≤ A := le_trans (by gcongr) hA1
  have hAδ : 10000 * δ * d * y ^ 40 ≤ A := le_trans (by gcongr) hA1
  have hmy : y ^ 40 ≤ m := by
    have h1 : η * d * y ^ 40 < η * d * m := hAη.trans_lt m1'
    exact (lt_of_mul_lt_mul_left h1 (by positivity)).le
  have hzy : y ^ 40 ≤ z := by
    have h1 : 100 * δ * (y ^ 40 + 1) ≤ 100 * δ * (z + 1) := by
      refine le_trans ?_ z2'.le
      refine le_trans ?_ hAδ
      have h2 : y ^ 40 + 1 ≤ 2 * y ^ 40 := by linarith
      calc 100 * δ * (y ^ 40 + 1) ≤ 100 * δ * (2 * y ^ 40) := by gcongr
        _ ≤ 10000 * δ * 2 * y ^ 40 := by nlinarith [mul_pos (by linarith : 0 < δ) hy40]
        _ ≤ _ := by gcongr
    have := le_of_mul_le_mul_left h1 (by positivity)
    linarith
  have hz200 : A ≤ 200 * δ * z := by
    have h1 : 100 * δ * (z + 1) ≤ 200 * δ * z := by
      have : (1 : ℝ) ≤ z := by linarith
      nlinarith
    linarith
  have hy1 : (1 : ℝ) ≤ y ^ 40 := by linarith
  refine ⟨by linarith, by linarith, ?_, hz200, by linarith, ?_, ?_⟩
  · -- 24 d m ≤ z
    have h1 : 24 * d * m ≤ z := by
      have h2 : 400 * δ * (24 * d * m) ≤ A + 9600 * δ * d := by
        rw [hηδ] at m2'
        linarith
      have h3 : 400 * δ * z ≥ 4 * A - 400 * δ := by linarith
      have h4 : 9600 * δ * d + 400 * δ ≤ 3 * A := by
        have h5 : δ * d ≤ δ * d * y ^ 40 := le_mul_of_one_le_right (by positivity) hy1
        have h6 : δ ≤ δ * d := le_mul_of_one_le_right (by positivity) (by linarith)
        nlinarith
      have h5 : 400 * δ * (24 * d * m) ≤ 400 * δ * z := by linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    exact h1
  · -- joinedness
    have hm0 : (0 : ℝ) < m := by linarith
    have hAy : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) hAη
    have hηd : 0 < η * d := by positivity
    have h1 : Real.exp 1 * (12 * A) / m ≤ Real.exp 1 * (12 * (η * d)) := by
      rw [div_le_iff₀ hm0, mul_assoc]
      gcongr ?_ * ?_
      linarith
    have h2 : Real.log (Real.exp 1 * (12 * A) / m) ≤ 12 * (η * d) := by
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 12 * (η * d))
      linarith
    have h3 : K * d ^ 2 ≤ 3 * P * (η * d * m) := by
      refine hPa.trans ?_
      have : 0 ≤ 3 * P := by linarith
      exact mul_le_mul_of_nonneg_left (haA'.trans m1'.le) this
    have h4 : 160 * (η * d) ≤ 3 * (P * m) := by
      have h5 : 160 * η ^ 2 * d ^ 2 ≤ 3 * P * (η * d * m) := le_trans (by gcongr) h3
      have h6 : η * d * (160 * (η * d)) ≤ η * d * (3 * (P * m)) := by
        calc η * d * (160 * (η * d)) = 160 * η ^ 2 * d ^ 2 := by ring
          _ ≤ _ := h5
          _ = _ := by ring
      exact le_of_mul_le_mul_left h6 hηd
    have h7 : (1 : ℝ) ≤ η * d := by nlinarith
    linarith
  · -- boosting
    have h1 : 6000000 + 400 * (200 * δ) ≤ P * z := by
      have h2 : K * d ^ 2 ≤ 3 * P * (200 * δ * z) :=
        hPa.trans (mul_le_mul_of_nonneg_left (haA'.trans hz200) (by linarith))
      have h3 : K * 1 ≤ K * d ^ 2 := by
        gcongr
        nlinarith
      have h4 : 600 * δ * (6000000 + 80000 * δ) ≤ 600 * δ * (P * z) := by
        calc 600 * δ * (6000000 + 80000 * δ) ≤ K * 1 := by linarith
          _ ≤ _ := h3.trans h2
          _ = _ := by ring
      have h5 := le_of_mul_le_mul_left h4 (by positivity)
      linarith
    obtain ⟨h2, h3⟩ := lev_boost_num (by positivity) h1
    rw [mul_assoc 3 P]
    exact ⟨h2, h3⟩

/-- The inequalities at one level, with zone of size `A`. -/
private theorem lev_core {Δ d A a K : ℕ} {y P : ℝ} (hd : 2 ≤ d) (hy : 2000 ≤ y) (haA : a ≤ A)
    (hK1 : 160 * (9600 * (Δ + 1)) ^ 2 ≤ K)
    (hK2 : 600 * (Δ + 1) * (6000000 + 80000 * (Δ + 1)) ≤ K)
    (ha : K * (d : ℝ) ^ 2 * y ^ 40 ≤ a) (hP : 0 ≤ P) (hPa : K * (d : ℝ) ^ 2 ≤ 3 * P * a) :
    3 * y ^ 4 ≤ (A / (9600 * (Δ + 1) * d) + 1 : ℕ) ∧ 3 * y ^ 4 ≤ (A / (100 * (Δ + 1)) : ℕ) ∧
    24 * d * (A / (9600 * (Δ + 1) * d) + 1) ≤ A / (100 * (Δ + 1)) ∧
    100 * (Δ + 1) * (A / (100 * (Δ + 1))) ≤ A ∧ A ≤ 200 * (Δ + 1) * (A / (100 * (Δ + 1))) ∧
    1000 * (y ^ 4 + 1) ≤ (A / (100 * (Δ + 1)) : ℕ) ∧
    4 * Real.log (Real.exp 1 * (12 * A : ℕ) / (A / (9600 * (Δ + 1) * d) + 1 : ℕ)) + 4 ≤
      P * (A / (9600 * (Δ + 1) * d) + 1 : ℕ) ∧
    100 * (3 * Real.log (3 * P * (A / (100 * (Δ + 1)) : ℕ)) + 2 * (200 * (Δ + 1) : ℕ) + 10) ≤
      P * (A / (100 * (Δ + 1)) : ℕ) ∧ 300 ≤ P * (A / (100 * (Δ + 1)) : ℕ) := by
  obtain ⟨η, hη⟩ : ∃ η, η = 9600 * (Δ + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 100 * (Δ + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by omega
  have he0 : 0 < e := by omega
  rw [← hη] at hK1 ⊢
  rw [← he]
  obtain ⟨m, hm⟩ : ∃ m, m = A / (η * d) + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = A / e := ⟨_, rfl⟩
  have m1 : A < η * d * m := by
    rw [hm]; exact Nat.lt_mul_div_succ A (Nat.mul_pos hη0 (by omega))
  have m2 : η * d * m ≤ A + η * d := by
    rw [hm, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le A (η * d)) _
  have z1 : e * z ≤ A := by rw [hz]; exact Nat.mul_div_le A e
  have z2 : A < e * (z + 1) := by rw [hz]; exact Nat.lt_mul_div_succ A he0
  rw [← hm, ← hz]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (Δ : ℝ) + 1 := ⟨_, rfl⟩
  have hδ1 : 1 ≤ δ := by rw [hδ]; have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _; linarith
  have hηδ : (η : ℝ) = 9600 * δ := by rw [hη, hδ]; push_cast; ring
  have heδ : (e : ℝ) = 100 * δ := by rw [he, hδ]; push_cast; ring
  have z2' : (A : ℝ) < e * (z + 1) := by exact_mod_cast z2
  rw [heδ] at z2'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := lev_core_real (η := η) (δ := δ) (d := d) (A := A)
    (a := a) (K := K) (y := y) (P := P) (m := m) (z := z) hδ1 hηδ (by exact_mod_cast hd) hy
    (by exact_mod_cast hK1) (by rw [hδ]; exact_mod_cast hK2) (by exact_mod_cast haA)
    (by exact_mod_cast m1) (by exact_mod_cast m2) z2' ha hP hPa
  refine ⟨h1, h2, by exact_mod_cast h3, z1, ?_, h5, ?_, ?_, h8⟩
  · rw [hδ] at h4
    exact_mod_cast h4
  · push_cast
    exact h6
  · have e : ((200 * (Δ + 1) : ℕ) : ℝ) = 200 * δ := by rw [hδ]; push_cast; ring
    rw [e]
    exact h7
end LevelsGPart

/-! ### Estimates for the last level -/

section LevelsHPart
open Finset Filter unitInterval

private theorem lev_top_real {n b W y ℓ C P lam m' mα d η : ℝ} (hb : 1 ≤ b) (hη : 9600 ≤ η)
    (hy : 50000 * (b * η) ≤ y) (hℓ : ℓ = Real.log (y ^ 4)) (hℓ2 : 2 ≤ ℓ) (hℓy : ℓ ≤ y)
    (hC : 100000 * b ≤ C) (hn : C * y ^ 44 ≤ n) (hP : P = C * y ^ 4 / (3 * n))
    (h1 : 24 * n * ℓ / y ^ 4 ≤ m') (h2 : m' ≤ 24 * n * ℓ / y ^ 4 + 1)
    (hl2 : lam ≤ 5 * y) (hW1 : n ≤ 2000 * b * W) (hmα : W ≤ η * d * mα) (hd' : d ≤ y ^ 2)
    (hmα0 : 0 ≤ mα) :
    3 * y ^ 4 ≤ m' ∧ m' ≤ n ∧ m' ≤ mα ∧ 40 * lam * m' ≤ 5 * W ∧
    4 * Real.log (Real.exp 1 * n / m') + 4 ≤ P * m' ∧
    (100 * (3 * Real.log (3 * P * (5 * W)) + 2 * (400 * b) + 10) ≤ P * (5 * W) ∧
      300 ≤ P * (5 * W)) ∧
    ∀ x, n ≤ 2 * x → 2 * (2 * m' * (lam + 1)) ≤ x := by
  have hbη : 9600 ≤ b * η := by nlinarith
  have hbη' : b * 9600 ≤ b * η := by gcongr
  have hy1 : 480000000 ≤ y := by linarith
  have hyb : 480000000 * b ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hy4 : 1 ≤ y ^ 4 := one_le_pow₀ (by linarith)
  have hny : y ^ 44 ≤ n := le_trans (le_mul_of_one_le_left (by positivity) hC1) hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hny
  have hny4 : y ^ 4 ≤ n := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hny
  have hm1 : 24 * n * ℓ ≤ m' * y ^ 4 := by rwa [div_le_iff₀ (by positivity)] at h1
  have hm2 : m' * y ^ 3 ≤ 25 * n := by
    have h3 : m' * y ^ 4 ≤ 24 * n * ℓ + y ^ 4 := by
      calc m' * y ^ 4 ≤ (24 * n * ℓ / y ^ 4 + 1) * y ^ 4 := by gcongr
        _ = _ := by field_simp
    have h4 : n * ℓ ≤ n * y := by gcongr
    have h5 : n ≤ n * y := le_mul_of_one_le_right hn0.le (by linarith)
    have h6 : m' * y ^ 3 * y ≤ 25 * n * y := by
      calc m' * y ^ 3 * y = m' * y ^ 4 := by ring
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h6 hy0
  have hm0 : 0 < m' := lt_of_lt_of_le (by positivity) h1
  have hW0 : 0 < W := by
    by_contra h
    have : 2000 * b * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by rw [hP]; positivity
  have hPn : P * n = C * y ^ 4 / 3 := by rw [hP]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 48 * y ^ 40 * y ^ 4 ≤ m' * y ^ 4 := by
      calc 48 * y ^ 40 * y ^ 4 = 24 * y ^ 44 * 2 := by ring
        _ ≤ 24 * n * ℓ := by gcongr
        _ ≤ _ := hm1
    have h4 := le_of_mul_le_mul_right h3 (by positivity)
    have h5 : y ^ 4 ≤ y ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have h3 : 25 ≤ y ^ 3 := by
      calc (25 : ℝ) ≤ y ^ 1 := by linarith
        _ ≤ y ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : m' * 25 ≤ m' * y ^ 3 := by gcongr
    linarith
  · have h3 : W ≤ η * y ^ 2 * mα := hmα.trans (by gcongr)
    have h4 : m' * y ^ 3 ≤ mα * y ^ 3 := by
      calc m' * y ^ 3 ≤ 25 * n := hm2
        _ ≤ 25 * (2000 * b * (η * y ^ 2 * mα)) := by gcongr; exact hW1.trans (by gcongr)
        _ = 50000 * (b * η) * (y ^ 2 * mα) := by ring
        _ ≤ y * (y ^ 2 * mα) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  · have h3 : 40 * lam * m' * y ^ 2 ≤ 5 * W * y ^ 2 := by
      calc 40 * lam * m' * y ^ 2 ≤ 40 * (5 * y) * m' * y ^ 2 := by gcongr
        _ = 200 * (m' * y ^ 3) := by ring
        _ ≤ 200 * (25 * (2000 * b * W)) := by linarith
        _ = 5 * W * (2000000 * b) := by ring
        _ ≤ 5 * W * y ^ 2 := by
          gcongr
          calc 2000000 * b ≤ y ^ 1 := by linarith
            _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact le_of_mul_le_mul_right h3 (by positivity)
  · have h3 : n / m' ≤ y ^ 4 := by
      rw [div_le_iff₀ hm0]
      nlinarith
    have h4 : Real.log (Real.exp 1 * n / m') ≤ 1 + ℓ := by
      calc Real.log (Real.exp 1 * n / m') ≤ Real.log (Real.exp 1 * y ^ 4) := by
            apply Real.log_le_log (by positivity)
            rw [mul_div_assoc]
            gcongr
        _ = 1 + ℓ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, hℓ]
    have h5 : 8 * ℓ ≤ P * m' := by
      calc 8 * ℓ ≤ 8 * C * ℓ := by nlinarith
        _ = P * (24 * n * ℓ / y ^ 4) := by rw [hP]; field_simp; ring
        _ ≤ _ := by gcongr
    linarith
  · have h3 : 6000000 + 400 * (400 * b) ≤ P * (5 * W) := by
      have h4 : C * y ^ 4 / 3 ≤ P * (2000 * b * W) := by rw [← hPn]; gcongr
      have h5 : 100000 * b * y ^ 4 ≤ C * y ^ 4 := by gcongr
      have h6 : b * (30000 * y ^ 4) ≤ b * (P * (2000 * W)) := by nlinarith
      have h7 := le_of_mul_le_mul_left h6 (by linarith)
      have h8 : y ≤ y ^ 4 := by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    obtain ⟨h4, h5⟩ := lev_boost_num (by positivity) h3
    rw [mul_assoc 3 P]
    exact ⟨h4, h5⟩
  · intro x hx
    have h3 : 2 * (2 * m' * (lam + 1)) * y ^ 2 ≤ x * y ^ 2 := by
      calc 2 * (2 * m' * (lam + 1)) * y ^ 2 ≤ 2 * (2 * m' * (6 * y)) * y ^ 2 := by
            gcongr; linarith
        _ = 24 * (m' * y ^ 3) := by ring
        _ ≤ 24 * (25 * (2 * x)) := by linarith
        _ = x * 1200 := by ring
        _ ≤ x * y ^ 2 := by
          gcongr
          · linarith
          · nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)

/-- The expansion condition for linear sized sets. -/
private theorem lev_expand_real {n b x y C P lam : ℝ} (hb : 1 ≤ b) (hy : 480000000 ≤ y)
    (hlog : Real.log (C * y ^ 4) ≤ y) (hC : 100000 * b ≤ C) (hn0 : 0 < n)
    (hP : P = C * y ^ 4 / (3 * n)) (hl1 : 1 ≤ lam) (hl2 : lam ≤ y ^ 2) (hx : n ≤ 2500 * b * x)
    (hxn : x ≤ n) : lam ≤ P * x ∧ 8 * y ^ 4 + 2 * lam * Real.log (3 * P * x / lam) ≤ P * x := by
  have hy4 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hC0 : 0 < C := by linarith
  have hy0 : 0 < y := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hPn : P * n = C * y ^ 4 / 3 := by rw [hP]; field_simp
  have hx0 : 0 < x := by
    by_contra h
    have : 2500 * b * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  have h1 : 10 * y ^ 4 ≤ P * x := by
    have h4 : C * y ^ 4 / 3 ≤ P * (2500 * b * x) := by rw [← hPn]; gcongr
    have h5 : 100000 * b * y ^ 4 ≤ C * y ^ 4 := by gcongr
    have h6 : b * (30000 * y ^ 4) ≤ b * (P * (2500 * x)) := by nlinarith
    have h7 := le_of_mul_le_mul_left h6 (by linarith)
    linarith
  have hy40 : 0 < y ^ 4 := by positivity
  refine ⟨by linarith, ?_⟩
  have h2 : Real.log (3 * P * x / lam) ≤ y := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hlog
    calc 3 * P * x / lam ≤ 3 * P * x := div_le_self (by positivity) hl1
      _ ≤ 3 * P * n := by gcongr
      _ = C * y ^ 4 := by rw [mul_assoc, hPn]; ring
  have h3 : 2 * lam * Real.log (3 * P * x / lam) ≤ 2 * y ^ 2 * y :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (by gcongr)
  have h4 : 2 * y ^ 2 * y ≤ y ^ 4 := by
    calc 2 * y ^ 2 * y = 2 * y ^ 3 := by ring
      _ ≤ y * y ^ 3 := by gcongr; linarith
      _ = _ := by ring
  linarith
end LevelsHPart

/-! ### All numerical conditions hold -/

section LevelsIPart
open Finset Filter unitInterval

private theorem lev_expA {W d M Z e x : ℕ} (h3 : 24 * d * M ≤ Z) (h4 : e * Z ≤ W) (he : 100 ≤ e)
    (hx : 9 * W ≤ 10 * x) (hd : 1 ≤ d) : 2 * (2 * M * (d + 1)) ≤ x := by
  have h5 : 100 * Z ≤ e * Z := Nat.mul_le_mul_right _ he
  calc 2 * (2 * M * (d + 1)) ≤ 2 * (2 * M * (d + d)) := by gcongr
    _ = 8 * (d * M) := by ring
    _ ≤ 24 * d * M := by rw [mul_assoc 24]; gcongr; norm_num
    _ ≤ x := by omega

private theorem lev_levels {n a b : ℕ} (hb : 0 < b) (ha0 : 0 < a) (hba : 100000 * (b * a) ≤ n) :
    ∃ α, 1 ≤ α ∧ 200 * b * (10 ^ α * a) ≤ n ∧ n ≤ 2000 * b * (10 ^ α * a) := by
  obtain ⟨T, hT⟩ : ∃ T, T = n / (200 * b) := ⟨_, rfl⟩
  have hT1 : 200 * b * T ≤ n := by rw [hT]; exact Nat.mul_div_le _ _
  have hT2 : n < 200 * b * (T + 1) := by rw [hT]; exact Nat.lt_mul_div_succ n (by omega)
  have hT3 : 10 * a ≤ T := by
    rw [hT, Nat.le_div_iff_mul_le (by omega)]
    calc 10 * a * (200 * b) = 2000 * (b * a) := by ring
      _ ≤ n := by omega
  have hTa : 10 ≤ T / a := by rwa [Nat.le_div_iff_mul_le ha0]
  refine ⟨Nat.log 10 (T / a), Nat.log_pos (by norm_num) hTa, ?_, ?_⟩
  · refine le_trans (Nat.mul_le_mul_left _ ?_) hT1
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 10 (by omega))).trans
      (Nat.div_mul_le_self _ _)
  · have h1 : T / a < 10 ^ (Nat.log 10 (T / a) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [Nat.div_lt_iff_lt_mul ha0] at h1
    calc n ≤ 200 * b * (T + 1) := hT2.le
      _ ≤ 200 * b * (10 ^ (Nat.log 10 (T / a) + 1) * a) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring

private theorem lev_size {K d y C n a k : ℝ} (hK5 : 1 ≤ K) (hd1' : 1 ≤ d) (hC0 : 1 ≤ C)
    (hy : 2000 ≤ y)
    (hCn : C * y ^ 44 ≤ n) (ha1 : K * d ^ 2 * n ≤ C * y ^ 4 * a) (hk8 : k ≤ y ^ 8 + 1) :
    K * d ^ 2 * y ^ 40 ≤ a ∧ 1000 * k ≤ a := by
  have ha : K * d ^ 2 * y ^ 40 ≤ a := by
    have h1 : K * d ^ 2 * y ^ 40 * (C * y ^ 4) ≤ a * (C * y ^ 4) := by
      calc K * d ^ 2 * y ^ 40 * (C * y ^ 4) = K * d ^ 2 * (C * y ^ 44) := by ring
        _ ≤ K * d ^ 2 * n := by gcongr
        _ ≤ C * y ^ 4 * a := ha1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hay : y ^ 40 ≤ a := by
    refine le_trans ?_ ha
    have : 1 ≤ K * d ^ 2 := one_le_mul_of_one_le_of_one_le hK5 (one_le_pow₀ hd1')
    exact le_mul_of_one_le_left (by positivity) this
  refine ⟨ha, ?_⟩
  have h1 : 1000 * (y ^ 8 + 1) ≤ y ^ 40 := by
    have h2 : 1 ≤ y ^ 8 := one_le_pow₀ (by linarith)
    have h3 : 2000 ≤ y ^ 32 := by
      calc (2000 : ℝ) ≤ y ^ 1 := by linarith
        _ ≤ y ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 1000 * (y ^ 8 + 1) ≤ 2000 * y ^ 8 := by linarith
      _ ≤ y ^ 32 * y ^ 8 := by gcongr
      _ = _ := by ring
  linarith

/-- The parameters of all levels. -/
private theorem lev_fns {Δ d a K n k α W η : ℕ} {y P : ℝ} (hd : 2 ≤ d) (hy : 2000 ≤ y)
    (hη : η = 9600 * (Δ + 1)) (hK1 : 160 * η ^ 2 ≤ K)
    (hK2 : 600 * (Δ + 1) * (6000000 + 80000 * (Δ + 1)) ≤ K)
    (ha : K * (d : ℝ) ^ 2 * y ^ 40 ≤ a) (hP : 0 ≤ P) (hPa : K * (d : ℝ) ^ 2 ≤ 3 * P * a)
    (hW : W = 10 ^ α * a) (ha0 : 0 < a) (hWn : 200 * W ≤ n) (hk4 : (10000 : ℝ) ≤ k)
    (hdk : 1000 * Real.log n / k ≤ Real.log d) :
    ∃ m h zm : ℕ → ℕ, m 0 = a / (η * d) + 1 ∧ (∀ j, m j ≤ m (j + 1)) ∧ (∀ j, 0 < m j) ∧
      (W : ℝ) ≤ η * d * m α ∧ ∀ j ≤ α, m j ≤ d ^ h j ∧ d ^ h j ≤ d * m j ∧ 200 * h j + 500 ≤ k ∧
        3 * y ^ 4 ≤ m j ∧ 3 * y ^ 4 ≤ zm j ∧ 24 * d * m j ≤ zm j ∧
        100 * (Δ + 1) * zm j ≤ 10 ^ j * a ∧ 10 ^ j * a ≤ 200 * (Δ + 1) * zm j ∧
        1000 * (y ^ 4 + 1) ≤ zm j ∧
        4 * Real.log (Real.exp 1 * (12 * (10 ^ j * a) : ℕ) / m j) + 4 ≤ P * m j ∧
        100 * (3 * Real.log (3 * P * zm j) + 2 * (200 * (Δ + 1) : ℕ) + 10) ≤ P * zm j ∧
        300 ≤ P * zm j := by
  have hη0 : 0 < η := by omega
  refine ⟨fun j => 10 ^ j * a / (η * d) + 1, fun j => Nat.clog d (10 ^ j * a / (η * d) + 1),
    fun j => 10 ^ j * a / (100 * (Δ + 1)), by simp, fun j => ?_, fun j => Nat.succ_pos _, ?_, ?_⟩
  · dsimp only
    gcongr
    · norm_num
  · rw [hW]
    exact_mod_cast (Nat.lt_mul_div_succ (10 ^ α * a) (by positivity)).le
  · intro j hj
    have h1 : a ≤ 10 ^ j * a := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 10 ^ j * a ≤ W := by
      rw [hW]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)
    obtain ⟨c1, c2, c3⟩ := lev_clog (d := d) (m := 10 ^ j * a / (η * d) + 1) (n := n)
      hd (Nat.succ_pos _) (by
        have h3 := Nat.div_le_self (10 ^ j * a) (η * d)
        omega)
    have h4 := lev_core (Δ := Δ) (d := d) (A := 10 ^ j * a) (a := a) (K := K) (y := y) (P := P) hd
      hy h1 (by rw [← hη]; exact hK1) hK2 ha hP hPa
    rw [← hη] at h4
    refine ⟨c1, c2, ?_, h4⟩
    have hk0 : (0 : ℝ) < k := by linarith
    have h5 := c3 (k / 1000) (by positivity) (by
      rw [div_le_iff₀ hk0] at hdk
      linarith)
    have h6 : (200 : ℝ) * Nat.clog d (10 ^ j * a / (η * d) + 1) + 500 ≤ k := by linarith
    exact_mod_cast h6

private theorem lev_expF {n b x y C P lam : ℝ} (hb : 1 ≤ b) (hy : 480000000 ≤ y)
    (hlog : Real.log (C * y ^ 4) ≤ y) (hC : 100000 * b ≤ C) (hn0 : 0 < n)
    (hP : P = C * y ^ 4 / (3 * n)) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 5 * y) (hx : n ≤ 2 * x)
    (hxn : x ≤ n) : lam ≤ P * x ∧ 8 * y ^ 4 + 2 * lam * Real.log (3 * P * x / lam) ≤ P * x := by
  refine lev_expand_real hb hy hlog hC hn0 hP hl1 (hl2.trans ?_) ?_ hxn
  · nlinarith
  · have : 0 < x := by linarith
    nlinarith

private theorem lev_expA' {n b x y C P d W : ℝ} (hb : 1 ≤ b) (hy : 480000000 ≤ y)
    (hlog : Real.log (C * y ^ 4) ≤ y) (hC : 100000 * b ≤ C) (hn0 : 0 < n)
    (hP : P = C * y ^ 4 / (3 * n)) (hl1 : 1 ≤ d) (hl2 : d ≤ y ^ 2) (hx : 9 * W ≤ 10 * x)
    (hnW : n ≤ 2000 * b * W) (hxn : x ≤ n) :
    d ≤ P * x ∧ 8 * y ^ 4 + 2 * d * Real.log (3 * P * x / d) ≤ P * x := by
  refine lev_expand_real hb hy hlog hC hn0 hP hl1 hl2 ?_ hxn
  have h6 : 2000 * b * W ≤ 2000 * b * (10 / 9 * x) := by gcongr; linarith
  have h8 : 0 < b * x := by
    have : 0 < 2000 * b * (10 / 9 * x) := by linarith
    linarith
  linarith

private theorem lev_numbers (Δ b : ℕ) (hb : 0 < b) : ∃ K : ℕ, 0 < K ∧ 9600 *
    (Δ + 1) ≤ K ∧ 100 * b ≤ K ∧
    ∀ C : ℕ, K ≤ C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, kLo n ≤ k → k ≤ kHi n + 1 → ∀ a : ℕ,
      K * dOf Δ n k ^ 2 * n ≤ C * Real.log n * a → K * a ≤ n →
      0 < dOf Δ n k ∧ 0 ≤ C * Real.log n / n ∧ C * Real.log n / n ≤ 1 ∧
      ∃ (α m' D H : ℕ) (m h zm : ℕ → ℕ),
        LevNum n Δ b k (dOf Δ n k) α a ⌊Real.log n⌋₊ (200 * (Δ + 1)) (400 * b) m' D H
          (C * Real.log n / (3 * n)) m h zm ∧ m 0 = a / (9600 * (Δ + 1) * dOf Δ n k) + 1 := by
  obtain ⟨η, hη⟩ : ∃ η, η = 9600 * (Δ + 1) := ⟨_, rfl⟩
  have hη0 : 9600 ≤ η := by omega
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K, 160 * η ^ 2 ≤ K ∧
      600 * (Δ + 1) * (6000000 + 80000 * (Δ + 1)) ≤ K ∧ 100000 * b ≤ K :=
    ⟨160 * η ^ 2 + 600 * (Δ + 1) * (6000000 + 80000 * (Δ + 1)) + 100000 * b,
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩
  have hK4 : η ≤ K := le_trans (by nlinarith) hK1
  rw [← hη]
  refine ⟨K, by omega, hK4, by omega, fun C hC => ?_⟩
  filter_upwards [lev_large (50000 * (b * η) + 11 * (Δ + 4) + 2000) C, eventually_ge_atTop 8]
    with n ⟨y, hy4, hy', hY, hly, hCy, hCn⟩ hn8
  intro k hk1 hk2 a ha1 ha2
  push_cast at hY
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hη0' : (9600 : ℝ) ≤ η := by exact_mod_cast hη0
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hbη : (9600 : ℝ) ≤ b * η := by nlinarith
  have hy1 : 480000000 ≤ y := by linarith
  have hyη : 50000 * ((b : ℝ) * η) ≤ y := by linarith
  have hyΔ : 11 * ((Δ : ℝ) + 4) ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨hl0, hkL, hdΔ, hdy, hdk⟩ := lev_dOf hy4 hy' hyΔ hk1
  obtain ⟨d, hd⟩ : ∃ d, d = dOf Δ n k := ⟨_, rfl⟩
  rw [← hd] at hdΔ hdy hdk ha1 ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (Real.log n) := ⟨_, rfl⟩
  rw [← hℓ] at hl0 hkL hly
  rw [← hy4] at hCy hkL hdk ha1 ⊢
  have hyy4 : y ≤ y ^ 4 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hℓ' : ℓ = Real.log (y ^ 4) := by rw [hℓ, hy4]
  have hℓ2 : 2 ≤ ℓ := by
    rw [hℓ', Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbC : 100000 * (b : ℝ) ≤ C := by exact_mod_cast hK3.trans hC
  have hC0 : (1 : ℝ) ≤ C := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- the size of `k`
  have hk4 : (10000 : ℝ) ≤ k := by
    refine le_trans ?_ hkL
    have : 1 ≤ y ^ 4 / ℓ := by rw [one_le_div hl0]; linarith
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk8 : (k : ℝ) ≤ y ^ 8 + 1 := by
    have h1 : (kHi n : ℝ) ≤ Real.log n ^ 2 := Nat.floor_le (by positivity)
    have h2 : (k : ℝ) ≤ kHi n + 1 := by exact_mod_cast hk2
    rw [← hy4] at h1
    calc (k : ℝ) ≤ (y ^ 4) ^ 2 + 1 := by linarith
      _ = _ := by ring
  -- the size of `a`
  have hK5 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  obtain ⟨ha, hak'⟩ := lev_size hK5 hd1' hC0 (by linarith) hCn ha1 hk8
  have hak : 1000 * k ≤ a := by exact_mod_cast hak'
  have hk4' : 10000 ≤ k := by exact_mod_cast hk4
  have ha0 : 0 < a := by omega
  -- the number of levels
  have hba : 100000 * (b * a) ≤ n := by
    calc 100000 * (b * a) = 100000 * b * a := by ring
      _ ≤ K * a := Nat.mul_le_mul_right _ hK3
      _ ≤ n := ha2
  obtain ⟨α, hα1, hWn, hnW⟩ := lev_levels hb ha0 hba
  obtain ⟨W, hW⟩ : ∃ W, W = 10 ^ α * a := ⟨_, rfl⟩
  rw [← hW] at hWn hnW
  have hWn' : 200 * W ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hWn
  -- one level
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C * y ^ 4 / (3 * n) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPa : K * (d : ℝ) ^ 2 ≤ 3 * P * a := by
    have h1 : 3 * P * a = C * y ^ 4 * a / n := by rw [hP]; field_simp
    rw [h1, le_div_iff₀ hn0]
    exact ha1
  obtain ⟨m, h, zm, hm0, hmm, hmp, hWm, hcore⟩ := lev_fns (Δ := Δ) (d := d) (a := a) (K := K)
    (y := y) (P := P) (n := n) (k := k) (α := α) (W := W) (by omega) (by linarith) hη hK1 hK2 ha
    hP0 hPa hW
    ha0 (by omega) hk4 (by rw [← hy4]; exact hdk)
  rw [← hP]
  have hL0 : (0 : ℝ) ≤ y ^ 4 := by positivity
  have hq1 : (⌊y ^ 4⌋₊ : ℝ) ≤ y ^ 4 := Nat.floor_le hL0
  -- the last level
  obtain ⟨m', hm'⟩ : ∃ m', m' = ⌈24 * n * ℓ / y ^ 4⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⌈y⌉₊ := ⟨_, rfl⟩
  have hD1 : y ≤ D := by rw [hD]; exact Nat.le_ceil _
  have hD2 : (D : ℝ) ≤ y + 1 := by rw [hD]; exact (Nat.ceil_lt_add_one hy0.le).le
  have hl1 : (1 : ℝ) ≤ (4 * D + 4 * Δ + 10 : ℕ) := by exact_mod_cast (by omega)
  have hl2 : ((4 * D + 4 * Δ + 10 : ℕ) : ℝ) ≤ 5 * y := by push_cast; linarith
  have hnW' : (n : ℝ) ≤ 2000 * b * W := by exact_mod_cast hnW
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := lev_top_real (n := n) (b := b) (W := W) (y := y) (ℓ := ℓ)
    (C := C) (P := P) (lam := (4 * D + 4 * Δ + 10 : ℕ)) (m' := m')
    (mα := m α) (d := d) (η := η) hb' hη0' hyη hℓ' hℓ2 hly hbC hCn hP
    (by rw [hm']; exact Nat.le_ceil _) (by rw [hm']; exact (Nat.ceil_lt_add_one (by positivity)).le)
    hl2 hnW' hWm hdy (Nat.cast_nonneg _)
  have hy41 : (100 : ℝ) ≤ y ^ 4 := by linarith
  have hm'2 : 2 ≤ m' := by
    have h1 : (2 : ℝ) ≤ m' := by linarith
    exact_mod_cast h1
  have hm'n : m' ≤ n := by exact_mod_cast t2
  have hD3 : 2 ≤ D := by
    have h1 : (2 : ℝ) ≤ D := by linarith
    exact_mod_cast h1
  obtain ⟨g1, g2, g3⟩ := lev_clog (d := D) (m := m') (n := n) hD3 (by omega) hm'n
  have hHk : 8 * Nat.clog D m' + 10 ≤ k := by
    have h1 := g3 (4 * (y ^ 4 / ℓ)) (by positivity) (by
      have h2 : ℓ = 4 * Real.log y := by rw [hℓ', Real.log_pow]; norm_num
      have h3 : Real.log y ≤ Real.log D := Real.log_le_log hy0 hD1
      rw [← hy4]
      calc y ^ 4 = 4 * (y ^ 4 / ℓ) * (ℓ / 4) := by field_simp
        _ ≤ 4 * (y ^ 4 / ℓ) * Real.log D := by gcongr; linarith)
    have h2 : (8 : ℝ) * Nat.clog D m' + 10 ≤ k := by linarith
    exact_mod_cast h2
  have hCn1 : C * y ^ 4 / n ≤ 1 := by
    rw [div_le_one hn0]
    refine le_trans ?_ hCn
    gcongr
    · linarith
    · norm_num
  have hWn2 : W ≤ n := by omega
  refine ⟨hd1, by positivity, hCn1, α, m', D, Nat.clog D m', m, h, zm, ?_, hm0⟩
  exact
    { hn := hn8
      hd := by omega
      hα := hα1
      hak := hak
      ha := ha0
      hw := by rw [← hW]; exact hWn
      hq := by
        rw [Nat.one_le_floor_iff]
        linarith
      m_mono := hmm
      m_pos := hmp
      m_big := fun j hj => by rw [← hy4]; exact (hcore j hj).2.2.2.1
      hdh := fun j hj => (hcore j hj).1
      hdh' := fun j hj => (hcore j hj).2.1
      hh := fun j hj => (hcore j hj).2.2.1
      hzm := fun j hj => (hcore j hj).2.2.2.2.2.2.1
      hmz := fun j hj => (hcore j hj).2.2.2.2.2.1
      zm_big := fun j hj => by rw [← hy4]; exact (hcore j hj).2.2.2.2.1
      q_m := fun j hj => by
        have h1 := (hcore j hj).2.2.2.1
        have h2 : (2 : ℝ) * ⌊y ^ 4⌋₊ ≤ m j := by linarith
        exact_mod_cast h2
      q_zm := fun j hj => by
        have h1 := (hcore j hj).2.2.2.2.2.2.2.2.1
        have h2 : (1000 : ℝ) * (⌊y ^ 4⌋₊ + 1) ≤ zm j := by linarith
        exact_mod_cast h2
      join := fun j hj => (hcore j hj).2.2.2.2.2.2.2.2.2.1
      R_zm := fun j hj => (hcore j hj).2.2.2.2.2.2.2.1
      boost := fun j hj => (hcore j hj).2.2.2.2.2.2.2.2.2.2
      m'0 := hm'2
      m'n := hm'n
      m'm := by exact_mod_cast t3
      m'big := by rw [← hy4]; exact t1
      D1 := by rw [← hy']; exact hD1
      DH := g1
      DH' := g2
      Hk := hHk
      hf := by rw [← hW]; exact_mod_cast t4
      join' := t5
      hR' := by
        rw [← hW]
        calc n ≤ 2000 * b * W := hnW
          _ = _ := by ring
      boost' := by
        rw [← hW]
        push_cast
        exact t6
      expF := fun x hx hxn => by
        rw [← hy4]
        have h1 : (n : ℝ) ≤ 2 * x := by exact_mod_cast hx
        have h3 := t7 x h1
        exact ⟨by exact_mod_cast h3, lev_expF hb' hy1 hCy hbC hn0 hP hl1 hl2 h1
          (by exact_mod_cast hxn)⟩
      expA := fun x hx hxW => by
        rw [← hW] at hx hxW
        have h3 := (hcore α le_rfl).2.2.2.2.2.1
        have h4 := (hcore α le_rfl).2.2.2.2.2.2.1
        rw [← hW] at h4
        rw [← hy4]
        exact ⟨lev_expA h3 h4 (by omega) hx hd1, lev_expA' hb' hy1 hCy hbC hn0 hP hd1' hdy
          (by exact_mod_cast hx) hnW' (by exact_mod_cast hxW.trans hWn2)⟩ }
end LevelsIPart

/-! ### Embedding above a base structure -/

section LevelsPart
open Finset Filter unitInterval

/-- Given a base structure on few vertices whose zone `W₀` is large enough for links of length
`k / 1000`, random edges complete every tree with enough bare paths of length `k`. -/
private theorem levels_embed (Δ b : ℕ) (hb : 0 < b) : ∃ K : ℕ, 0 < K ∧ ∀ C : ℕ, K ≤ C → ∀ᶠ n
    : ℕ in atTop,
    ∀ k : ℕ, kLo n ≤ k → k ≤ kHi n + 1 → ∀ (w qn : ℕ) (Gb : SimpleGraph (Fin n))
      (cls : Fin n → Fin n) (W₀ Res M : Finset (Fin n)) (ι : Type) [Fintype ι] [DecidableEq ι]
      (u v : ι → Fin n) (κ : ι → ℕ),
    -- positions
    Disjoint W₀ Res → Disjoint W₀ M → Disjoint Res M → Function.Injective (Sum.elim u v) →
    (∀ i, u i ∉ W₀ ∧ u i ∉ Res ∧ u i ∉ M) → (∀ i, v i ∉ W₀ ∧ v i ∉ Res ∧ v i ∉ M) →
    -- sizes
    K * dOf Δ n k ^ 2 * n ≤ C * Real.log n * W₀.card →
    K * (W₀.card + Res.card + M.card + 2 * Fintype.card ι) ≤ n →
    8 * b * k * Fintype.card ι ≤ n → (∀ i, 2 * κ i ≤ k) →
    -- classes
    (∀ x ∈ W₀, ((W₀.filter fun y => cls y = cls x).card : ℝ) ≤ Real.log n) →
    (∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y) →
    -- leaves
    (M = ∅ ∨ K * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) →
    -- counts
    (∀ τ, w ≤ τ → τ ≤ Δ * w → ∃ z₀, z₀ + Res.card = τ + M.card + ∑ i, κ i ∧
      W₀.card ≤ 100 * (Δ + 1) * z₀ ∧ 2 * z₀ ≤ W₀.card) →
    BaseOK Δ w (W₀.card / (K * dOf Δ n k)) Gb cls W₀ Res M u v κ →
    Fail (logEdgeProb C n) {G | Gb ⊔ G ∈ GoodT n Δ b k w qn} ≤ 1 / n := by
  obtain ⟨K₁, hK₁, hprob⟩ := lev_prob Δ
  obtain ⟨K₂, hK₂, hK₂', hK₂b, hnum⟩ := lev_numbers Δ b hb
  refine ⟨K₁ + K₂, by omega, fun C hC => ?_⟩
  filter_upwards [hprob, hnum C (by omega)] with n hprob hnum
  intro k hk1 hk2 w qn Gb cls W₀ Res M ι _ _ u v κ hWR hWM hRM huv hu hv hs1 hs2 hιc hκ hcl1 hcl2
    hMq hcounts hbase
  have hK12 : ((K₂ : ℕ) : ℝ) ≤ ((K₁ + K₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
  obtain ⟨hd0, hp0, hp1, α, m', D, H, m, h, zm, hN, hm0⟩ := hnum k hk1 hk2 W₀.card
    (le_trans (by gcongr) hs1) (by
      refine le_trans ?_ hs2
      exact Nat.mul_le_mul (Nat.le_add_left _ _) (by omega))
  have hn8 := hN.hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the edge probabilities
  have hp : ((logEdgeProb C n : I) : ℝ) = C * Real.log n / n := by
    rw [logEdgeProb, Set.projIcc_of_mem _ ⟨hp0, hp1⟩]
  have hP3 : C * Real.log n / (3 * n) = C * Real.log n / n / 3 := by
    rw [mul_comm (3 : ℝ), div_div]
  have hPmem : C * Real.log n / (3 * n) ∈ I := by
    rw [hP3]
    exact ⟨by positivity, by linarith⟩
  have hP2mem : 2 * (C * Real.log n / (3 * n)) ∈ I := by
    rw [hP3]
    exact ⟨by positivity, by linarith⟩
  -- the colouring
  set B₀ := Res ∪ M ∪ (univ.image u ∪ univ.image v) with hB₀
  have hWB : Disjoint W₀ B₀ := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.1 hx' with hx' | hx'
    · rcases mem_union.1 hx' with hx' | hx'
      exacts [disjoint_left.1 hWR hx hx', disjoint_left.1 hWM hx hx']
    · rcases mem_union.1 hx' with hx' | hx' <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hx'
      exacts [(hu i).1 hx, (hv i).1 hx]
  have hBc : B₀.card ≤ Res.card + M.card + 2 * Fintype.card ι := by
    have h1 := card_union_le (Res ∪ M) (univ.image u ∪ univ.image v)
    have h2 := card_union_le Res M
    have h3 := card_union_le (univ.image u) (univ.image v)
    have h4 : (univ.image u).card ≤ Fintype.card ι := card_image_le
    have h5 : (univ.image v).card ≤ Fintype.card ι := card_image_le
    rw [hB₀]
    omega
  have hsum : ∑ i ∈ range (2 * α + 1), 10 ^ ((i + 1) / 2) * W₀.card ≤
      3 * (10 ^ α * W₀.card) := by
    rw [← sum_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (lev_geom α)
  have hw := LevNum.w_le (P := ⟨_, hPmem⟩) hN hb
  have hbase100 : 100 * (W₀.card + B₀.card) ≤ n :=
    (Nat.mul_le_mul (by nlinarith) (by omega)).trans hs2
  obtain ⟨c, c1, c2, c3, c4⟩ := lev_color W₀ B₀ hWB (fun i => 10 ^ ((i + 1) / 2) * W₀.card)
    (2 * α + 1) (by omega)
  have hW : ∀ j ≤ α, (levCol c (2 * j + 1)).card = 10 ^ j * W₀.card := by
    intro j hj
    cases j with
    | zero => rw [show 2 * 0 + 1 = 1 by norm_num, c1, pow_zero, one_mul]
    | succ j =>
      have h1 := c3 (2 * j + 1) (by omega)
      rwa [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
        show (2 * j + 1 + 1) / 2 = j + 1 by omega] at h1
  have hE : ∀ j ≤ α, (levCol c (2 * j + 2)).card = 10 ^ j * W₀.card := by
    intro j hj
    have h1 := c3 (2 * j) (by omega)
    rwa [show (2 * j + 1) / 2 = j by omega] at h1
  refine hprob b k (dOf Δ n k) α W₀.card w (W₀.card / ((K₁ + K₂) * dOf Δ n k)) m' D H qn _ _ _ cls
    Gb m h zm c ⟨_, hPmem⟩ ⟨_, hP2mem⟩ (logEdgeProb C n) W₀ Res M ι u v κ hN hb rfl ?_ c1 hW hE ?_
    ?_ ?_ ?_ huv hRM ?_ hκ ?_ hcl2 hcounts hbase ?_ hιc ?_
  · rw [hp]
    change 3 * (C * Real.log n / (3 * n)) ≤ _
    rw [hP3]
    apply le_of_eq
    ring
  · have h1 : (univ.filter fun x => 2 * α + 1 + 2 ≤ c x) =
        univ.filter fun x => 2 * α + 3 ≤ c x := rfl
    rw [h1] at c4
    omega
  · exact fun x hx => c2 x (by rw [hB₀]; exact mem_union_left _ (mem_union_left _ hx))
  · exact fun x hx => c2 x (by rw [hB₀]; exact mem_union_left _ (mem_union_right _ hx))
  · intro i
    rw [hB₀] at c2
    exact ⟨c2 _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))),
      c2 _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))⟩
  · exact fun i => ⟨(hu i).2.1, (hu i).2.2, (hv i).2.1, (hv i).2.2⟩
  · exact fun x hx => Nat.le_floor (hcl1 x hx)
  · rw [hm0]
    refine (Nat.div_le_div_left (Nat.mul_le_mul_right _ ?_) ?_).trans (Nat.le_succ _)
    · omega
    · positivity
  · rcases hMq with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨(Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans h1, h2⟩
end LevelsPart

/-! ### Bare paths of length at most of order `log n` -/

section CaseBPart
open Finset Filter unitInterval

/-- The constants of Case B. -/
private lemma cab_B_const (A S P T : ℝ) (hA : 1 ≤ A) (hS : 1 ≤ S) (hP : 1 ≤ P) : ∃ K₂ K₃ : ℝ,
    2 ≤ K₃ ∧ K₃ * S ≤ K₂ ∧ 1 ≤ K₂ ∧ 4 * (A * Real.log (3 * (2 * K₂ * A + P))) + T ≤ K₃ := by
  have hAS : 0 < 8 * A * S := by positivity
  have h1 := Real.isLittleO_log_id_atTop.def (inv_pos.2 hAS)
  obtain ⟨K₂, h1, h2, h3⟩ := (h1.and ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop
    (2 * S * (4 * (A * Real.log (3 * (2 * A + P))) + |T| + 2))))).exists
  refine ⟨K₂, 4 * (A * Real.log (3 * (2 * K₂ * A + P))) + |T| + 2, ?_, ?_, h2, ?_⟩
  · have h4 : 0 ≤ Real.log (3 * (2 * K₂ * A + P)) := Real.log_nonneg (by nlinarith)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ A) h4
    linarith [abs_nonneg T]
  · have h4 : Real.log (3 * (2 * K₂ * A + P)) ≤ Real.log (3 * (2 * A + P)) + Real.log K₂ := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith
    rw [Real.norm_of_nonneg (Real.log_nonneg h2), id, Real.norm_of_nonneg (by linarith)] at h1
    have h5 : 4 * A * S * Real.log K₂ ≤ K₂ / 2 := by
      calc 4 * A * S * Real.log K₂ ≤ 4 * A * S * ((8 * A * S)⁻¹ * K₂) := by gcongr
        _ = K₂ / 2 := by field_simp; norm_num
    calc _ ≤ (4 * (A * (Real.log (3 * (2 * A + P)) + Real.log K₂)) + |T| + 2) * S := by gcongr
      _ = S * (4 * (A * Real.log (3 * (2 * A + P))) + |T| + 2) + 4 * A * S * Real.log K₂ := by
        ring
      _ ≤ K₂ := by linarith
  · linarith [le_abs_self T]

/-- The sizes in Case B: consequences of the choice of `w₀` and `m`. -/
private lemma cab_B_sizes {N u d K K₁ K₂ K₃ m w₀ x : ℝ} (hu : 1 ≤ u) (hd : 40 ≤ d)
    (hdN : 40000 * u ≤ d * N)
    (hN : 0 < N) (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₃ : 2 ≤ K₃) (hK₂ : K₃ * (K + K₁ + 13) ≤ K₂)
    (hm1 : K₃ * u ≤ m) (hm2 : m ≤ 2 * (K₃ * u)) (hw1 : K₂ * d ^ 2 * N ≤ w₀) (hx : w₀ ≤ x + 2 * m) :
    1 ≤ m ∧ 20000 * (K * d * m) ≤ w₀ ∧ 20000 * ((K₁ + 13) * m) ≤ w₀ ∧ w₀ ≤ 2 * x ∧
      K * d ^ 2 * N ≤ x := by
  have hd0 : 0 < d := by linarith
  have hu0 : 0 < u := by linarith
  have hK₃0 : 0 < K₃ := by linarith
  have h0 : 1 ≤ K₃ * u := by nlinarith
  have hm0 : 0 < m := by linarith
  have h1 : 20000 * m ≤ K₃ * (d * N) := by
    calc 20000 * m ≤ 20000 * (2 * (K₃ * u)) := by gcongr
      _ = K₃ * (40000 * u) := by ring
      _ ≤ _ := by gcongr
  have h2 : 20000 * (K * d * m) ≤ (K₃ * K) * d ^ 2 * N := by
    calc 20000 * (K * d * m) = K * d * (20000 * m) := by ring
      _ ≤ K * d * (K₃ * (d * N)) := by gcongr
      _ = _ := by ring
  have h3 : 20000 * ((K₁ + 13) * m) ≤ (K₃ * (K₁ + 13)) * d ^ 2 * N := by
    calc 20000 * ((K₁ + 13) * m) = (K₁ + 13) * 1 * (20000 * m) := by ring
      _ ≤ (K₁ + 13) * d * (K₃ * (d * N)) := by gcongr; linarith
      _ = _ := by ring
  have e1 : (K₃ * K) * d ^ 2 * N ≤ K₂ * d ^ 2 * N := by
    gcongr
    have := mul_pos hK₃0 (by linarith : 0 < K₁ + 13)
    linarith
  have e2 : (K₃ * (K₁ + 13)) * d ^ 2 * N ≤ K₂ * d ^ 2 * N := by
    gcongr
    have := mul_pos hK₃0 (by linarith : 0 < K)
    linarith
  have h4 : 20000 * (13 * m) ≤ 20000 * ((K₁ + 13) * m) := by gcongr; linarith
  have h5 : w₀ ≤ 2 * x := by linarith
  refine ⟨by linarith, by linarith, by linarith, h5, ?_⟩
  have h6 : 2 * (K * d ^ 2 * N) ≤ K₃ * (K * d ^ 2 * N) := by gcongr
  have h7 : K₃ * (K * d ^ 2 * N) = (K₃ * K) * d ^ 2 * N := by ring
  linarith

/-- The condition of `rf_joined` in Case B. -/
private lemma cab_B_joined {x N u d A E Δ' K₂ K₃ P m w₀ : ℝ} (hx : u = x * N) (hAx : 1 ≤ A * x)
    (hA : 1 ≤ A) (hN : 0 < N) (hu : 0 < u) (hΔ : 1 ≤ Δ') (hE : E = Real.exp (1000 * x))
    (hd1 : 1 ≤ d) (hd : d ≤ 11 * Δ' * E) (hK₂ : 1 ≤ K₂) (hP : 1 ≤ P) (hK₃1 : 1 ≤ K₃)
    (hK₃ : 4 * (A * Real.log (3 * (2 * K₂ * A + P))) +
      (A * (8 * Real.log (11 * Δ') + 4) + 8000) ≤ K₃)
    (hm1 : K₃ * u ≤ m) (hw : w₀ ≤ 2 * (K₂ * d ^ 2 * N)) (hw0 : 0 ≤ w₀) :
    4 * Real.log (Real.exp 1 * (w₀ + P * m) / m) + 4 ≤ 1 / N * m := by
  have hx0 : 0 < x := by
    by_contra h
    have : x * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hN.le
    linarith
  have hK₃0 : 0 < K₃ := by linarith
  have hum : u ≤ m := by
    refine le_trans ?_ hm1
    nlinarith
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := by linarith
  have hNu : N ≤ A * u := by
    calc N = 1 * N := by ring
      _ ≤ A * x * N := by gcongr
      _ = A * u := by rw [hx]; ring
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have h1 : Real.exp 1 * (w₀ + P * m) / m ≤ 3 * (2 * K₂ * A + P) * d ^ 2 := by
    rw [div_le_iff₀ hm0]
    have h2 : w₀ ≤ 2 * K₂ * A * d ^ 2 * m := by
      calc w₀ ≤ 2 * (K₂ * d ^ 2 * N) := hw
        _ ≤ 2 * (K₂ * d ^ 2 * (A * m)) := by
          gcongr
          exact hNu.trans (by gcongr)
        _ = _ := by ring
    have h3 : P * m ≤ P * d ^ 2 * m := by
      calc P * m = P * 1 ^ 2 * m := by ring
        _ ≤ _ := by gcongr
    calc Real.exp 1 * (w₀ + P * m) ≤ 3 * (w₀ + P * m) := by
          gcongr
          exact Real.exp_one_lt_three.le
      _ ≤ 3 * (2 * K₂ * A * d ^ 2 * m + P * d ^ 2 * m) := by gcongr
      _ = _ := by ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
  have h3 : Real.log d ≤ Real.log (11 * Δ') + 1000 * x := by
    refine (Real.log_le_log hd0 hd).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) hE0.ne', hE, Real.log_exp]
  have h4 : K₃ * x ≤ 1 / N * m := by
    calc K₃ * x = 1 / N * (K₃ * u) := by rw [hx]; field_simp
      _ ≤ _ := by gcongr
  have h5 : 0 ≤ Real.log (3 * (2 * K₂ * A + P)) := Real.log_nonneg (by nlinarith)
  have h6 : 0 ≤ Real.log (11 * Δ') := Real.log_nonneg (by linarith)
  set l₁ := Real.log (3 * (2 * K₂ * A + P))
  set l₂ := Real.log (11 * Δ')
  have h7 : 4 * l₁ + 8 * l₂ + 4 ≤ (4 * l₁ + 8 * l₂ + 4) * (A * x) := by
    calc 4 * l₁ + 8 * l₂ + 4 = (4 * l₁ + 8 * l₂ + 4) * 1 := by ring
      _ ≤ _ := by gcongr
  have h8 : (4 * (A * l₁) + (A * (8 * l₂ + 4) + 8000)) * x ≤ K₃ * x := by gcongr
  push_cast at h2
  have h9 : (4 * (A * l₁) + (A * (8 * l₂ + 4) + 8000)) * x =
    (4 * l₁ + 8 * l₂ + 4) * (A * x) + 8000 * x := by ring
  linarith

private lemma cab_ceil {y : ℝ} (hy : 1 ≤ y) : ∃ m : ℕ, y ≤ m ∧ (m : ℝ) ≤ 2 * y :=
  ⟨⌈y⌉₊, Nat.le_ceil _, by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)).le
    linarith⟩

/-- Bounds for the branching number. -/
private lemma cab_B_d (Δ : ℕ) {n k : ℕ} {L x E : ℝ} (hL : L = Real.log n) (hx : x = L / k)
    (hx0 : 0 ≤ x)
    (hE : E = Real.exp (1000 * x)) :
    40 ≤ (dOf Δ n k : ℝ) ∧ 40000 * x ≤ dOf Δ n k ∧ (dOf Δ n k : ℝ) ≤ 11 * (Δ + 4 : ℝ) * E := by
  have h1 : 1000 * Real.log n / k = 1000 * x := by rw [hx, hL]; ring
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hE1 : 1000 * x + 1 ≤ E := hE ▸ Real.add_one_le_exp _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have h2 : 10 * (Δ + 4) * E ≤ dOf Δ n k := by
    rw [dOf, h1, ← hE]
    exact Nat.le_ceil _
  have h3 : (dOf Δ n k : ℝ) ≤ 10 * (Δ + 4) * E + 1 := by
    rw [dOf, h1, ← hE]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : 0 ≤ Δ * E := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The asymptotic facts used in Case B. -/
private lemma cab_B_ev (Y : ℝ) (hY : 1 ≤ Y) : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) ∧
    Y ≤ Real.log n ∧ Y * Real.log n ^ 2 ≤ n ∧ ∀ k : ℕ, kLo n ≤ k → 0 < k ∧
      Y * Real.exp (1000 * (Real.log n / k)) ^ 2 ≤ Real.log n := by
  filter_upwards [cab_A_ev (2 * Y), cab_tendsto_logn.eventually_ge_atTop (2 * Y)]
    with n ⟨_, _, h1, _, h2⟩ h3
  set L := Real.log n
  set ℓ := Real.log L with hℓ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨by linarith, by linarith, ?_, fun k hk => ?_⟩
  · refine le_trans ?_ h2
    have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    calc Y * L ^ 2 ≤ Y * L ^ 4 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have h4 : 10 ^ 4 * L / ℓ ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
    have h5 : 0 < 10 ^ 4 * L / ℓ := by positivity
    have hk0 : (0 : ℝ) < k := by linarith
    refine ⟨by exact_mod_cast hk0, ?_⟩
    have h6 : L / k ≤ ℓ / 10 ^ 4 := by
      rw [div_le_iff₀ hℓ0] at h4
      rw [div_le_div_iff₀ hk0 (by norm_num)]
      linarith
    have h7 : Real.exp (1000 * (L / k)) ^ 2 ≤ Real.exp (ℓ / 5) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      push_cast
      linarith
    have h8 : Y ≤ Real.exp (4 * ℓ / 5) := by
      have := Real.add_one_le_exp (4 * ℓ / 5)
      linarith
    calc Y * Real.exp (1000 * (L / k)) ^ 2 ≤ Real.exp (4 * ℓ / 5) * Real.exp (ℓ / 5) := by gcongr
      _ = L := by
        rw [← Real.exp_add, show 4 * ℓ / 5 + ℓ / 5 = ℓ by ring, hℓ, Real.exp_log hL0]

/-- The number `n / (b k)` of bare paths compared with `n / (C k)`. -/
private lemma cab_B_qn {n b k : ℕ} {L A C u y : ℝ} (hb : 0 < b) (hk : 0 < k) (hL : 1 ≤ L)
    (hC : 0 < C)
    (hkA : k ≤ A * L) (hn : 2 * b * A * L ≤ n) (hLb : 2 * b * A ≤ L)
    (hu : u * (C * k) = n) (hy : 2 * b * y ≤ C) :
    y * u ≤ (n / (b * k) : ℕ) ∧ (n : ℝ) ≤ (n / (b * k) : ℕ) * L ^ 3 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbk : (0 : ℝ) < b * k := by positivity
  have h1 : (n : ℝ) < ((n / (b * k) : ℕ) + 1) * (b * k) := by
    have h := Nat.lt_div_mul_add (a := n) (b := b * k) (Nat.mul_pos hb hk)
    have h' : n < (n / (b * k) + 1) * (b * k) := by rw [add_mul, one_mul]; exact h
    exact_mod_cast h'
  set q : ℝ := ((n / (b * k) : ℕ) : ℝ)
  have h2 : 2 * (b * k) ≤ (n : ℝ) := by
    calc 2 * (b * k) ≤ 2 * (b * (A * L)) := by gcongr
      _ = 2 * b * A * L := by ring
      _ ≤ n := hn
  have h3 : (n : ℝ) ≤ 2 * (b * k) * q := by nlinarith
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hu0 : 0 ≤ u := by
    by_contra h
    have : u * (C * k) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · have h4 : (2 * (b * k)) * (y * u) ≤ (2 * (b * k)) * q := by
      calc (2 * (b * k)) * (y * u) = (2 * b * y) * (k * u) := by ring
        _ ≤ C * (k * u) := by gcongr
        _ = n := by rw [← hu]; ring
        _ ≤ _ := h3
    exact le_of_mul_le_mul_left h4 (by positivity)
  · calc (n : ℝ) ≤ 2 * (b * k) * q := h3
      _ ≤ 2 * (b * (A * L)) * q := by gcongr
      _ = (2 * b * A) * L * q := by ring
      _ ≤ L * L * q := by gcongr
      _ ≤ L ^ 2 * L * q := by
        have : L ≤ L ^ 2 := by nlinarith
        gcongr
      _ = _ := by ring

/-- The units `N = n / (C log n)` and `u = n / (C k)`. -/
private lemma cab_B_units {n k : ℕ} {L A C : ℝ} (hk : 0 < k) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hkA : k ≤ A * L) (hn : C * A * L ^ 2 ≤ n) (hA : 1 ≤ A) :
    ∃ N u : ℝ, u = L / k * N ∧ 0 < N ∧ N * (C * L) = n ∧ u * (C * k) = n ∧ L ≤ u ∧
      1 ≤ A * (L / k) ∧ C * L ≤ n ∧ C * L / n = 1 / N := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hCL : C * L ≤ n := by
    refine le_trans ?_ hn
    calc C * L = C * 1 * L := by ring
      _ ≤ C * A * L ^ 2 := by gcongr
  have hCL0 : 0 < C * L := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨n / (C * L), L / k * (n / (C * L)), rfl, by positivity, by field_simp, by field_simp,
    ?_, ?_, hCL, by field_simp⟩
  · have h1 : L * (C * k) ≤ L / k * (n / (C * L)) * (C * k) := by
      calc L * (C * k) ≤ L * (C * (A * L)) := by gcongr
        _ = C * A * L ^ 2 := by ring
        _ ≤ n := hn
        _ = _ := by field_simp
    exact le_of_mul_le_mul_right h1 (by positivity)
  · rw [← mul_div_assoc, le_div_iff₀ hk0]
    linarith

/-- The integer part of the choice of the parameters in Case B. -/
private lemma cab_B_nat {Δ K d m w₀ : ℕ} (hK : 0 < K) (hd : 0 < d) (hm : 1 ≤ m)
    (h1 : 20000 * ((4 * Δ + 39 + 13) * m) ≤ w₀) (h2 : 20000 * (K * d * m) ≤ w₀) :
    w₀ / (16 * (Δ + 1)) ≤ w₀ ∧ ∀ y : ℕ, w₀ ≤ 2 * y → y ≤ w₀ → m + 1 ≤ y / (K * d) ∧
      y ≤ 100 * (Δ + 1) * (w₀ / (16 * (Δ + 1))) ∧
      2 * (Δ * (w₀ / (16 * (Δ + 1))) + (4 * Δ + 39) * m) ≤ y := by
  have hw3 : (w₀ / (16 * (Δ + 1))) * (16 * (Δ + 1)) ≤ w₀ := Nat.div_mul_le_self _ _
  have hw4 : w₀ < (w₀ / (16 * (Δ + 1)) + 1) * (16 * (Δ + 1)) := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add (by omega)
  refine ⟨Nat.div_le_self _ _, fun y h5 h6 => ⟨?_, ?_, ?_⟩⟩
  · rw [Nat.le_div_iff_mul_le (Nat.mul_pos hK hd)]
    have h6 : (m + 1) * (K * d) ≤ (2 * m) * (K * d) := Nat.mul_le_mul_right _ (by omega)
    have h7 : (2 * m) * (K * d) = 2 * (K * d * m) := by ring
    omega
  · generalize w₀ / (16 * (Δ + 1)) = w at hw3 hw4
    have h6 : 1 ≤ w := by
      by_contra h0
      have h7 : w = 0 := by omega
      rw [h7] at hw4
      have h8 : (4 * Δ + 39 + 13) * 1 ≤ (4 * Δ + 39 + 13) * m := Nat.mul_le_mul_left _ hm
      omega
    have h7 : (w + 1) * (16 * (Δ + 1)) ≤ (2 * w) * (16 * (Δ + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h8 : (2 * w) * (16 * (Δ + 1)) = 32 * ((Δ + 1) * w) := by ring
    have h9 : 100 * (Δ + 1) * w = 100 * ((Δ + 1) * w) := by ring
    omega
  · generalize w₀ / (16 * (Δ + 1)) = w at hw3 hw4
    have h6 : w * (16 * (Δ + 1)) = 16 * (Δ * w) + 16 * w := by ring
    have h7 : (4 * Δ + 39 + 13) * m = (4 * Δ + 39) * m + 13 * m := by ring
    omega

/-- The set `W₀` is small. -/
private lemma cab_B_small {K b K₂ D d E N Y L C w₀ : ℝ} {n : ℕ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hK₂ : 0 ≤ K₂)
    (hd0 : 0 ≤ d) (hN : 0 ≤ N) (hC : 1 ≤ C) (hL : 0 ≤ L) (hd : d ≤ D * E)
    (hY : 4 * (K + b) * K₂ * D ^ 2 ≤ Y) (hYE : Y * E ^ 2 ≤ L) (hNn : N * (C * L) = n)
    (hw : w₀ ≤ 2 * (K₂ * d ^ 2 * N)) : 2 * (K + b) * w₀ ≤ n := by
  rw [← hNn]
  calc 2 * (K + b) * w₀ ≤ 2 * (K + b) * (2 * (K₂ * d ^ 2 * N)) := by gcongr
    _ = 4 * (K + b) * (K₂ * d ^ 2 * N) := by ring
    _ ≤ 4 * (K + b) * (K₂ * (D * E) ^ 2 * N) := by gcongr
    _ = N * ((4 * (K + b) * K₂ * D ^ 2) * E ^ 2) := by ring
    _ ≤ N * (Y * E ^ 2) := by gcongr
    _ ≤ N * (1 * L) := by rw [one_mul]; gcongr
    _ ≤ N * (C * L) := by gcongr

/-- The choice of the parameters in Case B, for one `n`. -/
private lemma cab_B_num' {Δ b K n k C : ℕ} {A K₂ K₃ Y : ℝ} (hb : 0 < b) (hK : 0 < K) (hk0 : 0 < k)
    (hA1 : 1 ≤ A) (hK₃ : 2 ≤ K₃) (hK₂1 : 1 ≤ K₂)
    (hK₂ : K₃ * (K + (4 * Δ + 39) + 13) ≤ K₂)
    (hK₃' : 4 * (A * Real.log (3 * (2 * K₂ * A + (4 * Δ + 52)))) +
      (A * (8 * Real.log (11 * (Δ + 4)) + 4) + 8000) ≤ K₃)
    (hC1 : (1 : ℝ) ≤ C) (hC2 : 2 * b * (2 * K * (4 * Δ + 39) * K₃) ≤ (C : ℝ))
    (hY1 : C * A ≤ Y) (hY2 : 2 * b * A ≤ Y)
    (hY3 : 4 * (K + b) * K₂ * (11 * (Δ + 4 : ℝ)) ^ 2 ≤ Y)
    (hL1 : 1 ≤ Real.log n) (hYL : Y ≤ Real.log n) (hYn : Y * Real.log n ^ 2 ≤ n)
    (hE : Y * Real.exp (1000 * (Real.log n / k)) ^ 2 ≤ Real.log n)
    (hkA : k ≤ A * Real.log n) :
    ∃ w₀ m w : ℕ, 1 ≤ Real.log n ∧ 2 ≤ m ∧ Real.log n ≤ m ∧ (C : ℝ) * Real.log n ≤ n ∧
      4 * Real.log (Real.exp 1 * (w₀ + (4 * Δ + 52) * m : ℕ) / m) + 4 ≤
        ((logEdgeProb C n : I) : ℝ) * m ∧
      K * (w₀ + (4 * Δ + 52) * m) ≤ n ∧ b * w ≤ n ∧
      K * ((4 * Δ + 39) * m) ≤ n / (b * k) ∧ (n : ℝ) ≤ (n / (b * k) : ℕ) * Real.log n ^ 3 ∧
      ∀ x : ℕ, w₀ ≤ x + 2 * m → x ≤ w₀ → (K * dOf Δ n k ^ 2 * n ≤ C * Real.log n * x) ∧
        m + 1 ≤ x / (K * dOf Δ n k) ∧ x ≤ 100 * (Δ + 1) * w ∧
        2 * (Δ * w + (4 * Δ + 39) * m) ≤ x := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK₁1 : (1 : ℝ) ≤ 4 * Δ + 39 := by linarith
  set L := Real.log n with hL
  have hL0 : 0 < L := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  have hCAL : C * A * L ^ 2 ≤ n := le_trans (by gcongr) hYn
  have hbAL : 2 * b * A * L ≤ n := by
    refine le_trans ?_ hYn
    have hLL : L ≤ L ^ 2 := by nlinarith
    calc 2 * b * A * L ≤ Y * L := by gcongr
      _ ≤ _ := by gcongr; exact le_trans (by positivity) hY1
  have hx0 : 0 < L / k := by positivity
  obtain ⟨hd40, hdx, hdE⟩ := cab_B_d Δ hL rfl hx0.le rfl
  obtain ⟨N, u, hu, hN0, hNn, hun, huL, hAx, hCL, hCN⟩ :=
    cab_B_units hk0 hL1 hC1 hkA hCAL hA1
  have hE0 := Real.exp_pos (1000 * (L / k))
  generalize hEE : Real.exp (1000 * (L / k)) = E at hE hdE hE0
  generalize hxx : L / k = x at hu hAx hdx hEE hx0
  set d := dOf Δ n k
  have hdN : 40000 * u ≤ d * N := by
    calc 40000 * u = 40000 * x * N := by rw [hu]; ring
      _ ≤ _ := by gcongr
  have hu1 : 1 ≤ u := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hKu : 2 * L ≤ K₃ * u := by gcongr
  obtain ⟨m, hm1, hm2⟩ := cab_ceil (y := K₃ * u) (by linarith)
  have hNA : 1 ≤ K₂ * d ^ 2 * N := by
    have h1 : 1 ≤ d * N := by linarith
    have h2 : 1 * 1 * 1 ≤ K₂ * d * (d * N) := by gcongr; linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := h2
      _ = _ := by ring
  obtain ⟨w₀, hw1, hw2⟩ := cab_ceil hNA
  have hw0 : (0 : ℝ) ≤ w₀ := Nat.cast_nonneg _
  have hsz := fun (y : ℕ) (hy : (w₀ : ℝ) ≤ y + 2 * m) =>
    cab_B_sizes hu1 hd40 hdN hN0 hK1 hK₁1 hK₃ hK₂ hm1 hm2 hw1 hy
  obtain ⟨hm0, hs1, hs2, -, -⟩ := hsz w₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hKw := cab_B_small (by linarith) (by linarith) (by linarith) hd0.le hN0.le hC1
    hL0.le hdE hY3 hE hNn hw2
  have hKw' : 0 ≤ (K : ℝ) * w₀ := by positivity
  have hbw' : 0 ≤ (b : ℝ) * w₀ := by positivity
  have hqn := cab_B_qn hb hk0 hL1 hC0 hkA hbAL (hY2.trans hYL) hun hC2
  obtain ⟨hw3, hnat⟩ := cab_B_nat (Δ := Δ) hK (by exact_mod_cast hd0 : 0 < d)
    (by exact_mod_cast hm0) (by exact_mod_cast hs2) (by exact_mod_cast hs1)
  refine ⟨w₀, m, w₀ / (16 * (Δ + 1)), hL1, ?_, by linarith, hCL, ?_, ?_, ?_, ?_, hqn.2,
    fun y hy1 hy2 => ?_⟩
  · have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  · rw [cab_lep hC0.le hCL, hCN]
    have h1 := cab_B_joined (Δ' := Δ + 4) (P := 4 * Δ + 52) (w₀ := w₀) hu hAx hA1 hN0
      (by linarith) (by linarith) hEE.symm (by linarith) hdE hK₂1 (by linarith) (by linarith)
      hK₃' hm1 hw2 hw0
    push_cast
    exact h1
  · have h1 : ((K * (w₀ + (4 * Δ + 52) * m) : ℕ) : ℝ) ≤ n := by
      push_cast
      have h2 : (4 * (Δ : ℝ) + 52) * m ≤ w₀ := by linarith
      calc (K : ℝ) * (w₀ + (4 * Δ + 52) * m) ≤ K * (w₀ + w₀) := by gcongr
        _ ≤ n := by linarith
    exact_mod_cast h1
  · have h1 : ((b * (w₀ / (16 * (Δ + 1))) : ℕ) : ℝ) ≤ (b * w₀ : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left b hw3
    have h2 : ((b * w₀ : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast h1.trans h2
  · have h1 : ((K * ((4 * Δ + 39) * m) : ℕ) : ℝ) ≤ (n / (b * k) : ℕ) := by
      refine le_trans ?_ hqn.1
      push_cast
      calc (K : ℝ) * ((4 * Δ + 39) * m) ≤ K * ((4 * Δ + 39) * (2 * (K₃ * u))) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1
  · obtain ⟨-, -, -, h1, h2⟩ := hsz y (by exact_mod_cast hy1)
    refine ⟨?_, hnat y (by exact_mod_cast h1) hy2⟩
    calc (K : ℝ) * d ^ 2 * n = (K * d ^ 2 * N) * (C * L) := by rw [← hNn]; ring
      _ ≤ y * (C * L) := by gcongr
      _ = _ := by ring

/-- The choice of the parameters in Case B. -/
private lemma cab_B_num (Δ b K L₁ : ℕ) (hb : 0 < b) (hK : 0 < K) : ∃ K₀ : ℕ,
    ∀ C : ℕ, K₀ ≤ C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, kLo n ≤ k → (k : ℝ) ≤ L₁ * Real.log n →
    ∃ w₀ m w : ℕ, 1 ≤ Real.log n ∧ 2 ≤ m ∧ Real.log n ≤ m ∧ (C : ℝ) * Real.log n ≤ n ∧
      4 * Real.log (Real.exp 1 * (w₀ + (4 * Δ + 52) * m : ℕ) / m) + 4 ≤
        ((logEdgeProb C n : I) : ℝ) * m ∧
      K * (w₀ + (4 * Δ + 52) * m) ≤ n ∧ b * w ≤ n ∧
      K * ((4 * Δ + 39) * m) ≤ n / (b * k) ∧ (n : ℝ) ≤ (n / (b * k) : ℕ) * Real.log n ^ 3 ∧
      ∀ x : ℕ, w₀ ≤ x + 2 * m → x ≤ w₀ → (K * dOf Δ n k ^ 2 * n ≤ C * Real.log n * x) ∧
        m + 1 ≤ x / (K * dOf Δ n k) ∧ x ≤ 100 * (Δ + 1) * w ∧
        2 * (Δ * w + (4 * Δ + 39) * m) ≤ x := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL₁ : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg L₁
  obtain ⟨K₂, K₃, hK₃, hK₂, hK₂1, hK₃'⟩ := cab_B_const (L₁ + 1) (K + (4 * Δ + 39) + 13)
    (4 * Δ + 52) ((L₁ + 1) * (8 * Real.log (11 * (Δ + 4)) + 4) + 8000) (by linarith)
    (by linarith) (by linarith)
  refine ⟨⌈2 * b * (2 * K * (4 * Δ + 39) * K₃)⌉₊ + 1, fun C hC => ?_⟩
  have hC' : 2 * b * (2 * K * (4 * Δ + 39) * K₃) + 1 ≤ C :=
    (add_le_add_left (Nat.le_ceil _) 1).trans (by exact_mod_cast hC)
  have h0 : 0 ≤ 2 * b * (2 * K * (4 * Δ + 39) * K₃) := by positivity
  have hY1 : 0 ≤ (C : ℝ) * (L₁ + 1) := by positivity
  have hY2 : 0 ≤ 2 * (b : ℝ) * (L₁ + 1) := by positivity
  have hY3 : 0 ≤ 4 * (K + b) * K₂ * (11 * (Δ + 4 : ℝ)) ^ 2 := by positivity
  filter_upwards [cab_B_ev (1 + C * (L₁ + 1) + 2 * b * (L₁ + 1) +
    4 * (K + b) * K₂ * (11 * (Δ + 4)) ^ 2) (by linarith)] with n ⟨hℓ, hYL, hYn, hE⟩ k hk hkL
  obtain ⟨hk0, hE⟩ := hE k hk
  exact cab_B_num' hb hK hk0 (by linarith) hK₃ hK₂1 hK₂ hK₃' (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hYL hYn hE
    (hkL.trans (by gcongr; linarith))

/-- The base structure of Case B: sets `W`, `L`, `M` in which small sets expand. -/
private lemma cab_B_base {n Δ w m m₀ : ℕ} {G₁ : SimpleGraph (Fin n)} {W L M : Finset (Fin n)}
    (hm : 0 < m) (hm₀ : m + 1 ≤ m₀) (hJ : JoinedOn G₁ (W ∪ L ∪ M) m) (hWL : Disjoint W L)
    (hWM : Disjoint W M) (hLM : Disjoint L M)
    (hM : ∀ U ⊆ W ∪ L, U.card ≤ 2 * m → U.card ≤ (nbIn G₁ U M).card)
    (hL : ∀ U ⊆ M, U.card ≤ 2 * m → U.card ≤ (nbIn G₁ U L).card)
    (hc : L.card + (2 * (Δ + 4) + 4) * (m + 1) ≤ M.card) :
    BaseOK Δ w m₀ G₁ id W L M (ι := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 := by
  intro G hG s hsW hsL hsM _ Z hZW _ hZ T _ _ t par dep D3 hT _ _ hcard
  have hcov : cov (Fin.elim0 : Fin 0 → List (Fin n)) = ∅ := by simp [cov]
  refine ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun i => i.elim0, by rw [hcov]; exact empty_subset _, ?_⟩
  rw [hcov, sdiff_empty]
  have hJ' : JoinedOn G (insert s (Z ∪ L ∪ M)) (m + 1) := by
    intro X hX Y hY h1 h2 h3
    have hsub : ∀ X ⊆ insert s (Z ∪ L ∪ M), X.erase s ⊆ W ∪ L ∪ M := fun X hX =>
      (subset_insert_iff.1 hX).trans
        (union_subset_union (union_subset_union hZW le_rfl) le_rfl)
    obtain ⟨x, hx, y, hy, hxy⟩ := hJ (X.erase s) (hsub X hX) (Y.erase s) (hsub Y hY)
      (by have := pred_card_le_card_erase (s := X) (a := s); omega)
      (by have := pred_card_le_card_erase (s := Y) (a := s); omega)
      (h3.mono (erase_subset _ _) (erase_subset _ _))
    exact ⟨x, erase_subset _ _ hx, y, erase_subset _ _ hy, hG hxy⟩
  exact finish3 hJ' (by omega) (hWL.mono_left hZW) (hWM.mono_left hZW) hLM
    (fun h => hsW (hZW h)) hsL hsM (fun U hU hUc => hZ U hU (by omega))
    (fun U hU hUc => (hM U (hU.trans (union_subset_union hZW le_rfl)) (by omega)).trans
      (card_le_card (nbIn_mono hG le_rfl le_rfl)))
    (fun U hU hUc => (hL U hU (by omega)).trans (card_le_card (nbIn_mono hG le_rfl le_rfl)))
    hT (by simpa using hcard) hc

/-- Case B: bare paths of length at most `L₁ log n`. -/
private theorem case_B (Δ b L₁ : ℕ) (hb : 0 < b) : ∃ K : ℕ, ∀ C : ℕ, K ≤ C → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, kLo n ≤ k → k ≤ kHi n + 1 → (k : ℝ) ≤ L₁ * Real.log n →
    ∃ w, b * w ≤ n ∧ Fail (logEdgeProb C n) (GoodT n Δ b k w (n / (b * k))) ≤ 10 / n := by
  obtain ⟨K, hK, hlev⟩ := levels_embed Δ b hb
  obtain ⟨K₀, hK₀⟩ := cab_B_num Δ b K L₁ hb hK
  refine ⟨2 * (K₀ + K), fun C hC => ?_⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = C / 2 := ⟨_, rfl⟩
  filter_upwards [hlev C' (by omega), hK₀ C' (by omega), cab_A_ev (C + 1), eventually_gt_atTop 0]
    with n hlev hnum ⟨_, _, _, _, hCn⟩ hn0 k hk hk' hkL
  obtain ⟨w₀, m, w, hL1, hm2, hmL, hCL', hJ, hKn, hbw, hKq, hqn, hx⟩ := hnum k hk hkL
  refine ⟨w, hbw, ?_⟩
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsum : w₀ + (4 * Δ + 39) * m + 13 * m ≤ n := by
    have h1 : 1 * (w₀ + (4 * Δ + 52) * m) ≤ K * (w₀ + (4 * Δ + 52) * m) :=
      Nat.mul_le_mul_right _ hK
    have h2 : (4 * Δ + 52) * m = (4 * Δ + 39) * m + 13 * m := by ring
    omega
  -- disjoint sets
  obtain ⟨W₀, -, hW₀⟩ := cab_pick (V := Fin n) ∅ w₀ (by rw [hcard, card_empty]; omega)
  obtain ⟨A₁, hA₁', hA₁⟩ := cab_pick W₀ ((4 * Δ + 39) * m) (by rw [hcard, hW₀]; omega)
  obtain ⟨A₂, hA₂', hA₂⟩ := cab_pick (W₀ ∪ A₁) (13 * m) (by
    have := card_union_le W₀ A₁
    rw [hcard]; omega)
  rw [disjoint_union_right] at hA₂'
  set Ω := W₀ ∪ A₁ ∪ A₂ with hΩ
  have hΩc : Ω.card = w₀ + (4 * Δ + 52) * m := by
    rw [hΩ, card_union_of_disjoint (disjoint_union_left.2 ⟨hA₂'.1.symm, hA₂'.2.symm⟩),
      card_union_of_disjoint hA₁'.symm, hW₀, hA₁, hA₂]
    ring
  have h₁ : Fail (logEdgeProb C' n) {G : SimpleGraph (Fin n) | JoinedOn G Ω m} ≤ 1 / n :=
    (cab_joined _ Ω m hm2 (by rw [hΩc]; exact hJ)).trans (cab_exp_neg hn0 hmL)
  have hp : ((logEdgeProb C' n : I) : ℝ) + (logEdgeProb C' n : I) ≤ (logEdgeProb C n : I) := by
    have hCL : (C : ℝ) * Real.log n ≤ n := by
      refine le_trans ?_ hCn
      calc (C : ℝ) * Real.log n = C * Real.log n ^ 1 := by ring
        _ ≤ (C + 1) * Real.log n ^ 4 := by
          have h1 : Real.log n ^ 1 ≤ Real.log n ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
          have h2 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
          exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    rw [cab_lep (Nat.cast_nonneg _) hCL', cab_lep (Nat.cast_nonneg _) hCL, ← add_div]
    have h2 : (C' : ℝ) + C' ≤ C := by
      have : C' + C' ≤ C := by omega
      exact_mod_cast this
    rw [← add_mul]
    gcongr
  have hup : IsUpperSet (GoodT n Δ b k w (n / (b * k))) := by
    intro G G' h hG t par dep D3 β Q lf hS h1 h2 h3
    obtain ⟨ψ, hψ, hadj⟩ := hG t par dep D3 β Q lf hS h1 h2 h3
    exact ⟨ψ, hψ, fun x hx => h (hadj x hx)⟩
  refine (sprinkle hp hup h₁ (δ₂ := 1 / n) (fun G₁ hG₁ => ?_) (by positivity)).trans ?_
  swap
  · rw [← add_div]
    gcongr
    norm_num
  rw [Set.mem_ofPred_eq] at hG₁
  -- the good parts of the sets
  obtain ⟨B, -, hBc, hB⟩ := exists_expanding_fam (e := 2) (by omega) hG₁ ![A₁, A₂] ![1, 1]
    (fun i => by
      fin_cases i
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_right)
    (by
      intro i
      fin_cases i
      · simpa [hA₁] using Nat.mul_le_mul_right m (by omega : 13 ≤ 4 * Δ + 39)
      · simp [hA₂])
  have hWc : w₀ ≤ (W₀ \ B).card + 2 * m := by
    have := le_card_sdiff B W₀
    omega
  have hWc' : (W₀ \ B).card ≤ w₀ := hW₀ ▸ card_le_card sdiff_subset
  have hMc : (4 * Δ + 39) * m ≤ (A₁ \ B).card + 2 * m := by
    have := le_card_sdiff B A₁
    omega
  have hMc' : (A₁ \ B).card ≤ (4 * Δ + 39) * m := hA₁ ▸ card_le_card sdiff_subset
  have hLc : (A₂ \ B).card ≤ 13 * m := hA₂ ▸ card_le_card sdiff_subset
  have hdWL : Disjoint (W₀ \ B) (A₂ \ B) := hA₂'.1.symm.mono sdiff_subset sdiff_subset
  have hdWM : Disjoint (W₀ \ B) (A₁ \ B) := hA₁'.symm.mono sdiff_subset sdiff_subset
  have hdLM : Disjoint (A₂ \ B) (A₁ \ B) := hA₂'.2.mono sdiff_subset sdiff_subset
  have hΩB : (W₀ \ B) ∪ (A₂ \ B) ∪ (A₁ \ B) ⊆ Ω \ B := by
    intro x
    simp only [hΩ, mem_union, Finset.mem_sdiff]
    tauto
  have hLM : (A₂ \ B).card + (2 * (Δ + 4) + 4) * (m + 1) ≤ (A₁ \ B).card := by
    have h1 : (2 * (Δ + 4) + 4) * (m + 1) ≤ (2 * (Δ + 4) + 4) * (2 * m) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (4 * Δ + 39) * m = (2 * (Δ + 4) + 4) * (2 * m) + 13 * m + 2 * m := by ring
    omega
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx _ hWc hWc'
  refine hlev k hk hk' w (n / (b * k)) G₁ id (W₀ \ B) (A₂ \ B) (A₁ \ B) (Fin 0) Fin.elim0
    Fin.elim0 Fin.elim0 hdWL hdWM hdLM ?_ (fun i => i.elim0) (fun i => i.elim0) hx1 ?_ (by simp)
    (fun i => i.elim0) (fun x _ => ?_) (fun x _ y h => h) (Or.inr ⟨?_, hqn⟩) (fun τ h1 h2 => ?_)
    (cab_B_base (by omega) hx2 (hG₁.mono le_rfl (hΩB.trans sdiff_subset) le_rfl) hdWL hdWM hdLM
      (fun U hU hUc => ?_) (fun U hU hUc => ?_) hLM)
  · intro i
    rcases i with i | i <;> exact i.elim0
  · refine (Nat.mul_le_mul_left K ?_).trans hKn
    have h2 : (4 * Δ + 52) * m = (4 * Δ + 39) * m + 13 * m := by ring
    simp only [Fintype.card_fin]
    omega
  · refine le_trans ?_ hL1
    have h1 : ((W₀ \ B).filter fun y => id y = id x).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter] at ha hb
      exact ha.2.trans hb.2.symm
    exact_mod_cast h1
  · exact (Nat.mul_le_mul_left K hMc').trans hKq
  · refine ⟨τ + (A₁ \ B).card - (A₂ \ B).card, by simp; omega, hx3.trans ?_, ?_⟩
    · exact Nat.mul_le_mul_left _ (by omega)
    · omega
  · simpa using hB 0 U (hU.trans (subset_union_left.trans hΩB)) hUc
  · simpa using hB 1 U (hU.trans (subset_union_right.trans hΩB)) hUc
end CaseBPart

/-! ### Robust matchings -/

section TemplatePart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Template: `H` is joined at scale `m` on the disjoint sets `X`, `Y`, `R`. After removing a set
`B` of at most `2 * m` vertices, `X \ B` is matched in `H` with `(Y \ B) ∪ U`, for every
`U ⊆ R \ B` of the right size. -/
private theorem tmpl_matching [Finite V] {H : SimpleGraph V} {X Y R : Finset V} {m : ℕ} (hm : 0 < m)
    (hXY : Disjoint X Y) (hXR : Disjoint X R) (hYR : Disjoint Y R)
    (hJ : JoinedOn H (X ∪ Y ∪ R) m)
    (hX : 20 * m ≤ X.card) (hY : 20 * m ≤ Y.card) :
    ∃ B ⊆ X ∪ Y ∪ R, B.card ≤ 2 * m ∧ ∀ U ⊆ R \ B,
      U.card + (Y \ B).card = (X \ B).card →
      ∃ f : V → V, Set.InjOn f ↑(X \ B) ∧ (X \ B).image f = (Y \ B) ∪ U ∧
        ∀ x ∈ X \ B, f x ∈ (Y \ B) ∪ U ∧ H.Adj x (f x) := by
  classical
  have := Fintype.ofFinite V
  have hXJ : X ⊆ X ∪ Y ∪ R := fun x hx => by simp [hx]
  have hYJ : Y ⊆ X ∪ Y ∪ R := fun x hx => by simp [hx]
  have hRJ : R ⊆ X ∪ Y ∪ R := fun x hx => by simp [hx]
  obtain ⟨B, hBJ, hBc, hB⟩ := exists_expanding_fam (e := 2) hm hJ ![X, Y] (fun _ => 1)
    (Fin.forall_fin_two.2 ⟨hXJ, hYJ⟩)
    (Fin.forall_fin_two.2 ⟨(by omega : _ ≤ _).trans hX, (by omega : _ ≤ _).trans hY⟩)
  refine ⟨B, hBJ, hBc, fun U hU hc => ?_⟩
  have hUR : U ⊆ R := hU.trans sdiff_subset
  set L := (Y \ B) ∪ U with hL
  have hLJ : L ⊆ (X ∪ Y ∪ R) \ B := union_subset (sdiff_subset_sdiff hYJ le_rfl)
    (hU.trans (sdiff_subset_sdiff hRJ le_rfl))
  have hMJ : X \ B ⊆ (X ∪ Y ∪ R) \ B := sdiff_subset_sdiff hXJ le_rfl
  have hML : Disjoint (X \ B) L := (disjoint_union_right.2 ⟨hXY.mono_right sdiff_subset,
    hXR.mono_right hUR⟩).mono_left sdiff_subset
  have hLc : L.card = (Y \ B).card + U.card :=
    card_union_of_disjoint (hYR.mono sdiff_subset hUR)
  obtain ⟨f, hf, hfL, hfa⟩ := matching_of_expansion (G := H) (m := m) (M := X \ B) (L := L)
    (by omega)
    (fun S hS hSm => by
      have := hB 1 S (hS.trans hMJ) (by omega)
      simp only [one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      exact this.trans (card_le_card (nbIn_mono le_rfl le_rfl subset_union_left)))
    (fun S hS hSm => by
      have := hB 0 S (hS.trans hLJ) (by omega)
      simpa using this)
    (fun S hS W hW hSm hWm => hJ S ((hS.trans hMJ).trans sdiff_subset) W
      ((hW.trans hLJ).trans sdiff_subset) hSm hWm (hML.mono hS hW))
  let g : V → V := fun x => if h : x ∈ X \ B then f ⟨x, h⟩ else x
  have hg : ∀ x (h : x ∈ X \ B), g x = f ⟨x, h⟩ := fun x h => by simp only [g, dite_true, h]
  have hgi : Set.InjOn g ↑(X \ B) := by
    intro x hx y hy hxy
    rw [hg x (mem_coe.1 hx), hg y (mem_coe.1 hy)] at hxy
    exact congrArg Subtype.val (hf hxy)
  have hgL : ∀ x ∈ X \ B, g x ∈ L := fun x hx => by rw [hg x hx]; exact hfL _
  refine ⟨g, hgi, ?_, fun x hx => ⟨hgL x hx, by rw [hg x hx]; exact hfa ⟨x, hx⟩⟩⟩
  refine eq_of_subset_of_card_le (image_subset_iff.2 hgL) ?_
  rw [card_image_of_injOn hgi]
  omega
end TemplatePart

/-! ### Absorbing devices -/

section DevProvPart
open Finset Filter unitInterval

/-- What an absorbing device must provide for `R`, avoiding `O`. Here `r₀ = ⌈n / (K₃ k)⌉` is the
unit of size. -/
private def DevProv (n b k r₀ qn K : ℕ) (p : I) (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n))
    : Prop :=
  Fail p {G | ∃ (B Yr M : Finset (Fin n)) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (u v : ι → Fin n) (κ : ι → ℕ) (ρ : ℕ),
    DevOK (Gb ⊔ G) (R \ B) Yr M ρ u v κ ∧ B ⊆ R ∧ 1000 * B.card ≤ r₀ ∧
    Disjoint Yr M ∧ Disjoint Yr O ∧ Disjoint M O ∧ Function.Injective (Sum.elim u v) ∧
    (∀ i, u i ∉ O ∧ u i ∉ Yr ∧ u i ∉ M) ∧ (∀ i, v i ∉ O ∧ v i ∉ Yr ∧ v i ∉ M) ∧
    K * (Yr.card + M.card + 2 * Fintype.card ι) ≤ n ∧ 16 * b * k * Fintype.card ι ≤ n ∧
    (∀ i, 2 * κ i ≤ k) ∧ (M = ∅ ∨ K * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) ∧
    ρ + Yr.card = M.card + ∑ i, κ i ∧
    -- about `r₀ / 20` vertices of `R` are not absorbed
    1000 * R.card ≤ 1000 * ρ + 51 * r₀ ∧ 1000 * ρ + 49 * r₀ ≤ 1000 * R.card} ≤ 5 / n
end DevProvPart

/-! ### The device made of leaves -/

section CaseCAPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The auxiliary graph of a gadget: `x ~ y` if some layer has a triple `(x, y, t)`. -/
private def casc_aux {G : SimpleGraph V} {J : Finset V} {c : V → ℕ → V} {s : ℕ}
    {T : Finset (V × V × ℕ)} {a y : ℕ} (hG : Gadget G J c s T a y) : SimpleGraph V where
  Adj x y := ∃ t, (x, y, t) ∈ T
  symm := ⟨fun _ _ ⟨t, h⟩ => ⟨t, hG.symm _ _ _ h⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => (hG.mem _ _ _ h).2.2.1 rfl⟩

omit [Fintype V] in
/-- The deterministic device: stars from `J = X ∪ Y ∪ R` into `P`, with a gadget on the leaves. -/
private theorem casc_device [Finite V] {G : SimpleGraph V} {X Y R P : Finset V} {c : V → ℕ → V}
    {s : ℕ}
    {T : Finset (V × V × ℕ)} {a y m : ℕ} (hG : Gadget G (X ∪ Y ∪ R) c s T a y)
    (hst : ∀ i ∈ X ∪ Y ∪ R, ∀ t < s, c i t ∈ P ∧ G.Adj i (c i t))
    (hinj : ∀ i ∈ X ∪ Y ∪ R, ∀ i' ∈ X ∪ Y ∪ R, ∀ t < s, ∀ t' < s,
      c i t = c i' t' → i = i' ∧ t = t')
    (hXY : Disjoint X Y) (hXR : Disjoint X R) (hYR : Disjoint Y R)
    (hP : Disjoint (X ∪ Y ∪ R) P) (hm : 0 < m) (hy : 0 < y)
    (hJm : (X ∪ Y ∪ R).card ≤ a * m) (hX : 20 * m ≤ X.card) (hY : 20 * m ≤ Y.card) :
    ∃ B Yr M : Finset V, B ⊆ R ∧ B.card ≤ 2 * m ∧ M ⊆ X ∪ P ∧ Yr ⊆ Y ∪ P ∧ Disjoint Yr M ∧
      Yr.card + X.card ≤ M.card + Y.card + 2 * m ∧
      M.card + Y.card ≤ Yr.card + X.card + 2 * m ∧
      M.card ≤ X.card + T.card ∧ Yr.card ≤ Y.card + T.card ∧
      ∀ U ⊆ R \ B, U.card + Yr.card = M.card → ∃ μ : V → V, Set.InjOn μ M ∧
        ∀ x ∈ M, μ x ∈ U ∪ Yr ∧ G.Adj x (μ x) := by
  classical
  have := Fintype.ofFinite V
  set J := X ∪ Y ∪ R with hJ
  have hXJ : X ⊆ J := fun x hx => by simp [hJ, hx]
  have hYJ : Y ⊆ J := fun x hx => by simp [hJ, hx]
  have hRJ : R ⊆ J := fun x hx => by simp [hJ, hx]
  have hjoin : JoinedOn (casc_aux hG) J m := by
    intro X' hX' Y' hY' h1 h2 h3
    have := hG.dense X' hX' Y' hY' h3 (hJm.trans (Nat.mul_le_mul_left _ h1))
      (hJm.trans (Nat.mul_le_mul_left _ h2))
    obtain ⟨⟨i, j, t⟩, he⟩ := card_pos.1 (hy.trans_le this)
    rw [mem_filter] at he
    exact ⟨i, he.2.1, j, he.2.2, t, he.1⟩
  obtain ⟨B, hBJ, hBc, hB⟩ := tmpl_matching hm hXY hXR hYR hjoin hX hY
  set S := T.filter fun e => e.1 ∈ X \ B ∧ e.2.1 ∈ (Y \ B) ∪ (R \ B) with hS
  have hS1 : ∀ e ∈ S, e.1 ∈ X \ B ∧ e.2.1 ∈ (Y \ B) ∪ (R \ B) ∧ (e.1, e.2.1, e.2.2) ∈ T :=
    fun e he => ⟨(mem_filter.1 he).2.1, (mem_filter.1 he).2.2, (mem_filter.1 he).1⟩
  have hS2 : ∀ e ∈ S, e.1 ∈ J ∧ e.2.1 ∈ J ∧ e.2.2 < s ∧
      G.Adj (c e.1 e.2.2) (c e.2.1 e.2.2) := fun e he => by
    have := hG.mem _ _ _ (hS1 e he).2.2
    exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2⟩
  -- the triple is determined by either leaf
  have hd1 : ∀ e ∈ S, ∀ e' ∈ S, c e.1 e.2.2 = c e'.1 e'.2.2 → e = e' := by
    rintro ⟨i, j, t⟩ he ⟨i', j', t'⟩ he' h
    obtain ⟨h1, h2⟩ := hinj _ (hS2 _ he).1 _ (hS2 _ he').1 _ (hS2 _ he).2.2.1 _ (hS2 _ he').2.2.1 h
    simp only at h1 h2
    subst h1 h2
    have h3 := hG.matching _ _ _ _ (hS1 _ he).2.2 (hS1 _ he').2.2
    simp only at h3
    rw [h3]
  have hd2 : ∀ e ∈ S, ∀ e' ∈ S, c e.2.1 e.2.2 = c e'.2.1 e'.2.2 → e = e' := by
    rintro ⟨i, j, t⟩ he ⟨i', j', t'⟩ he' h
    obtain ⟨h1, h2⟩ := hinj _ (hS2 _ he).2.1 _ (hS2 _ he').2.1 _ (hS2 _ he).2.2.1 _
      (hS2 _ he').2.2.1 h
    simp only at h1 h2
    subst h1 h2
    have h3 := hG.matching _ _ _ _ (hG.symm _ _ _ (hS1 _ he).2.2) (hG.symm _ _ _ (hS1 _ he').2.2)
    simp only at h3
    rw [h3]
  have hXYR : Disjoint (X \ B) ((Y \ B) ∪ (R \ B)) := disjoint_union_right.2
    ⟨hXY.mono sdiff_subset sdiff_subset, hXR.mono sdiff_subset sdiff_subset⟩
  have hc1 : ∀ e ∈ S, c e.1 e.2.2 ∈ P := fun e he => (hst _ (hS2 e he).1 _ (hS2 e he).2.2.1).1
  have hc2 : ∀ e ∈ S, c e.2.1 e.2.2 ∈ P := fun e he => (hst _ (hS2 e he).2.1 _ (hS2 e he).2.2.1).1
  set L₁ := S.image fun e => c e.1 e.2.2 with hL₁
  set L₂ := S.image fun e => c e.2.1 e.2.2 with hL₂
  have hL₁P : L₁ ⊆ P := image_subset_iff.2 hc1
  have hL₂P : L₂ ⊆ P := image_subset_iff.2 hc2
  have hL₁c : L₁.card = S.card := card_image_of_injOn fun e he e' he' h => hd1 e he e' he' h
  have hL₂c : L₂.card = S.card := card_image_of_injOn fun e he e' he' h => hd2 e he e' he' h
  have hST : S.card ≤ T.card := card_filter_le _ _
  have hMc : ((X \ B) ∪ L₂).card = (X \ B).card + S.card := by
    rw [card_union_of_disjoint (hP.mono (sdiff_subset.trans hXJ) hL₂P), hL₂c]
  have hYc : ((Y \ B) ∪ L₁).card = (Y \ B).card + S.card := by
    rw [card_union_of_disjoint (hP.mono (sdiff_subset.trans hYJ) hL₁P), hL₁c]
  have hX1 := card_le_card (sdiff_subset (s := X) (t := B))
  have hY1 := card_le_card (sdiff_subset (s := Y) (t := B))
  have hX2 : X.card ≤ (X \ B).card + B.card := by have := le_card_sdiff B X; omega
  have hY2 : Y.card ≤ (Y \ B).card + B.card := by have := le_card_sdiff B Y; omega
  refine ⟨R ∩ B, (Y \ B) ∪ L₁, (X \ B) ∪ L₂, inter_subset_left,
    (card_le_card inter_subset_right).trans hBc, union_subset_union sdiff_subset hL₂P,
    union_subset_union sdiff_subset hL₁P, ?_, by omega, by omega, by omega, by omega, ?_⟩
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨(hXY.mono sdiff_subset
      sdiff_subset).symm, hP.mono (sdiff_subset.trans hYJ) hL₂P⟩, disjoint_union_right.2
      ⟨(hP.mono (sdiff_subset.trans hXJ) hL₁P).symm, disjoint_left.2 fun z hz hz' => ?_⟩⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    obtain ⟨e', he', h⟩ := mem_image.1 hz'
    have := (hinj _ (hS2 _ he').2.1 _ (hS2 _ he).1 _ (hS2 _ he').2.2.1 _ (hS2 _ he).2.2.1 h).1
    exact disjoint_left.1 hXYR (hS1 _ he).1 (this ▸ (hS1 _ he').2.1)
  intro U hU hUc
  have hUB : U ⊆ R \ B := hU.trans fun z hz => by
    rw [mem_sdiff, mem_inter] at hz
    exact mem_sdiff.2 ⟨hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩
  obtain ⟨f, hf, -, hfa⟩ := hB U hUB (by omega)
  have hft : ∀ x, ∃ t, x ∈ X \ B → (x, f x, t) ∈ T := fun x => by
    by_cases hx : x ∈ X \ B
    · obtain ⟨t, ht⟩ := (hfa x hx).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hft
  have hτS : ∀ x ∈ X \ B, (x, f x, τ x) ∈ S := fun x hx => mem_filter.2 ⟨hτ x hx, hx,
    union_subset_union le_rfl hUB (hfa x hx).1⟩
  let μ : V → V := fun z => if z ∈ X \ B then c z (τ z) else
    if h : ∃ e ∈ S, c e.2.1 e.2.2 = z then
      if f h.choose.1 = h.choose.2.1 ∧ τ h.choose.1 = h.choose.2.2 then h.choose.2.1
      else c h.choose.1 h.choose.2.2
    else z
  have hμ1 : ∀ x ∈ X \ B, μ x = c x (τ x) := fun x hx => by simp only [μ, hx, ite_true]
  have hμ2 : ∀ e ∈ S, μ (c e.2.1 e.2.2) =
      if f e.1 = e.2.1 ∧ τ e.1 = e.2.2 then e.2.1 else c e.1 e.2.2 := fun e he => by
    have h0 : c e.2.1 e.2.2 ∉ X \ B := fun h =>
      disjoint_left.1 hP (hXJ (mem_sdiff.1 h).1) (hc2 e he)
    have h : ∃ e' ∈ S, c e'.2.1 e'.2.2 = c e.2.1 e.2.2 := ⟨e, he, rfl⟩
    have h1 : h.choose = e := hd2 _ h.choose_spec.1 _ he h.choose_spec.2
    simp only [μ, h0, ite_false, h, dite_true, h1]
  -- the used triples are those of the matching
  have hused : ∀ x ∈ X \ B, ∀ e ∈ S, c x (τ x) = c e.1 e.2.2 → f e.1 = e.2.1 ∧ τ e.1 = e.2.2 := by
    intro x hx e he h
    have := hd1 _ (hτS x hx) e he h
    rw [← this]
    exact ⟨rfl, rfl⟩
  have hJP : ∀ e ∈ S, ∀ z ∈ P, e.2.1 ≠ z := fun e he z hz h =>
    disjoint_left.1 hP (hS2 e he).2.1 (h ▸ hz)
  have hτP : ∀ x ∈ X \ B, c x (τ x) ∈ P := fun x hx => hc1 _ (hτS x hx)
  have key1 : ∀ x ∈ X \ B, ∀ e ∈ S, μ x ≠ μ (c e.2.1 e.2.2) := by
    intro x hx e he h
    rw [hμ1 x hx, hμ2 e he] at h
    split_ifs at h with h1
    · exact hJP e he _ (hτP x hx) h.symm
    · exact h1 (hused x hx e he h)
  have key2 : ∀ e ∈ S, ∀ e' ∈ S, μ (c e.2.1 e.2.2) = μ (c e'.2.1 e'.2.2) → e = e' := by
    intro e he e' he' h
    rw [hμ2 e he, hμ2 e' he'] at h
    split_ifs at h with h1 h2 h2
    · have h3 : e.1 = e'.1 := hf (mem_coe.2 (hS1 e he).1) (mem_coe.2 (hS1 e' he').1)
        (by rw [h1.1, h2.1, h])
      exact Prod.ext h3 (Prod.ext h (by rw [← h1.2, ← h2.2, h3]))
    · exact absurd h (hJP e he _ (hc1 e' he'))
    · exact absurd h.symm (hJP e' he' _ (hc1 e he))
    · exact hd1 e he e' he' h
  refine ⟨μ, ?_, ?_⟩
  · intro z hz z' hz' h
    rcases mem_union.1 (mem_coe.1 hz) with hz | hz <;>
      rcases mem_union.1 (mem_coe.1 hz') with hz' | hz'
    · rw [hμ1 z hz, hμ1 z' hz'] at h
      exact congrArg Prod.fst (hd1 _ (hτS z hz) _ (hτS z' hz') h)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz'
      exact absurd h (key1 z hz e he)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      exact absurd h.symm (key1 z' hz' e he)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      obtain ⟨e', he', rfl⟩ := mem_image.1 hz'
      rw [key2 e he e' he' h]
  · intro z hz
    rcases mem_union.1 hz with hz | hz
    · rw [hμ1 z hz]
      exact ⟨mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (hτS z hz))),
        (hst z (hXJ (mem_sdiff.1 hz).1) _ (hS2 _ (hτS z hz)).2.2.1).2⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      rw [hμ2 e he]
      split_ifs with h1
      · refine ⟨?_, (hst _ (hS2 e he).2.1 _ (hS2 e he).2.2.1).2.symm⟩
        have := (hfa _ (hS1 e he).1).1
        rw [h1.1] at this
        rcases mem_union.1 this with h | h
        · exact mem_union_right _ (mem_union_left _ h)
        · exact mem_union_left _ h
      · exact ⟨mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he)),
          (hS2 e he).2.2.2.symm⟩
end CaseCAPart

/-! ### Finding the device made of leaves -/

section CaseCBPart
open Finset Filter unitInterval

private theorem casc_ev (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ Real.log n ∧ Real.log n ^ 8 ≤ n := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := ((Real.isLittleO_pow_log_id_atTop (n := 8)).bound one_pos)
  filter_upwards [h1.eventually_ge_atTop A, h1.eventually_ge_atTop 0,
    tendsto_natCast_atTop_atTop.eventually h2] with n hn h0 hn'
  refine ⟨hn, ?_⟩
  simpa [abs_of_nonneg h0] using hn'

private theorem casc_lep {c : ℝ} {n : ℕ} (hn : 0 < n) (h0 : 0 ≤ c * Real.log n)
    (h1 : c * Real.log n ≤ n) : (logEdgeProb c n : ℝ) = c * Real.log n / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [logEdgeProb, Set.projIcc_of_mem zero_le_one (⟨by positivity, (div_le_one hn').2 h1⟩ :
    c * Real.log n / n ∈ Set.Icc (0 : ℝ) 1)]

private theorem casc_log {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 32 + 4 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y / 32 by positivity)
  rw [Real.log_div hy.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h1
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  push_cast at h1
  norm_num at h1 ⊢
  linarith

/-- The numbers used in the stars round: `l = p |P|`. -/
private theorem casc_num {l L s C : ℝ} (hC : 256 ≤ C) (hL : 1 ≤ L) (hl : C * L / 8 ≤ l) (hs : 0 < s)
    (hsL : s ≤ L) : s ≤ l ∧ 8 * L + 2 * s * Real.log (3 * l / s) ≤ l := by
  have h1 : 32 * L ≤ l := by nlinarith
  have hl0 : 0 < l := by linarith
  refine ⟨by linarith, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (casc_log (show 0 < 3 * l / s by positivity)) hs.le
  have h3 : s * (3 * l / s / 32 + 4) = 3 * l / 32 + 4 * s := by field_simp
  rw [h3] at h2
  linarith

/-- The size of `r₀ = n / (K₃ k) + 1`. -/
private theorem casc_r0 {n K₃ k : ℕ} (h0 : 0 < K₃ * k) (h : K₃ * k ≤ n) :
    n ≤ (n / (K₃ * k) + 1) * (K₃ * k) ∧ (n / (K₃ * k) + 1) * (K₃ * k) ≤ 2 * n := by
  have h1 := Nat.div_mul_le_self n (K₃ * k)
  have h2 := Nat.lt_div_mul_add h0 (a := n)
  rw [add_mul, one_mul]
  omega

/-- Sizes that follow from `n ≥ log n ^ 8`. -/
private theorem casc_sizes {n b k K₃ : ℕ} {L : ℝ} (hL1 : 10000 ≤ L) (hK : (K₃ : ℝ) ≤ L)
    (hbL : 4 * (b : ℝ) ≤ L) (hkL : (k : ℝ) ≤ 2 * L ^ 2) (hn8 : L ^ 8 ≤ n) (hk0 : 0 < k)
    (hK0 : 0 < K₃) (hb : 0 < b) : K₃ * k ≤ n ∧ L ^ 2 ≤ (n / (K₃ * k) + 1 : ℕ) ∧
      (n : ℝ) ≤ (n / (b * k) : ℕ) * L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have p2 : 2 ≤ L ^ 2 := by nlinarith
  have p4 : 2 ≤ L ^ 3 := by
    calc 2 ≤ L ^ 2 := p2
      _ ≤ L ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p3 : 2 * L ^ 3 ≤ L ^ 5 := by
    calc 2 * L ^ 3 ≤ L ^ 2 * L ^ 3 := by gcongr
      _ = _ := by ring
  have p5 : 2 * L ^ 5 ≤ L ^ 8 := by
    calc 2 * L ^ 5 ≤ L ^ 3 * L ^ 5 := by gcongr
      _ = _ := by ring
  have q3 := pow_pos hL0 3
  have q5 := pow_pos hL0 5
  have h1 : (K₃ : ℝ) * k ≤ 2 * L ^ 3 := by
    calc (K₃ : ℝ) * k ≤ L * (2 * L ^ 2) := mul_le_mul hK hkL (Nat.cast_nonneg _) hL0.le
      _ = _ := by ring
  have h2 : (b : ℝ) * k ≤ L ^ 3 / 2 := by
    calc (b : ℝ) * k ≤ L / 4 * (2 * L ^ 2) :=
          mul_le_mul (by linarith) hkL (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : K₃ * k ≤ n := by
    have : (K₃ : ℝ) * k ≤ n := by linarith
    exact_mod_cast this
  refine ⟨h3, ?_, ?_⟩
  · have h4 : (n : ℝ) ≤ (n / (K₃ * k) + 1 : ℕ) * (K₃ * k) := by
      exact_mod_cast (casc_r0 (Nat.mul_pos hK0 hk0) h3).1
    generalize n / (K₃ * k) + 1 = r at h4
    have h5 : (r : ℝ) * (K₃ * k) ≤ r * (2 * L ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h6 : L ^ 2 * (2 * L ^ 3) ≤ r * (2 * L ^ 3) := by
      calc L ^ 2 * (2 * L ^ 3) = 2 * L ^ 5 := by ring
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h6 (by positivity)
  · have h0 : 0 < b * k := Nat.mul_pos hb hk0
    have h4 : b * k ≤ n := by
      have : (b : ℝ) * k ≤ n := by linarith
      exact_mod_cast this
    have h5 : (n : ℝ) ≤ (n / (b * k) + 1 : ℕ) * (b * k) := by
      exact_mod_cast (casc_r0 h0 h4).1
    have h6 : (1 : ℝ) ≤ (n / (b * k) : ℕ) := by exact_mod_cast (Nat.one_le_div_iff h0).2 h4
    rw [Nat.cast_add, Nat.cast_one] at h5
    generalize n / (b * k) = q at h5 h6 ⊢
    calc (n : ℝ) ≤ (q + 1) * (b * k) := h5
      _ ≤ (q + q) * (L ^ 3 / 2) := by gcongr
      _ = _ := by ring

/-- The number of leaves of the stars. -/
private theorem casc_leaves {n k K₃ C D₀ s₀ r₀ : ℕ} {L p : ℝ} (hn : 0 < n) (hL : 2 ≤ L)
    (hs₀ : 0 < s₀) (hs₀L : (s₀ : ℝ) ≤ L) (hkL : (k : ℝ) ≤ 2 * L ^ 2)
    (hr : (n : ℝ) ≤ r₀ * (K₃ * k)) (hr0 : 0 < r₀) (hD : 0 < D₀)
    (hC : (8 * D₀ * K₃ : ℝ) ≤ C) (hC0 : 0 < C) (hp : p = C / 2 * L / n) :
    ∃ s : ℕ, 0 < s ∧ s₀ ≤ s ∧ (s : ℝ) ≤ L ∧ (D₀ : ℝ) ≤ s * (p * r₀) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0' : (0 : ℝ) < r₀ := by exact_mod_cast hr0
  have hC0' : (0 : ℝ) < C := by exact_mod_cast hC0
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hDr : (D₀ : ℝ) / (p * r₀) ≤ L / 2 := by
    rw [div_le_iff₀ (by positivity), hp]
    have h1 : (n : ℝ) ≤ r₀ * (K₃ * (2 * L ^ 2)) := hr.trans (by gcongr)
    have h2 : (8 * D₀ * K₃ : ℝ) * (L ^ 2 * r₀) ≤ C * (L ^ 2 * r₀) := by gcongr
    have h3 : (D₀ : ℝ) * n ≤ D₀ * (r₀ * (K₃ * (2 * L ^ 2))) := by gcongr
    have h4 : L / 2 * (C / 2 * L / n * r₀) = C * (L ^ 2 * r₀) / 4 / n := by ring
    rw [h4, le_div_iff₀ hn']
    linarith
  have h5 : s₀ ≤ max s₀ ⌈(D₀ : ℝ) / (p * r₀)⌉₊ := le_max_left _ _
  refine ⟨max s₀ ⌈(D₀ : ℝ) / (p * r₀)⌉₊, hs₀.trans_le h5, h5, ?_, ?_⟩
  · rw [Nat.cast_max]
    refine max_le hs₀L ?_
    have := Nat.ceil_lt_add_one (show 0 ≤ (D₀ : ℝ) / (p * r₀) by positivity)
    linarith
  · rw [← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

/-- The two rounds: stars with `s` leaves, then the gadget with the lowered probability. -/
private theorem casc_rounds {n : ℕ} {p₁ p : I} (hp : (p₁ : ℝ) + p₁ ≤ p) {a D₀ s₀ g₀ : ℕ}
    (hD₀ : 0 < D₀)
    (hg : ∀ (V : Type) [Fintype V] [DecidableEq V] (p : I) (J : Finset V) (c : V → ℕ → V) (s : ℕ),
      (∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t') →
      g₀ ≤ J.card → s₀ ≤ s → s ≤ J.card → (D₀ : ℝ) ≤ (p : ℝ) * s * J.card →
      (p : ℝ) * s * J.card ≤ 4 * D₀ →
      Fail p {G | ∃ M, Gadget G J c s M a J.card ∧ M.card ≤ 40 * D₀ * J.card} ≤
        Real.exp (-Real.sqrt J.card))
    {J P : Finset (Fin n)} {s : ℕ} (hs0 : 0 < s) (hs : s₀ ≤ s) (hsJ : s ≤ J.card)
    (hgJ : g₀ ≤ J.card) (hn : 1 ≤ n) (hJn : Real.log n ^ 2 ≤ J.card)
    (hDp : (D₀ : ℝ) ≤ p₁ * s * J.card)
    (h1 : 2 * (J.card * (s + 1)) ≤ P.card) (h2 : (s : ℝ) ≤ p₁ * P.card)
    (h3 : 8 * Real.log n + 2 * s * Real.log (3 * (p₁ * P.card) / s) ≤ p₁ * P.card)
    {𝒜 : Set (SimpleGraph (Fin n))} (h𝒜 : IsUpperSet 𝒜)
    (hdet : ∀ (G : SimpleGraph (Fin n)) (c : Fin n → ℕ → Fin n) (M : Finset (Fin n × Fin n × ℕ)),
      (∀ i ∈ J, ∀ t < s, c i t ∈ P ∧ G.Adj i (c i t)) →
      (∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t') →
      Gadget G J c s M a J.card → M.card ≤ 40 * D₀ * J.card → G ∈ 𝒜) :
    Fail p 𝒜 ≤ 5 / n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hst := rf_expand p₁ P J.card s hs0 h1 h2 (by
    rw [Fintype.card_fin, mul_assoc 3 (p₁ : ℝ)]; exact h3)
  rw [Fintype.card_fin] at hst
  have hJ0 : (0 : ℝ) < J.card := by exact_mod_cast hs0.trans_le hsJ
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hq : (D₀ : ℝ) / (s * J.card) ≤ p₁ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  let q : I := ⟨(D₀ : ℝ) / (s * J.card), by positivity, hq.trans p₁.2.2⟩
  have hqv : (q : ℝ) * s * J.card = D₀ := by
    change (D₀ : ℝ) / (s * J.card) * s * J.card = D₀
    field_simp
  have hD0' : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  refine (sprinkle hp h𝒜 (δ₂ := 1 / n) hst (fun G₁ hG₁ => ?_) (by positivity)).trans ?_
  · obtain ⟨c, hc, hci⟩ := stars (G := G₁) (J := J) (P := P) (q := s) fun U hU =>
      (hG₁ U (card_le_card hU)).trans (card_le_card (nbIn_mono le_rfl le_rfl sdiff_subset))
    have h4 := hg (Fin n) q J c s hci hgJ hs hsJ hqv.ge (by rw [hqv]; linarith)
    refine (fail_anti ?_).trans ((fail_mono_p (show q ≤ p₁ from hq) ?_).trans (h4.trans ?_))
    · rintro G ⟨M, hM, hMc⟩
      refine hdet _ c M (fun i hi t ht => ⟨(hc i hi t ht).1, Or.inl (hc i hi t ht).2⟩) hci ?_ hMc
      exact ⟨fun i j t h => ⟨(hM.mem i j t h).1, (hM.mem i j t h).2.1, (hM.mem i j t h).2.2.1,
        (hM.mem i j t h).2.2.2.1, Or.inr (hM.mem i j t h).2.2.2.2⟩, hM.symm, hM.matching, hM.dense⟩
    · rintro G G' hGG' ⟨M, hM, hMc⟩
      exact ⟨M, ⟨fun i j t h => ⟨(hM.mem i j t h).1, (hM.mem i j t h).2.1, (hM.mem i j t h).2.2.1,
        (hM.mem i j t h).2.2.2.1, hGG' (hM.mem i j t h).2.2.2.2⟩, hM.symm, hM.matching,
        hM.dense⟩, hMc⟩
    · rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by linarith) ?_
      calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 (Real.le_sqrt_of_sq_le hJn)
  · have h5 : 2 / (n : ℝ) ^ 2 ≤ 2 / n := by
      refine div_le_div_of_nonneg_left (by norm_num) (by linarith) ?_
      nlinarith
    have h6 : 5 / (n : ℝ) = 2 / n + 1 / n + 2 / n := by ring
    have h7 : 0 ≤ 2 / (n : ℝ) := by positivity
    linarith
end CaseCBPart

/-! ### Absorbing by leaves -/

section CaseCPart
open Finset Filter unitInterval

/-- The event in `DevProv`. -/
private def CascSet (n b k r₀ qn K : ℕ) (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n)) :
    Set (SimpleGraph (Fin n)) :=
  {G | ∃ (B Yr M : Finset (Fin n)) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (u v : ι → Fin n) (κ : ι → ℕ) (ρ : ℕ),
    DevOK (Gb ⊔ G) (R \ B) Yr M ρ u v κ ∧ B ⊆ R ∧ 1000 * B.card ≤ r₀ ∧
    Disjoint Yr M ∧ Disjoint Yr O ∧ Disjoint M O ∧ Function.Injective (Sum.elim u v) ∧
    (∀ i, u i ∉ O ∧ u i ∉ Yr ∧ u i ∉ M) ∧ (∀ i, v i ∉ O ∧ v i ∉ Yr ∧ v i ∉ M) ∧
    K * (Yr.card + M.card + 2 * Fintype.card ι) ≤ n ∧ 16 * b * k * Fintype.card ι ≤ n ∧
    (∀ i, 2 * κ i ≤ k) ∧ (M = ∅ ∨ K * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) ∧
    ρ + Yr.card = M.card + ∑ i, κ i ∧
    1000 * R.card ≤ 1000 * ρ + 51 * r₀ ∧ 1000 * ρ + 49 * r₀ ≤ 1000 * R.card}

private theorem casc_upper (n b k r₀ qn K : ℕ) (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n)) :
    IsUpperSet (CascSet n b k r₀ qn K R O Gb) := by
  rintro G G' hGG' ⟨B, Yr, M, ι, i1, i2, u, v, κ, ρ, h, h'⟩
  refine ⟨B, Yr, M, ι, i1, i2, u, v, κ, ρ, fun U hU hUc => ?_, h'⟩
  have hle : Gb ⊔ G ≤ Gb ⊔ G' := sup_le_sup_left hGG' _
  obtain ⟨mid, μ, h1, h2, h3, h4, h5⟩ := h U hU hUc
  exact ⟨mid, μ, h1.mono hle, h2, h3, h4, fun x hx => ⟨(h5 x hx).1, hle (h5 x hx).2⟩⟩

/-- Stars and a gadget give the device. -/
private theorem casc_good {n b k K KR D₀ r₀ s : ℕ} {X Y R O P : Finset (Fin n)}
    {Gb G : SimpleGraph (Fin n)} {c : Fin n → ℕ → Fin n} {T : Finset (Fin n × Fin n × ℕ)}
    (hXY : Disjoint X Y) (hXO : Disjoint X O) (hYO : Disjoint Y O) (hRO : R ⊆ O)
    (hPX : Disjoint X P) (hPY : Disjoint Y P) (hPO : Disjoint O P)
    (hX : X.card = 2 * R.card - r₀ / 20) (hY : Y.card = R.card) (h0 : 10000 ≤ r₀)
    (hR1 : r₀ ≤ R.card) (hR2 : R.card ≤ KR * r₀)
    (hG : Gadget G (X ∪ Y ∪ R) c s T (24000 * KR + 1) (X ∪ Y ∪ R).card)
    (hTc : T.card ≤ 40 * D₀ * (X ∪ Y ∪ R).card)
    (hst : ∀ i ∈ X ∪ Y ∪ R, ∀ t < s, c i t ∈ P ∧ G.Adj i (c i t))
    (hinj : ∀ i ∈ X ∪ Y ∪ R, ∀ i' ∈ X ∪ Y ∪ R, ∀ t < s, ∀ t' < s,
      c i t = c i' t' → i = i' ∧ t = t')
    (hbk : 0 < b * k) (hE : K * (8 * (1 + 40 * D₀) * KR * r₀) * (b * k) ≤ n)
    (hqn : (n : ℝ) ≤ (n / (b * k) : ℕ) * Real.log n ^ 3) :
    G ∈ CascSet n b k r₀ (n / (b * k)) K R O Gb := by
  classical
  have hXR := hXO.mono_right hRO
  have hYR := hYO.mono_right hRO
  have hJc : (X ∪ Y ∪ R).card = X.card + Y.card + R.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hXR, hYR⟩), card_union_of_disjoint hXY]
  have hJP : Disjoint (X ∪ Y ∪ R) P :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hPX, hPY⟩, hPO.mono_left hRO⟩
  have hJr : (X ∪ Y ∪ R).card ≤ 4 * (KR * r₀) := by omega
  have hJm : (X ∪ Y ∪ R).card ≤ (24000 * KR + 1) * (r₀ / 3000) := by
    have h1 : r₀ ≤ 6000 * (r₀ / 3000) := by omega
    calc (X ∪ Y ∪ R).card ≤ 4 * (KR * r₀) := hJr
      _ ≤ 4 * (KR * (6000 * (r₀ / 3000))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 24000 * KR * (r₀ / 3000) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨B, Yr, M, hBR, hBc, hMs, hYs, hYM, h1, h2, h3, h4, h5⟩ := casc_device hG hst hinj hXY hXR
    hYR hJP (by omega : 0 < r₀ / 3000) (by omega) hJm (by omega) (by omega)
  have hsum : Yr.card + M.card ≤ 8 * (1 + 40 * D₀) * KR * r₀ := by
    have h6 : Yr.card + M.card ≤ 2 * ((1 + 40 * D₀) * (X ∪ Y ∪ R).card) := by
      rw [add_mul, one_mul]
      omega
    calc _ ≤ _ := h6
      _ ≤ 2 * ((1 + 40 * D₀) * (4 * (KR * r₀))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hJr)
      _ = _ := by ring
  have hKs := Nat.mul_le_mul_left K hsum
  refine ⟨B, Yr, M, Fin 0, inferInstance, inferInstance, Fin.elim0, Fin.elim0, Fin.elim0,
    M.card - Yr.card, fun U hU hUc => ?_, hBR, by omega, hYM,
    (disjoint_union_left.2 ⟨hYO, hPO.symm⟩).mono_left hYs,
    (disjoint_union_left.2 ⟨hXO, hPO.symm⟩).mono_left hMs, ?_, fun i => i.elim0, fun i => i.elim0,
    ?_, by simp, fun i => i.elim0, Or.inr ⟨?_, hqn⟩, ?_, by omega, by omega⟩
  · obtain ⟨μ, hμ, hμ'⟩ := h5 U hU (by omega)
    have hcov : cov (Fin.elim0 : Fin 0 → List (Fin n)) = ∅ := by simp [cov]
    refine ⟨Fin.elim0, μ, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, by rw [hcov]; exact empty_subset _, hμ, fun x hx => ?_⟩
    rw [hcov, sdiff_empty]
    exact ⟨(hμ' x hx).1, Or.inr (hμ' x hx).2⟩
  · rintro (i | i) <;> exact i.elim0
  · simp only [Fintype.card_fin, mul_zero, add_zero]
    exact hKs.trans ((Nat.le_mul_of_pos_right _ hbk).trans hE)
  · rw [Nat.le_div_iff_mul_le hbk]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left K (Nat.le_add_left _ _)).trans hKs)).trans
      hE
  · simp only [univ_eq_empty, sum_empty, add_zero]
    omega

/-- The sets `X`, `Y`, `P` outside `O`. -/
private theorem casc_sets {n : ℕ} {R O : Finset (Fin n)} (hRO : R ⊆ O) (hO : 2 * O.card ≤ n)
    (hR : 64 * R.card ≤ n) (q : ℕ) : ∃ X Y P : Finset (Fin n), X.card = 2 * R.card - q ∧
      Y.card = R.card ∧ n ≤ 4 * P.card ∧ Disjoint X O ∧ Disjoint Y O ∧ Disjoint X Y ∧
      Disjoint X P ∧ Disjoint Y P ∧ Disjoint O P ∧
      (X ∪ Y ∪ R).card = X.card + Y.card + R.card := by
  classical
  have hOc : Oᶜ.card = n - O.card := by rw [card_compl, Fintype.card_fin]
  obtain ⟨X, hXO, hX⟩ := exists_subset_card_eq (s := Oᶜ) (n := 2 * R.card - q) (by omega)
  have hOX : (Oᶜ \ X).card = Oᶜ.card - X.card := card_sdiff_of_subset hXO
  obtain ⟨Y, hYO, hY⟩ := exists_subset_card_eq (s := Oᶜ \ X) (n := R.card) (by omega)
  have hP : ((Oᶜ \ X) \ Y).card = (Oᶜ \ X).card - Y.card := card_sdiff_of_subset hYO
  set P := (Oᶜ \ X) \ Y with hPdef
  have hdXO : Disjoint X O := disjoint_left.2 fun x hx => mem_compl.1 (hXO hx)
  have hdYO : Disjoint Y O := disjoint_left.2 fun x hx =>
    mem_compl.1 (Finset.mem_sdiff.1 (hYO hx)).1
  have hdXY : Disjoint X Y := disjoint_right.2 fun x hx => (Finset.mem_sdiff.1 (hYO hx)).2
  have hdXP : Disjoint X P := disjoint_right.2 fun x hx =>
    (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).2
  have hdYP : Disjoint Y P := disjoint_right.2 fun x hx => (Finset.mem_sdiff.1 hx).2
  have hdOP : Disjoint O P := disjoint_right.2 fun x hx =>
    mem_compl.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).1
  have hJc : (X ∪ Y ∪ R).card = X.card + Y.card + R.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdXO.mono_right hRO,
      hdYO.mono_right hRO⟩), card_union_of_disjoint hdXY]
  exact ⟨X, Y, P, hX, hY, by omega, hdXO, hdYO, hdXY, hdXP, hdYP, hdOP, hJc⟩

/-- The inequalities coming from the choice of `K₃`. -/
private theorem casc_ints {n b k K KR E K₃ r₀ : ℕ} {L : ℝ}
    (hK₃ : 2 * (K * (E * KR) * b) + 128 * KR ≤ K₃)
    (hr : r₀ * (K₃ * k) ≤ 2 * n) (hk : L ≤ k) :
    K * (E * KR * r₀) * (b * k) ≤ n ∧ (64 : ℝ) * (KR * r₀) * L ≤ n := by
  constructor
  · have h1 : 2 * (K * (E * KR) * b) ≤ K₃ := by omega
    have h2 := Nat.mul_le_mul_right (r₀ * k) h1
    have h3 : 2 * (K * (E * KR) * b) * (r₀ * k) = 2 * (K * (E * KR * r₀) * (b * k)) := by ring
    have h4 : K₃ * (r₀ * k) = r₀ * (K₃ * k) := by ring
    omega
  · have h1 : 128 * KR ≤ K₃ := by omega
    have h2 : 128 * KR * (r₀ * k) ≤ 2 * n := by
      refine (Nat.mul_le_mul_right (r₀ * k) h1).trans ?_
      rwa [show K₃ * (r₀ * k) = r₀ * (K₃ * k) by ring]
    have h3 : (128 : ℝ) * KR * (r₀ * k) ≤ 2 * n := by exact_mod_cast h2
    have h4 : (KR : ℝ) * r₀ * L ≤ KR * r₀ * k := mul_le_mul_of_nonneg_left hk (by positivity)
    linarith

/-- The device once all numbers are fixed. -/
private theorem casc_core {n b k K KR K₃ C D₀ s₀ g₀ r₀ : ℕ} (hn0 : 0 < n) (hb : 0 < b) (hk0 : 0 < k)
    (hs₀ : 0 < s₀) (hD₀ : 0 < D₀)
    (hg : ∀ (V : Type) [Fintype V] [DecidableEq V] (p : I) (J : Finset V) (c : V → ℕ → V) (s : ℕ),
      (∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t') →
      g₀ ≤ J.card → s₀ ≤ s → s ≤ J.card → (D₀ : ℝ) ≤ (p : ℝ) * s * J.card →
      (p : ℝ) * s * J.card ≤ 4 * D₀ →
      Fail p {G | ∃ M, Gadget G J c s M (24000 * KR + 1) J.card ∧ M.card ≤ 40 * D₀ * J.card} ≤
        Real.exp (-Real.sqrt J.card))
    (hL1 : 10000 ≤ Real.log n) (hs₀L : (s₀ : ℝ) ≤ Real.log n) (hg₀L : (g₀ : ℝ) ≤ Real.log n)
    (hCL' : (C : ℝ) ≤ Real.log n) (hC : 8 * D₀ * K₃ + 256 ≤ C)
    (hkL : (k : ℝ) ≤ 2 * Real.log n ^ 2)
    (hqn : (n : ℝ) ≤ (n / (b * k) : ℕ) * Real.log n ^ 3) (hr0 : 0 < r₀)
    (hr1' : (n : ℝ) ≤ r₀ * (K₃ * k)) (hrL : Real.log n ^ 2 ≤ r₀)
    (hE : K * (8 * (1 + 40 * D₀) * KR * r₀) * (b * k) ≤ n)
    (h64 : (64 : ℝ) * (KR * r₀) * Real.log n ≤ n) {R O : Finset (Fin n)}
    {Gb : SimpleGraph (Fin n)} (hRO : R ⊆ O) (hO : 2 * O.card ≤ n) (hR1 : r₀ ≤ R.card)
    (hR2 : R.card ≤ KR * r₀) : DevProv n b k r₀ (n / (b * k)) K (logEdgeProb C n) R O Gb := by
  classical
  set L := Real.log n with hL
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hL0 : 0 < L := by linarith
  have hr0' : (0 : ℝ) < r₀ := by exact_mod_cast hr0
  have hLr : L ≤ r₀ := le_trans (by nlinarith) hrL
  have hr₀1 : 10000 ≤ r₀ := by
    have : (10000 : ℝ) ≤ r₀ := by linarith
    exact_mod_cast this
  have hKR0 : (0 : ℝ) ≤ KR * r₀ := by positivity
  have hR64 : 64 * R.card ≤ n := by
    have h1 : (R.card : ℝ) ≤ KR * r₀ := by exact_mod_cast hR2
    have h2 : (64 : ℝ) * R.card ≤ n := by nlinarith
    exact_mod_cast h2
  obtain ⟨X, Y, P, hX, hY, hP4, hdXO, hdYO, hdXY, hdXP, hdYP, hdOP, hJc⟩ :=
    casc_sets hRO hO hR64 (r₀ / 20)
  have hJ1 : r₀ ≤ (X ∪ Y ∪ R).card := by omega
  have hJ2 : (X ∪ Y ∪ R).card ≤ 4 * (KR * r₀) := by omega
  have hJ1' : (r₀ : ℝ) ≤ (X ∪ Y ∪ R).card := by exact_mod_cast hJ1
  have hJ2' : ((X ∪ Y ∪ R).card : ℝ) ≤ 4 * (KR * r₀) := by exact_mod_cast hJ2
  -- the edge probability
  have hCL : (C : ℝ) * L ≤ n := by
    have h1 : (C : ℝ) * L ≤ L * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
    have h2 : (r₀ : ℝ) ≤ n := by
      have h3 : 64 * r₀ ≤ n := (Nat.mul_le_mul_left _ hR1).trans hR64
      exact_mod_cast (by omega : r₀ ≤ n)
    linarith [sq L]
  have hC0 : (8 * D₀ * K₃ + 256 : ℝ) ≤ C := by exact_mod_cast hC
  have hD₀' : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have hC256 : (256 : ℝ) ≤ C := by
    have : (0 : ℝ) ≤ 8 * D₀ * K₃ := by positivity
    linarith
  have hp : (logEdgeProb C n : ℝ) = C * L / n := casc_lep hn0 (by positivity) hCL
  have hp₁ : (logEdgeProb (C / 2) n : ℝ) = C / 2 * L / n :=
    casc_lep hn0 (by positivity) (by nlinarith)
  set p₁ := logEdgeProb (C / 2) n with hp₁def
  have hp₁0 : (0 : ℝ) < p₁ := by rw [hp₁]; positivity
  -- the number of leaves
  obtain ⟨s, hs0, hss₀, hsL, hsD⟩ := casc_leaves hn0 (by linarith) hs₀ (by linarith) hkL hr1' hr0
    hD₀ (by linarith) (by omega) hp₁
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs0
  have hP4' : (n : ℝ) ≤ 4 * P.card := by exact_mod_cast hP4
  have hl : C * L / 8 ≤ p₁ * P.card := by
    rw [hp₁, div_mul_eq_mul_div, le_div_iff₀ hn0']
    have := mul_le_mul_of_nonneg_left hP4' (show 0 ≤ C * L / 8 by positivity)
    linarith
  obtain ⟨n1, n2⟩ := casc_num hC256 (by linarith) hl hs0' hsL
  refine casc_rounds (p₁ := p₁) (J := X ∪ Y ∪ R) (P := P) (s := s) ?_ hD₀ hg hs0 hss₀ ?_ ?_ hn0
    (hrL.trans hJ1') ?_ ?_ n1 n2 (casc_upper n b k r₀ (n / (b * k)) K R O Gb)
    fun G c T h1 h2 h3 h4 => casc_good hdXY hdXO hdYO hRO hdXP hdYP hdOP hX hY hr₀1 hR1 hR2 h3 h4
      h1 h2 (Nat.mul_pos hb hk0) hE hqn
  · rw [hp₁, hp]
    exact le_of_eq (by ring)
  · have : (s : ℝ) ≤ (X ∪ Y ∪ R).card := by linarith
    exact_mod_cast this
  · have : (g₀ : ℝ) ≤ (X ∪ Y ∪ R).card := by linarith
    exact_mod_cast this
  · calc (D₀ : ℝ) ≤ s * (p₁ * r₀) := hsD
      _ ≤ s * (p₁ * (X ∪ Y ∪ R).card) := by gcongr
      _ = _ := by ring
  · have h1 : ((X ∪ Y ∪ R).card : ℝ) * (s + 1) ≤ 4 * (KR * r₀) * (2 * L) :=
      mul_le_mul hJ2' (by linarith) (by positivity) (by positivity)
    have h2 : (2 : ℝ) * ((X ∪ Y ∪ R).card * (s + 1)) ≤ P.card := by linarith
    exact_mod_cast h2

/-- Case C device: leaves. -/
private theorem dev_leaves (Δ b KR K : ℕ) (hb : 0 < b) (hK : 0 < K) : ∃ K₃₀ : ℕ, ∀ K₃
    : ℕ, K₃₀ ≤ K₃ →
    ∃ K₄ : ℕ, ∀ C : ℕ, K₄ ≤ C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Real.log n ≤ k → k ≤ kHi n + 1 →
    ∀ (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n)), R ⊆ O → 2 * O.card ≤ n →
      n / (K₃ * k) + 1 ≤ R.card → R.card ≤ KR * (n / (K₃ * k) + 1) →
      DevProv n b k (n / (K₃ * k) + 1) (n / (b * k)) K (logEdgeProb C n) R O Gb := by
  classical
  have _ := And.intro hK (Nat.zero_le Δ)
  obtain ⟨D₀, s₀, g₀, hD₀, hs₀, hg⟩ := rf_gadget (24000 * KR + 1) (by omega)
  refine ⟨2 * (K * (8 * (1 + 40 * D₀) * KR) * b) + 128 * KR + 1, fun K₃ hK₃ =>
    ⟨8 * D₀ * K₃ + 256, fun C hC => ?_⟩⟩
  filter_upwards [casc_ev (10000 + s₀ + g₀ + 4 * b + K₃ + C), eventually_gt_atTop 0] with
    n ⟨hA, hn8⟩ hn0 k hk1 hk2 R O Gb hRO hO hR1 hR2
  set L := Real.log n with hL
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have e1 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  have e2 : (0 : ℝ) ≤ g₀ := Nat.cast_nonneg _
  have e3 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have e4 : (0 : ℝ) ≤ K₃ := Nat.cast_nonneg _
  have e5 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hL1 : 10000 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hkL : (k : ℝ) ≤ 2 * L ^ 2 := by
    have h1 : (k : ℝ) ≤ (kHi n : ℝ) + 1 := by exact_mod_cast hk2
    have h2 : (kHi n : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
    linarith
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hK₃0 : 0 < K₃ := by omega
  obtain ⟨hK₃k, hrL, hqn⟩ := casc_sizes (n := n) (b := b) hL1 (by linarith) (by linarith) hkL hn8
    hk0 hK₃0 hb
  obtain ⟨hr1, hr2⟩ := casc_r0 (Nat.mul_pos hK₃0 hk0) hK₃k
  have hr0 : 0 < n / (K₃ * k) + 1 := Nat.succ_pos _
  generalize n / (K₃ * k) + 1 = r₀ at hr0 hr1 hr2 hrL hR1 hR2 ⊢
  have hr1' : (n : ℝ) ≤ r₀ * (K₃ * k) := by exact_mod_cast hr1
  obtain ⟨hE, h64⟩ := casc_ints (Nat.le_of_succ_le hK₃) hr2 hk1
  exact casc_core hn0 hb hk0 hs₀ hD₀ hg hL1 (by linarith) (by linarith) (by linarith) hC hkL hqn hr0
    hr1' hrL hE h64 hRO hO hR1 hR2
end CaseCPart

/-! ### Linking inside the reservoir -/

section ReduceAPart
open Finset

section
variable {V : Type*}

/-- Replace every step of a walk on base points by a path of length three. -/
private def redLift (τ : V → V → ℕ) (c : V → ℕ → V) : V → List V → List V
  | _, [] => []
  | x, y :: l => c x (τ x y) :: c y (τ x y) :: y :: redLift τ c y l

private theorem red_lift_length (τ : V → V → ℕ) (c : V → ℕ → V) (x : V) (l : List V) :
    (redLift τ c x l).length = 3 * l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [redLift, List.length_cons, ih]; ring

private theorem red_lift_append (τ : V → V → ℕ) (c : V → ℕ → V) (x v : V) (l : List V) :
    ∃ w₁ w₂, redLift τ c x (l ++ [v]) = redLift τ c x l ++ [w₁, w₂, v] := by
  induction l generalizing x with
  | nil => exact ⟨c x (τ x v), c v (τ x v), rfl⟩
  | cons y l ih =>
    obtain ⟨w₁, w₂, h⟩ := ih y
    exact ⟨w₁, w₂, by simp only [List.cons_append, redLift, h]⟩

variable [Fintype V] [DecidableEq V]

/-- The auxiliary graph on base points: `i ~ j` if some gadget edge joins leaves of `i` and `j`,
and everything on the path of length three avoids `B`. -/
private def redH (c : V → ℕ → V) (M : Finset (V × V × ℕ)) (B : Finset V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ i ∉ B ∧ j ∉ B ∧
    ∃ t, (i, j, t) ∈ M ∧ (j, i, t) ∈ M ∧ c i t ∉ B ∧ c j t ∉ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    obtain ⟨t, h1, h2, h3, h4⟩ := h.2.2.2
    exact ⟨t, h2, h1, h4, h3⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem red_exists_tau (c : V → ℕ → V) (M : Finset (V × V × ℕ)) (B : Finset V) :
    ∃ τ : V → V → ℕ, ∀ i j, (redH c M B).Adj i j →
      (i, j, τ i j) ∈ M ∧ (j, i, τ i j) ∈ M ∧ c i (τ i j) ∉ B ∧ c j (τ i j) ∉ B := by
  classical
  refine ⟨fun i j => if h : ∃ t, (i, j, t) ∈ M ∧ (j, i, t) ∈ M ∧ c i t ∉ B ∧ c j t ∉ B
    then h.choose else 0, fun i j h => ?_⟩
  have h' := h.2.2.2
  simp only [h', dite_true]
  exact h'.choose_spec

/-- The assumptions on stars. -/
private structure RedStars (G : SimpleGraph V) (J : Finset V) (c : V → ℕ → V) (s : ℕ) : Prop where
  adj : ∀ i ∈ J, ∀ t < s, G.Adj i (c i t)
  notMem : ∀ i ∈ J, ∀ t < s, c i t ∉ J
  inj : ∀ i ∈ J, ∀ i' ∈ J, ∀ t < s, ∀ t' < s, c i t = c i' t' → i = i' ∧ t = t'

section lift
variable {G : SimpleGraph V} {J B : Finset V} {c : V → ℕ → V} {s a y : ℕ}
  {M : Finset (V × V × ℕ)} {τ : V → V → ℕ}

omit [Fintype V] in
private theorem red_lift_chain (hG : Gadget G J c s M a y) (hS : RedStars G J c s)
    (hτ : ∀ i j, (redH c M B).Adj i j →
      (i, j, τ i j) ∈ M ∧ (j, i, τ i j) ∈ M ∧ c i (τ i j) ∉ B ∧ c j (τ i j) ∉ B)
    (x : V) (l : List V) (hl : (x :: l).IsChain (redH c M B).Adj) :
    (x :: redLift τ c x l).IsChain G.Adj := by
  induction l generalizing x with
  | nil => simp [redLift]
  | cons y l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨h1, -, -, -⟩ := hτ x y hl.1
    obtain ⟨hx, hy, -, ht, hadj⟩ := hG.mem _ _ _ h1
    simp only [redLift, List.isChain_cons_cons]
    exact ⟨hS.adj x hx _ ht, hadj, (hS.adj y hy _ ht).symm, ih y hl.2⟩

omit [Fintype V] [DecidableEq V] in
private theorem red_lift_mem
    (hτ : ∀ i j, (redH c M B).Adj i j →
      (i, j, τ i j) ∈ M ∧ (j, i, τ i j) ∈ M ∧ c i (τ i j) ∉ B ∧ c j (τ i j) ∉ B)
    (x : V) (l : List V) (hl : (x :: l).IsChain (redH c M B).Adj) (z : V)
    (hz : z ∈ redLift τ c x l) :
    z ∈ l ∨ (∃ w l', l = w :: l' ∧ z = c x (τ x w) ∧ (x, w, τ x w) ∈ M ∧ z ∉ B) ∨
      ∃ i ∈ l, ∃ j t, (i, j, t) ∈ M ∧ z = c i t ∧ z ∉ B := by
  induction l generalizing x with
  | nil => simp [redLift] at hz
  | cons w l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hτ x w hl.1
    simp only [redLift, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact Or.inr (Or.inl ⟨w, l, rfl, rfl, h1, h3⟩)
    · exact Or.inr (Or.inr ⟨w, by simp, x, _, h2, rfl, h4⟩)
    · exact Or.inl (by simp)
    · rcases ih w hl.2 hz with h | ⟨w', l', rfl, rfl, h, h'⟩ | ⟨i, hi, j, t, h⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inr ⟨w, by simp, w', _, h, rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨i, by simp [hi], j, t, h⟩)

omit [Fintype V] in
private theorem red_lift_nodup (hG : Gadget G J c s M a y) (hS : RedStars G J c s)
    (hτ : ∀ i j, (redH c M B).Adj i j →
      (i, j, τ i j) ∈ M ∧ (j, i, τ i j) ∈ M ∧ c i (τ i j) ∉ B ∧ c j (τ i j) ∉ B)
    (x : V) (l : List V) (hl : (x :: l).IsChain (redH c M B).Adj) (hnd : (x :: l).Nodup)
    (hlJ : ∀ z ∈ l, z ∈ J) : (redLift τ c x l).Nodup := by
  induction l generalizing x with
  | nil => simp [redLift]
  | cons w l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hτ x w hl.1
    obtain ⟨hx, hw, hxw, ht, hadj⟩ := hG.mem _ _ _ h1
    have hlJ' : ∀ z ∈ l, z ∈ J := fun z hz => hlJ z (by simp [hz])
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨hxn, hwn, hln⟩ := hnd
    have hmem := red_lift_mem hτ w l hl.2
    simp only [redLift, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨fun h => hxw (hS.inj x hx w hw _ ht _ ht h).1, fun h => ?_, fun h => ?_⟩,
      ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, ih w hl.2 (List.nodup_cons.2 ⟨hwn, hln⟩) hlJ'⟩
    · exact hS.notMem x hx _ ht (h.symm ▸ hw)
    · rcases hmem _ h with h | ⟨w', l', rfl, h, h', -⟩ | ⟨i, hi, j, t, h', h, -⟩
      · exact hS.notMem x hx _ ht (hlJ' _ h)
      · exact hxw (hS.inj x hx w hw _ ht _ (hG.mem _ _ _ h').2.2.2.1 h).1
      · have := (hS.inj x hx i (hlJ' _ hi) _ ht _ (hG.mem _ _ _ h').2.2.2.1 h).1
        exact hxn (by simp [this, hi])
    · exact hS.notMem w hw _ ht (h.symm ▸ hw)
    · rcases hmem _ h with h | ⟨w', l', rfl, h, h', -⟩ | ⟨i, hi, j, t, h', h, -⟩
      · exact hS.notMem w hw _ ht (hlJ' _ h)
      · have e := (hS.inj w hw w hw _ ht _ (hG.mem _ _ _ h').2.2.2.1 h).2
        rw [← e] at h'
        have := hG.matching _ _ _ _ h2 h'
        exact hxn (by simp [this])
      · have := (hS.inj w hw i (hlJ' _ hi) _ ht _ (hG.mem _ _ _ h').2.2.2.1 h).1
        exact hwn (this ▸ hi)
    · rcases hmem _ h with h | ⟨w', l', rfl, h, h', -⟩ | ⟨i, hi, j, t, h', h, -⟩
      · exact hwn h
      · exact hS.notMem w hw _ (hG.mem _ _ _ h').2.2.2.1 (h ▸ hw)
      · exact hS.notMem i (hlJ' _ hi) _ (hG.mem _ _ _ h').2.2.2.1 (h ▸ hw)

omit [Fintype V] in
/-- Routes of the auxiliary graph give routes of `G`. -/
private theorem red_lift_routes (hG : Gadget G J c s M a y) (hS : RedStars G J c s) {ι : Type*}
    [Finite ι] {u v : ι → V} {mid : ι → List V} (h : RouteSys (redH c M B) u v mid)
    (hu : ∀ i, u i ∈ J) (hv : ∀ i, v i ∈ J) (huv : Function.Injective (Sum.elim u v))
    (hmJ : ∀ i, ∀ z ∈ mid i, z ∈ J) (hum : ∀ i j, u i ∉ mid j) (hvm : ∀ i j, v i ∉ mid j) :
    ∃ mid' : ι → List V, RouteSys G u v mid' ∧
      (∀ i, (mid' i).length = 3 * (mid i).length + 2) ∧
      ∀ i, ∀ z ∈ mid' i, z ∈ mid i ∨ ∃ i' j t, (i', j, t) ∈ M ∧ z = c i' t ∧ z ∉ B := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨τ, hτ⟩ := red_exists_tau c M B
  choose w₁ w₂ hw using fun i => red_lift_append τ c (u i) (v i) (mid i)
  have hvne : ∀ i, u i ≠ v i := fun i e => by
    have := @huv (Sum.inl i) (Sum.inr i) e
    simp at this
  have hnd : ∀ i, (u i :: (mid i ++ [v i])).Nodup := by
    intro i
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp [hum i i, hvne i], h.nodup i, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    exact fun e => hvm i i (by rw [← hy, ← e]; exact hx)
  have hlJ : ∀ i, ∀ z ∈ mid i ++ [v i], z ∈ J := by
    intro i z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hmJ i z hz
    · rw [List.mem_singleton] at hz
      exact hz ▸ hv i
  have hw' : ∀ i, redLift τ c (u i) (mid i ++ [v i]) =
      (redLift τ c (u i) (mid i) ++ [w₁ i, w₂ i]) ++ [v i] := fun i => by
    rw [hw i]; simp
  have hN : ∀ i, ((redLift τ c (u i) (mid i) ++ [w₁ i, w₂ i]) ++ [v i]).Nodup := fun i => by
    rw [← hw' i]
    exact red_lift_nodup hG hS hτ _ _ (h.route i) (hnd i) (hlJ i)
  -- membership in terms of indices
  have hmem : ∀ i, ∀ z ∈ redLift τ c (u i) (mid i) ++ [w₁ i, w₂ i], z ∈ mid i ∨
      ∃ i', (i' = u i ∨ i' ∈ mid i ∨ i' = v i) ∧ ∃ j t, (i', j, t) ∈ M ∧ z = c i' t ∧ z ∉ B := by
    intro i z hz
    have hz' : z ∈ redLift τ c (u i) (mid i ++ [v i]) := by
      rw [hw' i]; exact List.mem_append_left _ hz
    have hzv : z ≠ v i := by
      have := (List.nodup_append.1 (hN i)).2.2 z hz (v i) (by simp)
      exact this
    rcases red_lift_mem hτ _ _ (h.route i) z hz' with h1 | ⟨w, l', -, h1, h2, h3⟩ |
        ⟨i', hi', j, t, h1, h2, h3⟩
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact Or.inl h1
      · exact absurd (List.mem_singleton.1 h1) hzv
    · exact Or.inr ⟨u i, Or.inl rfl, w, _, h2, h1, h3⟩
    · refine Or.inr ⟨i', ?_, j, t, h1, h2, h3⟩
      rcases List.mem_append.1 hi' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_singleton.1 h))
  have hidx : ∀ i j, i ≠ j → ∀ x, (x = u i ∨ x ∈ mid i ∨ x = v i) →
      ¬ (x = u j ∨ x ∈ mid j ∨ x = v j) := by
    intro i j hij x h1 h2
    have e1 : u i ≠ u j := fun e => hij (by simpa using @huv (Sum.inl i) (Sum.inl j) e)
    have e2 : v i ≠ v j := fun e => hij (by simpa using @huv (Sum.inr i) (Sum.inr j) e)
    have e3 : ∀ i j, u i ≠ v j := fun i j e => by simpa using @huv (Sum.inl i) (Sum.inr j) e
    rcases h1 with rfl | h1 | rfl <;> rcases h2 with h2 | h2 | h2
    · exact e1 h2
    · exact hum _ _ h2
    · exact e3 _ _ h2
    · exact hum _ _ (h2 ▸ h1)
    · exact h.disj i j hij h1 h2
    · exact hvm _ _ (h2 ▸ h1)
    · exact e3 _ _ h2.symm
    · exact hvm _ _ h2
    · exact e2 h2
  refine ⟨fun i => redLift τ c (u i) (mid i) ++ [w₁ i, w₂ i], ⟨fun i => ?_, fun i => ?_, ?_⟩,
    fun i => ?_, fun i z hz => ?_⟩
  · have := red_lift_chain hG hS hτ _ _ (h.route i)
    rw [hw' i] at this
    exact this
  · exact (List.nodup_append.1 (hN i)).1
  · intro i j hij z hz1 hz2
    have hJi : ∀ i x, (x = u i ∨ x ∈ mid i ∨ x = v i) → x ∈ J := by
      rintro i x (rfl | hx | rfl)
      exacts [hu i, hmJ i x hx, hv i]
    rcases hmem i z hz1 with h1 | ⟨i₁, hi₁, j₁, t₁, hm₁, rfl, -⟩
    · rcases hmem j z hz2 with h2 | ⟨i₂, hi₂, j₂, t₂, hm₂, rfl, -⟩
      · exact h.disj i j hij h1 h2
      · exact hS.notMem _ (hJi j _ hi₂) _ (hG.mem _ _ _ hm₂).2.2.2.1 (hmJ i _ h1)
    · rcases hmem j _ hz2 with h2 | ⟨i₂, hi₂, j₂, t₂, hm₂, e, -⟩
      · exact hS.notMem _ (hJi i _ hi₁) _ (hG.mem _ _ _ hm₁).2.2.2.1 (hmJ j _ h2)
      · have := (hS.inj _ (hJi i _ hi₁) _ (hJi j _ hi₂) _ (hG.mem _ _ _ hm₁).2.2.2.1 _
          (hG.mem _ _ _ hm₂).2.2.2.1 e).1
        subst this
        exact hidx i j hij _ hi₁ hi₂
  · simp only [List.length_append, red_lift_length, List.length_cons, List.length_nil]
  · rcases hmem i z hz with h1 | ⟨i', -, j, t, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i', j, t, h1⟩

omit [Fintype V] in
/-- Joinedness of the auxiliary graph. -/
private theorem red_joined (hG : Gadget G J c s M a J.card) (hS : RedStars G J c s) {m : ℕ}
    (hB : 2 * B.card < J.card) (ha : J.card ≤ a * m) :
    JoinedOn (redH c M B) (J \ B) m := by
  classical
  intro X hX Y hY hXm hYm hXY
  have hXJ : X ⊆ J := hX.trans sdiff_subset
  have hYJ : Y ⊆ J := hY.trans sdiff_subset
  have hd := hG.dense X hXJ Y hYJ hXY (ha.trans (Nat.mul_le_mul_left _ hXm))
    (ha.trans (Nat.mul_le_mul_left _ hYm))
  by_contra hcon
  push Not at hcon
  set F := M.filter fun e => e.1 ∈ X ∧ e.2.1 ∈ Y with hF
  have hsub : F ⊆ (F.filter fun e => c e.1 e.2.2 ∈ B) ∪ (F.filter fun e => c e.2.1 e.2.2 ∈ B) := by
    rintro ⟨i, j, t⟩ he
    have he' := he
    simp only [hF, mem_filter] at he'
    by_contra hc
    have h1 : c i t ∉ B := fun h => hc (mem_union_left _ (mem_filter.2 ⟨he, h⟩))
    have h2 : c j t ∉ B := fun h => hc (mem_union_right _ (mem_filter.2 ⟨he, h⟩))
    refine hcon i he'.2.1 j he'.2.2 ⟨(hG.mem _ _ _ he'.1).2.2.1, ?_, ?_, t, he'.1,
      hG.symm _ _ _ he'.1, h1, h2⟩
    · exact (mem_sdiff.1 (hX he'.2.1)).2
    · exact (mem_sdiff.1 (hY he'.2.2)).2
  have c1 : (F.filter fun e => c e.1 e.2.2 ∈ B).card ≤ B.card := by
    refine card_le_card_of_injOn (fun e => c e.1 e.2.2) (fun e he => (mem_filter.1 he).2) ?_
    rintro ⟨i, j, t⟩ he ⟨i', j', t'⟩ he' e
    simp only [hF, coe_filter, mem_filter, Set.mem_ofPred_eq] at he he' e
    have m1 := hG.mem _ _ _ he.1.1
    have m2 := hG.mem _ _ _ he'.1.1
    obtain ⟨rfl, rfl⟩ := hS.inj _ m1.1 _ m2.1 _ m1.2.2.2.1 _ m2.2.2.2.1 e
    rw [hG.matching _ _ _ _ he.1.1 he'.1.1]
  have c2 : (F.filter fun e => c e.2.1 e.2.2 ∈ B).card ≤ B.card := by
    refine card_le_card_of_injOn (fun e => c e.2.1 e.2.2) (fun e he => (mem_filter.1 he).2) ?_
    rintro ⟨i, j, t⟩ he ⟨i', j', t'⟩ he' e
    simp only [hF, coe_filter, mem_filter, Set.mem_ofPred_eq] at he he' e
    have m1 := hG.mem _ _ _ he.1.1
    have m2 := hG.mem _ _ _ he'.1.1
    obtain ⟨rfl, rfl⟩ := hS.inj _ m1.2.1 _ m2.2.1 _ m1.2.2.2.1 _ m2.2.2.2.1 e
    rw [hG.matching _ _ _ _ (hG.symm _ _ _ he.1.1) (hG.symm _ _ _ he'.1.1)]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

omit [Fintype V] in
/-- Linking of good base points through the core of a gadget. -/
private theorem red_rlink [Finite V] (hG : Gadget G J c s M a J.card) (hS : RedStars G J c s)
    {Core : Finset V}
    (hC : Core ⊆ J) {m h : ℕ} (hm : 0 < m) (hB : 2 * B.card < J.card) (ha : J.card ≤ a * m)
    (hh : m ≤ 4 ^ h) (hh' : 4 ^ h ≤ 4 * m) (hCc : 20 * m ≤ (Core \ B).card) :
    ∃ B' ⊆ J \ B, B'.card ≤ m ∧ ∀ (N : ℕ) (u v : Fin N → V),
      (∀ i, u i ∈ J ∧ u i ∉ B ∧ u i ∉ B' ∧ u i ∉ Core) →
      (∀ i, v i ∈ J ∧ v i ∉ B ∧ v i ∉ B' ∧ v i ∉ Core) →
      Function.Injective (Sum.elim u v) → ∀ q : Fin N → ℕ, (∀ i, 2 * h ≤ q i) →
      ∑ i, q i + 96 * m ≤ ((Core \ B) \ B').card →
      ∃ mid : Fin N → List V, RouteSys G u v mid ∧ (∀ i, (mid i).length = 3 * q i + 2) ∧
        ∀ i, ∀ z ∈ mid i, z ∈ (Core \ B) \ B' ∨ ∃ i' j t, (i', j, t) ∈ M ∧ z = c i' t ∧ z ∉ B := by
  classical
  have := Fintype.ofFinite V
  have hJ := red_joined hG hS hB ha
  obtain ⟨B', hB'1, hB'2, hB'3⟩ := exists_expanding_fam (e := 1) hm hJ (fun _ => Core \ B)
    (fun _ => 4) (fun _ => sdiff_subset_sdiff hC le_rfl) (fun _ => by omega)
  refine ⟨B', hB'1, by omega, ?_⟩
  intro N u v hu hv huv q hq hroom
  set A := (Core \ B) \ B' with hA
  set S := ((J \ B) \ B') \ Core with hSd
  have hAS : Disjoint A S := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.1 hx').2 (mem_sdiff.1 (mem_sdiff.1 hx).1).1
  have hASsub : A ∪ S ⊆ (J \ B) \ B' := by
    refine union_subset ?_ sdiff_subset
    exact sdiff_subset_sdiff (sdiff_subset_sdiff hC le_rfl) le_rfl
  obtain ⟨mid, h1, h2, h3, -⟩ := link_zone (d := 4) hAS (hJ.mono le_rfl
    (hASsub.trans sdiff_subset) le_rfl) (fun U hU hUc => hB'3 0 U (hU.trans hASsub) hUc) le_rfl hm
    hh    hh' u v (fun i => by simp only [hSd, mem_sdiff]; have := hu i; tauto)
    (fun i => by simp only [hSd, mem_sdiff]; have := hv i; tauto) huv q hq (by omega)
  have hmA : ∀ i, ∀ z ∈ mid i, z ∈ A := fun i z hz =>
    h3 (mem_biUnion.2 ⟨i, mem_univ _, List.mem_toFinset.2 hz⟩)
  have hAJ : ∀ z ∈ A, z ∈ Core := fun z hz => (mem_sdiff.1 (mem_sdiff.1 hz).1).1
  obtain ⟨mid', g1, g2, g3⟩ := red_lift_routes hG hS h1 (fun i => (hu i).1) (fun i => (hv i).1) huv
    (fun i z hz => hC (hAJ z (hmA i z hz))) (fun i j hz => (hu i).2.2.2 (hAJ _ (hmA j _ hz)))
    (fun i j hz => (hv i).2.2.2 (hAJ _ (hmA j _ hz)))
  refine ⟨mid', g1, fun i => by rw [g2, h2], fun i z hz => ?_⟩
  rcases g3 i z hz with h | h
  · exact Or.inl (hmA i z h)
  · exact Or.inr h

end lift
end
end ReduceAPart

/-! ### Cutting a path at good places -/

section ReduceBPart
open Finset
open MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted

/-- Independent transversals, from the repository theorem on multipartite cliques. -/
private theorem red_transversal (r N : ℕ) (hr : 2 ≤ r) (hN : 0 < N)
    (conf : Fin r × Fin N → Fin r × Fin N → Prop) (hsymm : ∀ v w, conf v w → conf w v)
    (hdeg : ∀ v, ∃ S : Finset (Fin r × Fin N), 2 * S.card ≤ N ∧ ∀ w, conf v w → w ∈ S) :
    ∃ f : Fin r → Fin N, ∀ i j, i ≠ j → ¬ conf (i, f i) (j, f j) := by
  classical
  let G : SimpleGraph (Fin r × Fin N) :=
    { Adj := fun x y => x.1 ≠ y.1 ∧ ¬ conf x y
      symm := ⟨fun x y h => ⟨h.1.symm, fun h' => h.2 (hsymm _ _ h')⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have h := multipartiteMinDegreeClique_holds r N hr hN G (fun x y h => h.1) ?_
  · rw [SimpleGraph.CliqueFree] at h
    push Not at h
    obtain ⟨s, hs⟩ := h
    have hinj : Set.InjOn Prod.fst (s : Set (Fin r × Fin N)) := by
      intro x hx y hy e
      by_contra hne
      exact (hs.isClique hx hy hne).1 e
    have himg : s.image Prod.fst = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn hinj, hs.card_eq, Fintype.card_fin]
    have hex : ∀ i : Fin r, ∃ x ∈ s, x.1 = i := fun i => by
      have := mem_univ i
      rw [← himg, mem_image] at this
      exact this
    choose x hx hxi using hex
    refine ⟨fun i => (x i).2, fun i j hij hc => ?_⟩
    have hne : x i ≠ x j := fun e => hij (by rw [← hxi i, ← hxi j, e])
    have := (hs.isClique (hx i) (hx j) hne).2
    apply this
    have e1 : x i = (i, (x i).2) := Prod.ext (hxi i) rfl
    have e2 : x j = (j, (x j).2) := Prod.ext (hxi j) rfl
    rw [e1, e2]
    exact hc
  · intro v
    obtain ⟨S, hS, hSc⟩ := hdeg v
    have hsub : ((univ : Finset (Fin r × Fin N)).filter fun w => w.1 ≠ v.1) \ S ⊆
        univ.filter fun w => G.Adj v w := by
      intro w hw
      rw [mem_sdiff, mem_filter] at hw
      rw [mem_filter]
      exact ⟨mem_univ _, hw.1.2.symm, fun h => hw.2 (hSc w h)⟩
    have hset : (G.neighborSet v).ncard = (univ.filter fun w => G.Adj v w).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp
    have hcard : ((univ : Finset (Fin r × Fin N)).filter fun w => w.1 ≠ v.1).card + N = r * N := by
      have h1 : ((univ : Finset (Fin r × Fin N)).filter fun w => w.1 = v.1).card = N := by
        have : ((univ : Finset (Fin r × Fin N)).filter fun w => w.1 = v.1) =
            ({v.1} : Finset (Fin r)) ×ˢ (univ : Finset (Fin N)) := by
          ext ⟨w₁, w₂⟩; simp [eq_comm]
        rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r × Fin N)))
        (fun w => w.1 = v.1)
      rw [h1, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
      rw [← h2]; ring
    have h3 := le_card_sdiff S ((univ : Finset (Fin r × Fin N)).filter fun w => w.1 ≠ v.1)
    have h4 := card_le_card hsub
    rw [← hset] at h4
    have h5 : r * N ≤ (G.neighborSet v).ncard + S.card + N := by omega
    have h5' : (r : ℝ) * N ≤ (G.neighborSet v).ncard + S.card + N := by exact_mod_cast h5
    have hS' : 2 * (S.card : ℝ) ≤ N := by exact_mod_cast hS
    linarith

/-- Counting candidates by their positions. -/
private theorem red_cnt {V α : Type*} [DecidableEq V] (col : ℕ → V) (T q : ℕ) (v : V)
    (hq : ((range T).filter fun j => col j = v).card ≤ q) (S : Finset α) (P : α → ℕ)
    (hP : ∀ x ∈ S, 0 < P x ∧ 3 * P x < T) (hinj : Set.InjOn P S)
    (hS : ∀ x ∈ S, col (3 * P x) = v ∨ col (3 * P x - 1) = v) : S.card ≤ q := by
  classical
  refine le_trans ?_ hq
  refine card_le_card_of_injOn (fun x => if col (3 * P x) = v then 3 * P x else 3 * P x - 1)
    (fun x hx => ?_) ?_
  · have h1 := hP x hx
    have h2 := hS x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    split_ifs with h
    · exact ⟨h1.2, h⟩
    · exact ⟨by omega, h2.resolve_left h⟩
  · intro x hx y hy e
    have h1 := hP x hx
    have h2 := hP y hy
    refine hinj hx hy ?_
    simp only at e
    split_ifs at e <;> omega

/-- Cutting positions near the multiples of `3 * sg` with distinct colours next to the cuts. -/
private theorem red_cuts {V : Type*} [DecidableEq V] (col : ℕ → V) (N sg q : ℕ) (F : Finset V)
    (hF : F.card ≤ 3) (hq0 : 0 < q)
    (hq : ∀ v, ((range (3 * (N * sg))).filter fun j => col j = v).card ≤ q)
    (hcon : ∀ j, j + 1 < 3 * (N * sg) → col j = col (j + 1) → col j ∈ F) (hsg : 8 * q ≤ sg)
    (hN : 3 ≤ N) :
    ∃ δ : ℕ → ℕ, (∀ i, δ i < 8 * q) ∧ δ 0 = 0 ∧ δ N = 0 ∧
      (∀ i, 0 < i → i < N → ∀ x ≤ 1, col (3 * (i * sg + δ i) - x) ∉ F) ∧
      ∀ i j, 0 < i → i < N → 0 < j → j < N → ∀ x ≤ 1, ∀ y ≤ 1,
        col (3 * (i * sg + δ i) - x) = col (3 * (j * sg + δ j) - y) → i = j ∧ x = y := by
  classical
  -- positions of candidates
  have hpos : ∀ i d, 0 < i → i < N → d < 8 * q → 0 < i * sg + d ∧
      3 * (i * sg + d) < 3 * (N * sg) := by
    intro i d h1 h2 h3
    have e1 : 1 * sg ≤ i * sg := Nat.mul_le_mul_right _ h1
    have e2 : (i + 1) * sg ≤ N * sg := Nat.mul_le_mul_right _ h2
    rw [add_mul] at e2
    omega
  have hposinj : ∀ i d i' d', d < 8 * q → d' < 8 * q → i * sg + d = i' * sg + d' →
      i = i' ∧ d = d' := by
    intro i d i' d' h1 h2 h3
    have : i = i' := by
      rcases lt_trichotomy i i' with h | h | h
      · have : (i + 1) * sg ≤ i' * sg := Nat.mul_le_mul_right _ h
        rw [add_mul] at this; omega
      · exact h
      · have : (i' + 1) * sg ≤ i * sg := Nat.mul_le_mul_right _ h
        rw [add_mul] at this; omega
    subst this
    exact ⟨rfl, by omega⟩
  -- good offsets
  set Gd : ℕ → Finset ℕ := fun i => (range (8 * q)).filter fun d =>
    col (3 * (i * sg + d)) ∉ F ∧ col (3 * (i * sg + d) - 1) ∉ F with hGd
  have hGc : ∀ i, 0 < i → i < N → 4 * q ≤ (Gd i).card := by
    intro i h1 h2
    have hsub : range (8 * q) \ Gd i ⊆ F.biUnion fun v => (range (8 * q)).filter fun d =>
        col (3 * (i * sg + d)) = v ∨ col (3 * (i * sg + d) - 1) = v := by
      intro d hd
      rw [mem_sdiff, hGd, mem_filter] at hd
      have : col (3 * (i * sg + d)) ∈ F ∨ col (3 * (i * sg + d) - 1) ∈ F := by
        by_contra hc
        rw [not_or] at hc
        exact hd.2 ⟨hd.1, hc⟩
      rw [mem_biUnion]
      rcases this with h | h
      · exact ⟨_, h, mem_filter.2 ⟨hd.1, Or.inl rfl⟩⟩
      · exact ⟨_, h, mem_filter.2 ⟨hd.1, Or.inr rfl⟩⟩
    have hb : ∀ v ∈ F, ((range (8 * q)).filter fun d =>
        col (3 * (i * sg + d)) = v ∨ col (3 * (i * sg + d) - 1) = v).card ≤ q := by
      intro v _
      refine red_cnt col _ q v (hq v) _ (fun d => i * sg + d) ?_ ?_ ?_
      · intro d hd
        exact hpos i d h1 h2 (mem_range.1 (mem_filter.1 hd).1)
      · intro d _ d' _ e
        simpa using e
      · intro d hd
        exact (mem_filter.1 hd).2
    have h3 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hb)
    have h4 := le_card_sdiff (Gd i) (range (8 * q))
    rw [card_range] at h4
    have h5 : F.card * q ≤ 3 * q := Nat.mul_le_mul_right _ hF
    omega
  -- enumerate `4 q` good offsets in every window
  have hen : ∀ i : Fin (N - 1), ∃ o : Fin (4 * q) → ℕ, Function.Injective o ∧
      ∀ a, o a ∈ Gd (i.1 + 1) := by
    intro i
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hGc (i.1 + 1) (by omega) (by omega))
    refine ⟨fun a => S.orderEmbOfFin hSc a, (S.orderEmbOfFin hSc).injective, fun a => ?_⟩
    exact hS (S.orderEmbOfFin_mem hSc a)
  choose o ho1 ho2 using hen
  have ho3 : ∀ i a, o i a < 8 * q := fun i a => mem_range.1 (mem_filter.1 (ho2 i a)).1
  set P : Fin (N - 1) × Fin (4 * q) → ℕ := fun w => (w.1.1 + 1) * sg + o w.1 w.2 with hPd
  have hPinj : Function.Injective P := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    obtain ⟨h1, h2⟩ := hposinj _ _ _ _ (ho3 i a) (ho3 j b) e
    have h1' : i = j := Fin.ext (Nat.succ_injective h1)
    subst h1'
    rw [ho1 i h2]
  have hPpos : ∀ w, 0 < P w ∧ 3 * P w < 3 * (N * sg) := fun w =>
    hpos _ _ (by omega) (by omega) (ho3 _ _)
  obtain ⟨f, hf⟩ := red_transversal (N - 1) (4 * q) (by omega) (by omega)
    (fun v w => ∃ x ≤ 1, ∃ y ≤ 1, col (3 * P v - x) = col (3 * P w - y))
    (fun v w ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.symm⟩) (fun v => by
      set S : V → Finset (Fin (N - 1) × Fin (4 * q)) := fun u => univ.filter fun w =>
        col (3 * P w) = u ∨ col (3 * P w - 1) = u with hS
      have hSc : ∀ u, (S u).card ≤ q := fun u =>
        red_cnt col _ q u (hq u) _ P (fun w _ => hPpos w) (fun _ _ _ _ e => hPinj e)
          fun w hw => (mem_filter.1 hw).2
      refine ⟨S (col (3 * P v)) ∪ S (col (3 * P v - 1)), ?_, ?_⟩
      · have := card_union_le (S (col (3 * P v))) (S (col (3 * P v - 1)))
        have := hSc (col (3 * P v))
        have := hSc (col (3 * P v - 1))
        omega
      · rintro w ⟨x, hx, y, hy, h⟩
        have hy' : ∀ u, col (3 * P w - y) = u → w ∈ S u := by
          intro u hu
          rw [hS, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with rfl | rfl
          · exact Or.inl hu
          · exact Or.inr hu
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
        · exact mem_union_left _ (hy' _ h.symm)
        · exact mem_union_right _ (hy' _ h.symm))
  set δ : ℕ → ℕ := fun i => if h : 0 < i ∧ i < N then
    o ⟨i - 1, by omega⟩ (f ⟨i - 1, by omega⟩) else 0 with hδ
  have hδi : ∀ i, 0 < i → i < N → ∃ i' : Fin (N - 1), i'.1 + 1 = i ∧ δ i = o i' (f i') := by
    intro i h1 h2
    refine ⟨⟨i - 1, by omega⟩, by simp only; omega, ?_⟩
    simp only [hδ, h1, h2, and_self, dite_true]
  have hgood : ∀ i, 0 < i → i < N → ∀ x ≤ 1, col (3 * (i * sg + δ i) - x) ∉ F := by
    intro i h1 h2 x hx
    obtain ⟨i', rfl, h⟩ := hδi i h1 h2
    have := (mem_filter.1 (ho2 i' (f i'))).2
    rw [h]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · exact this.1
    · exact this.2
  refine ⟨δ, fun i => ?_, by simp [hδ], by simp [hδ], hgood, ?_⟩
  · by_cases h : 0 < i ∧ i < N
    · obtain ⟨i', -, h'⟩ := hδi i h.1 h.2
      rw [h']; exact ho3 _ _
    · simp only [hδ, h, dite_false]; omega
  · intro i j hi hi' hj hj' x hx y hy e
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hxy
      have hp : 0 < i * sg + δ i := by
        have : 1 * sg ≤ i * sg := Nat.mul_le_mul_right _ hi
        omega
      have hp2 : 3 * (i * sg + δ i) < 3 * (N * sg) := by
        obtain ⟨i', rfl, h'⟩ := hδi i hi hi'
        rw [h']; exact (hPpos (i', f i')).2
      have key : col (3 * (i * sg + δ i) - 1) = col (3 * (i * sg + δ i) - 1 + 1) := by
        have : 3 * (i * sg + δ i) - 1 + 1 = 3 * (i * sg + δ i) - 0 := by omega
        rw [this]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with rfl | rfl
        · exact absurd rfl hxy
        · exact e.symm
        · exact e
        · exact absurd rfl hxy
      exact hgood i hi hi' 1 le_rfl (hcon _ (by omega) key)
    · obtain ⟨i', rfl, h1⟩ := hδi i hi hi'
      obtain ⟨j', rfl, h2⟩ := hδi j hj hj'
      rw [h1, h2] at e
      exact absurd ⟨x, hx, y, hy, e⟩ (hf i' j' fun h => hij (by rw [h]))
end ReduceBPart

/-! ### Pieces with distinct centres -/

section ReduceCPart
open Finset

private theorem red_chain {V : Type*} {R : V → V → Prop} (pt : ℕ → V) (y : V) (n : ℕ) :
    ∀ (s : ℕ) (x : V), R x (pt s) → (∀ j, s ≤ j → j < s + n → R (pt j) (pt (j + 1))) →
      R (pt (s + n)) y → (x :: ((List.range' s (n + 1)).map pt ++ [y])).IsChain R := by
  induction n with
  | zero =>
    intro s x h1 _ h3
    simpa using ⟨h1, h3⟩
  | succ n ih =>
    intro s x h1 h2 h3
    rw [List.range'_succ, List.map_cons, List.cons_append, List.isChain_cons_cons]
    refine ⟨h1, ih (s + 1) (pt s) (h2 s le_rfl (by omega))
      (fun j hj hj' => h2 j (by omega) (by omega)) ?_⟩
    rw [show s + 1 + n = s + (n + 1) by ring]
    exact h3

/-- Cutting a path with coloured vertices into pieces. -/
private theorem red_pieces_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V} (pt : ℕ → V)
    (N sg q e n : ℕ) (hn : n = 3 * (N * sg) + e)
    (hinj : ∀ i < n, ∀ j < n, pt i = pt j → i = j)
    (hadj : ∀ j, j + 1 < n → G.Adj (pt j) (pt (j + 1)))
    (col : ℕ → V) (F₀ : Finset V) (hF₀ : F₀.card ≤ 1)
    (hcon : ∀ j, j + 1 < n → col j = col (j + 1) → col j ∈ F₀)
    (h0 : col 0 ∉ F₀) (h1 : col (n - 1) ∉ F₀) (h01 : col 0 ≠ col (n - 1))
    (hstar : ∀ j < n, col j ∉ F₀ → G.Adj (col j) (pt j))
    (hq0 : 0 < q) (hq : ∀ v, ((range n).filter fun j => col j = v).card ≤ q)
    (hsg : 8 * q ≤ sg) (hN : 3 ≤ N) :
    ∃ (P : Fin N → List V) (f g : Fin N → V) (δ : ℕ → ℕ), (∀ i, δ i < 8 * q) ∧
      (∀ i, (P i).length + 3 * δ i = 3 * sg + 3 * δ (i + 1) + if i.1 + 1 = N then e else 0) ∧
      (∀ i, (f i :: (P i ++ [g i])).IsChain G.Adj) ∧ (∀ i, (P i).Nodup) ∧
      (∀ i j, i ≠ j → (P i).Disjoint (P j)) ∧ Function.Injective (Sum.elim f g) ∧
      (∀ i, ∃ j < n, col j ∉ F₀ ∧ f i = col j) ∧ (∀ i, ∃ j < n, col j ∉ F₀ ∧ g i = col j) ∧
      (∀ i, ∀ z ∈ P i, ∃ j < n, z = pt j) ∧ ∀ j < n, ∃ i, pt j ∈ P i := by
  classical
  have hF : (insert (col 0) (insert (col (n - 1)) F₀)).card ≤ 3 := by
    have a1 := card_insert_le (col 0) (insert (col (n - 1)) F₀)
    have a2 := card_insert_le (col (n - 1)) F₀
    omega
  obtain ⟨δ, d1, d2, d3, d4, d5⟩ := red_cuts col N sg q _ hF hq0 (fun v => le_trans
      (card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))) (hq v))
    (fun j hj hj' => by
      have := hcon j (by omega) hj'
      simp [this]) hsg hN
  have hN0 : 0 < N := by omega
  -- the cutting positions
  set b : ℕ → ℕ := fun i => if i = N then n else 3 * (i * sg + δ i) with hb
  have b0 : b 0 = 0 := by simp [hb, d2, hN0.ne]
  have bN : b N = n := by simp [hb]
  have bi : ∀ i, i < N → b i = 3 * (i * sg + δ i) := fun i hi => by simp [hb, hi.ne]
  have blen : ∀ i, i < N → b (i + 1) + 3 * δ i =
      b i + 3 * sg + 3 * δ (i + 1) + if i + 1 = N then e else 0 := by
    intro i hi
    rw [bi i hi]
    by_cases h : i + 1 = N
    · subst h
      simp only [bN, hn, d3, ite_true]
      ring
    · rw [bi (i + 1) (by omega)]
      simp only [h, ite_false]
      ring
  have blt : ∀ i, i < N → b i < b (i + 1) := by
    intro i hi
    have h1 := blen i hi
    have h2 := d1 i
    omega
  have bmono : ∀ i j, i ≤ j → j ≤ N → b i ≤ b j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (blt j (by omega)).le
  have hble : ∀ i, i ≤ N → b i ≤ n := fun i hi => bN ▸ bmono i N hi le_rfl
  have hmem : ∀ (i : Fin N) z, z ∈ (List.range' (b i) (b (i + 1) - b i)).map pt ↔
      ∃ j, b i ≤ j ∧ j < b (i + 1) ∧ z = pt j := by
    intro i z
    have := blt i i.2
    simp only [List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj.1, by omega, rfl⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
  -- colours of the ends
  have hfst : ∀ i : Fin N, b i = 0 ∧ i.1 = 0 ∨ (0 < i.1 ∧ b i = 3 * (i * sg + δ i) - 0) := by
    intro i
    rcases Nat.eq_zero_or_pos i.1 with h | h
    · exact Or.inl ⟨by rw [h, b0], h⟩
    · exact Or.inr ⟨h, bi i i.2⟩
  have hlst : ∀ i : Fin N, b (i + 1) - 1 = n - 1 ∧ i.1 + 1 = N ∨
      (i.1 + 1 < N ∧ b (i + 1) - 1 = 3 * ((i.1 + 1) * sg + δ (i + 1)) - 1) := by
    intro i
    by_cases h : i.1 + 1 = N
    · exact Or.inl ⟨by rw [h, bN], h⟩
    · exact Or.inr ⟨by omega, by rw [bi _ (by omega)]⟩
  have hnot : ∀ i, 0 < i → i < N → ∀ x ≤ 1, col (3 * (i * sg + δ i) - x) ≠ col 0 ∧
      col (3 * (i * sg + δ i) - x) ≠ col (n - 1) ∧ col (3 * (i * sg + δ i) - x) ∉ F₀ := by
    intro i h1 h2 x hx
    have := d4 i h1 h2 x hx
    simp only [mem_insert, not_or] at this
    exact this
  refine ⟨fun i => (List.range' (b i) (b (i + 1) - b i)).map pt, fun i => col (b i),
    fun i => col (b (i + 1) - 1), δ, d1, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_,
    fun i => ?_, fun i => ?_, fun i z hz => ?_, fun j hj => ?_⟩
  · have h1 := blen i i.2
    have h2 := blt i i.2
    rw [List.length_map, List.length_range']
    omega
  · have h2 := blt i i.2
    have h3 := hble (i + 1) i.2
    obtain ⟨m, hm⟩ : ∃ m, b (i + 1) = b i + m + 1 := ⟨b (i + 1) - b i - 1, by omega⟩
    have e1 : b (i + 1) - b i = m + 1 := by omega
    have e2 : b (i + 1) - 1 = b i + m := by omega
    simp only [e1, e2]
    refine red_chain pt _ m _ _ (hstar _ (by omega) ?_) (fun j _ hj => hadj j (by omega))
      (hstar _ (by omega) ?_).symm
    · rcases hfst i with h | h
      · rw [h.1]; exact h0
      · rw [h.2]; exact (hnot i h.1 i.2 0 (by omega)).2.2
    · rw [← e2]
      rcases hlst i with h | h
      · rw [h.1]; exact h1
      · rw [h.2]; exact (hnot _ (by omega) h.1 1 le_rfl).2.2
  · have h3 := hble (i + 1) i.2
    have h2 := blt i i.2
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    rw [List.mem_range'_1] at hx hy
    exact hinj x (by omega) y (by omega) hxy
  · intro i j hij z hz1 hz2
    rw [hmem] at hz1 hz2
    obtain ⟨x, hx1, hx2, rfl⟩ := hz1
    obtain ⟨y, hy1, hy2, h⟩ := hz2
    have h3 := hble (i + 1) i.2
    have h4 := hble (j + 1) j.2
    have := hinj x (by omega) y (by omega) h
    subst this
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.1 ≠ j.1) with h | h
    · have := bmono (i + 1) j h j.2.le
      omega
    · have := bmono (j + 1) i h i.2.le
      omega
  · -- the ends are distinct
    have hff : ∀ i j : Fin N, col (b i) = col (b j) → i = j := by
      intro i j h
      rcases hfst i with hi | hi <;> rcases hfst j with hj | hj
      · exact Fin.ext (by omega)
      · rw [hi.1, hj.2] at h
        exact absurd h.symm (hnot j hj.1 j.2 0 (by omega)).1
      · rw [hj.1, hi.2] at h
        exact absurd h (hnot i hi.1 i.2 0 (by omega)).1
      · rw [hi.2, hj.2] at h
        exact Fin.ext (d5 i j hi.1 i.2 hj.1 j.2 0 (by omega) 0 (by omega) h).1
    have hgg : ∀ i j : Fin N, col (b (i + 1) - 1) = col (b (j + 1) - 1) → i = j := by
      intro i j h
      rcases hlst i with hi | hi <;> rcases hlst j with hj | hj
      · exact Fin.ext (by omega)
      · rw [hi.1, hj.2] at h
        exact absurd h.symm (hnot _ (by omega) hj.1 1 le_rfl).2.1
      · rw [hj.1, hi.2] at h
        exact absurd h (hnot _ (by omega) hi.1 1 le_rfl).2.1
      · rw [hi.2, hj.2] at h
        have := (d5 _ _ (by omega) hi.1 (by omega) hj.1 1 le_rfl 1 le_rfl h).1
        exact Fin.ext (by omega)
    have hfg : ∀ i j : Fin N, col (b i) ≠ col (b (j + 1) - 1) := by
      intro i j h
      rcases hfst i with hi | hi <;> rcases hlst j with hj | hj
      · rw [hi.1, hj.1] at h
        exact h01 h
      · rw [hi.1, hj.2] at h
        exact (hnot _ (by omega) hj.1 1 le_rfl).1 h.symm
      · rw [hj.1, hi.2] at h
        exact (hnot i hi.1 i.2 0 (by omega)).2.1 h
      · rw [hi.2, hj.2] at h
        have := (d5 _ _ hi.1 i.2 (by omega) hj.1 0 (by omega) 1 le_rfl h).2
        omega
    rintro (i | i) (j | j) h
    · rw [hff i j h]
    · exact absurd h (hfg i j)
    · exact absurd h.symm (hfg j i)
    · rw [hgg i j h]
  · have h2 := blt i i.2
    have h3 := hble (i + 1) i.2
    refine ⟨b i, by omega, ?_, rfl⟩
    rcases hfst i with h | h
    · rw [h.1]; exact h0
    · rw [h.2]; exact (hnot i h.1 i.2 0 (by omega)).2.2
  · have h2 := blt i i.2
    have h3 := hble (i + 1) i.2
    refine ⟨b (i + 1) - 1, by omega, ?_, rfl⟩
    rcases hlst i with h | h
    · rw [h.1]; exact h1
    · rw [h.2]; exact (hnot _ (by omega) h.1 1 le_rfl).2.2
  · have h3 := hble (i + 1) i.2
    obtain ⟨j, hj1, hj2, rfl⟩ := (hmem i z).1 hz
    exact ⟨j, by omega, rfl⟩
  · have hex : ∃ i, j < b (i + 1) := ⟨N - 1, by rw [show N - 1 + 1 = N by omega, bN]; exact hj⟩
    have hs := Nat.find_spec hex
    have hlt : Nat.find hex < N := by
      by_contra hc
      have := Nat.find_min hex (m := N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega, bN] at this
      exact this hj
    refine ⟨⟨Nat.find hex, hlt⟩, (hmem _ _).2 ⟨j, ?_, hs, rfl⟩⟩
    simp only
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, b0]; omega
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega

/-- A spanning path between different star classes is cut into pieces whose ends have distinct star
centres. If both ends of the path have the same centre `a`, then `a` closes it to a cycle, which is
opened elsewhere (`e = 1`). -/
private theorem red_pieces {V : Type*} [DecidableEq V] {G : SimpleGraph V} {cls cen : V → V}
    {Z Hits : Finset V} {N sg q : ℕ} (hH : HamOn (cut cls G) Z) (hZ : Z.card = 3 * (N * sg))
    (hcen : ∀ x ∈ Z, cen x ∈ Hits ∧ G.Adj (cen x) x) (hdis : Disjoint Hits Z)
    (hcls : ∀ x ∈ Z, ∀ y ∈ Z, cen x = cen y → cls x = cls y)
    (hq : ∀ v, (Z.filter fun x => cen x = v).card ≤ q) (hsg : 8 * (q + 1) ≤ sg) (hN : 3 ≤ N) :
    ∃ (e : ℕ) (P : Fin N → List V) (f g : Fin N → V) (δ : ℕ → ℕ), e ≤ 1 ∧
      (∀ i, δ i < 8 * (q + 1)) ∧
      (∀ i, (P i).length + 3 * δ i = 3 * sg + 3 * δ (i + 1) + if i.1 + 1 = N then e else 0) ∧
      (∀ i, (f i :: (P i ++ [g i])).IsChain G.Adj) ∧ (∀ i, (P i).Nodup) ∧
      (∀ i j, i ≠ j → (P i).Disjoint (P j)) ∧ Function.Injective (Sum.elim f g) ∧
      (∀ i, f i ∈ Hits ∧ g i ∈ Hits) ∧ (∀ i, ∀ z ∈ P i, z ∈ Z ∨ z ∈ Hits) ∧
      (∀ i j, f i ∉ P j ∧ g i ∉ P j) ∧ ∀ z ∈ Z, ∃ i, z ∈ P i := by
  classical
  obtain ⟨l, hl, hlZ, hlc⟩ := hH
  have hNsg : 3 * sg ≤ N * sg := Nat.mul_le_mul_right _ hN
  have hln : l.length = 3 * (N * sg) := by
    rw [← hZ, ← hlZ, List.toFinset_card_of_nodup hl]
  obtain ⟨z₀, hz₀⟩ : Z.Nonempty := card_pos.1 (by omega)
  set n₀ := 3 * (N * sg) with hn₀
  set pt : ℕ → V := fun j => l.getD j z₀ with hpt
  have hptg : ∀ j (hj : j < n₀), pt j = l[j]'(hln ▸ hj) := fun j hj => by
    rw [hpt]
    simp [List.getD, hln ▸ hj]
  have hptZ : ∀ j < n₀, pt j ∈ Z := fun j hj => by
    rw [hptg j hj, ← hlZ, List.mem_toFinset]
    exact List.getElem_mem _
  have hptS : ∀ z ∈ Z, ∃ j < n₀, z = pt j := fun z hz => by
    rw [← hlZ, List.mem_toFinset, List.mem_iff_getElem] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact ⟨j, hln ▸ hj, (hptg j (hln ▸ hj)).symm⟩
  have hptI : ∀ i < n₀, ∀ j < n₀, pt i = pt j → i = j := fun i hi j hj h => by
    rw [hptg i hi, hptg j hj] at h
    exact (List.Nodup.getElem_inj_iff hl).1 h
  have hptA : ∀ j, j + 1 < n₀ → (cut cls G).Adj (pt j) (pt (j + 1)) := fun j hj => by
    rw [hptg j (by omega), hptg (j + 1) hj]
    exact List.isChain_iff_getElem.1 hlc j (by omega)
  have hptC : ∀ j, j + 1 < n₀ → cen (pt j) ≠ cen (pt (j + 1)) := fun j hj h =>
    (hptA j hj).2 (hcls _ (hptZ _ (by omega)) _ (hptZ _ hj) h)
  have hHZ : ∀ x ∈ Hits, x ∉ Z := fun x hx hx' => disjoint_left.1 hdis hx hx'
  by_cases hends : cen (pt 0) = cen (pt (n₀ - 1))
  · -- close the path to a cycle through the common centre
    set a := cen (pt 0) with ha
    have haH : a ∈ Hits := (hcen _ (hptZ 0 (by omega))).1
    have haZ : ∀ j < n₀, pt j ≠ a := fun j hj h => hHZ a haH (h ▸ hptZ j hj)
    obtain ⟨x, hx0, hxn, hx1, hx2⟩ : ∃ x, 0 < x ∧ x < n₀ ∧ cen (pt (x - 1)) ≠ a ∧
        cen (pt x) ≠ a := by
      by_contra hcon
      push Not at hcon
      have := red_cnt (fun j => cen (pt j)) n₀ q a (le_trans (card_le_card_of_injOn pt
          (fun j hj => by
            rw [mem_coe, mem_filter, mem_range] at hj
            rw [mem_coe, mem_filter]
            exact ⟨hptZ j hj.1, hj.2⟩)
          (fun i hi j hj h => by
            rw [mem_coe, mem_filter, mem_range] at hi hj
            exact hptI i hi.1 j hj.1 h)) (hq a))
        (Finset.Ico 1 (N * sg)) (fun c => c) (fun c hc => by
          rw [mem_Ico] at hc; omega) (fun _ _ _ _ h => h) (fun c hc => by
          rw [mem_Ico] at hc
          by_cases h : cen (pt (3 * c - 1)) = a
          · exact Or.inr h
          · exact Or.inl (hcon (3 * c) (by omega) (by omega) h))
      rw [Nat.card_Ico] at this
      omega
    set pt' : ℕ → V := fun j => if j < n₀ - x then pt (x + j) else
      if j = n₀ - x then a else pt (j - (n₀ - x) - 1) with hpt'
    set col : ℕ → V := fun j => if j < n₀ - x then cen (pt (x + j)) else
      if j = n₀ - x then a else cen (pt (j - (n₀ - x) - 1)) with hcol
    have hcp : ∀ j < n₀ + 1, (pt' j = a ∧ col j = a) ∨ (pt' j ∈ Z ∧ col j = cen (pt' j)) := by
      intro j hj
      simp only [hpt', hcol]
      split_ifs with h1 h2
      · exact Or.inr ⟨hptZ _ (by omega), rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hptZ _ (by omega), rfl⟩
    have hinj' : ∀ i < n₀ + 1, ∀ j < n₀ + 1, pt' i = pt' j → i = j := by
      intro i hi j hj h
      simp only [hpt'] at h
      split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
      · have := hptI _ (by omega) _ (by omega) h; omega
      · exact absurd h (haZ _ (by omega))
      · have := hptI _ (by omega) _ (by omega) h; omega
      · exact absurd h.symm (haZ _ (by omega))
      · omega
      · exact absurd h.symm (haZ _ (by omega))
      · have := hptI _ (by omega) _ (by omega) h; omega
      · exact absurd h (haZ _ (by omega))
      · have := hptI _ (by omega) _ (by omega) h; omega
    have hadj' : ∀ j, j + 1 < n₀ + 1 → G.Adj (pt' j) (pt' (j + 1)) := by
      intro j hj
      simp only [hpt']
      split_ifs with h1 h2 h3 h4 h5 h6 h7
      · exact (hptA (x + j) (by omega)).1
      · have e : x + j = n₀ - 1 := by omega
        rw [e, hends]
        exact (hcen _ (hptZ _ (by omega))).2.symm
      · omega
      · omega
      · omega
      · rw [show j + 1 - (n₀ - x) - 1 = 0 by omega]
        exact (hcen _ (hptZ _ (by omega))).2
      · omega
      · omega
      · rw [show j + 1 - (n₀ - x) - 1 = j - (n₀ - x) - 1 + 1 by omega]
        exact (hptA _ (by omega)).1
    have hcon' : ∀ j, j + 1 < n₀ + 1 → col j = col (j + 1) → col j ∈ ({a} : Finset V) := by
      intro j hj h
      rw [mem_singleton]
      simp only [hcol] at h ⊢
      split_ifs at h ⊢ with h1 h2 h3 h4 h5 h6 h7
      · exact absurd h (hptC (x + j) (by omega))
      · exact h
      · omega
      · rfl
      · rfl
      · rfl
      · omega
      · omega
      · rw [show j + 1 - (n₀ - x) - 1 = j - (n₀ - x) - 1 + 1 by omega] at h
        exact absurd h (hptC _ (by omega))
    have c0 : col 0 = cen (pt x) := by
      simp only [hcol, show 0 < n₀ - x by omega, ite_true, add_zero]
    have c1 : col (n₀ + 1 - 1) = cen (pt (x - 1)) := by
      simp only [hcol, show ¬ n₀ + 1 - 1 < n₀ - x by omega, show ¬ n₀ + 1 - 1 = n₀ - x by omega,
        ite_false, show n₀ + 1 - 1 - (n₀ - x) - 1 = x - 1 by omega]
    obtain ⟨P, f, g, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := red_pieces_aux (G := G) pt' N sg
      (q + 1) 1 (n₀ + 1) rfl hinj' hadj' col {a} (by simp) hcon' (by rw [c0]; simpa using hx2)
      (by rw [c1]; simpa using hx1) (by
        rw [c0, c1]
        have := hptC (x - 1) (by omega)
        rw [show x - 1 + 1 = x by omega] at this
        exact this.symm) (fun j hj hja => by
          rcases hcp j hj with h | h
          · exact absurd (mem_singleton.2 h.2) hja
          · rw [h.2]; exact (hcen _ h.1).2) (by omega) (fun v => by
          refine le_trans (card_le_card_of_injOn pt' (t := insert a (Z.filter fun x => cen x = v))
            (fun j hj => ?_) fun i hi j hj h => ?_) ((card_insert_le _ _).trans
              (Nat.succ_le_succ (hq v)))
          · rw [mem_coe, mem_filter, mem_range] at hj
            rw [mem_coe, mem_insert, mem_filter]
            rcases hcp j hj.1 with h | h
            · exact Or.inl h.1
            · exact Or.inr ⟨h.1, by rw [← h.2, hj.2]⟩
          · rw [mem_coe, mem_filter, mem_range] at hi hj
            exact hinj' i hi.1 j hj.1 h) hsg hN
    have hcH : ∀ j < n₀ + 1, col j ∉ ({a} : Finset V) → col j ∈ Hits ∧ col j ≠ a := by
      intro j hj hja
      rcases hcp j hj with h | h
      · exact absurd (mem_singleton.2 h.2) hja
      · exact ⟨by rw [h.2]; exact (hcen _ h.1).1, fun h' => hja (mem_singleton.2 h')⟩
    have hPm : ∀ i, ∀ z ∈ P i, z ∈ Z ∨ z = a := by
      intro i z hz
      obtain ⟨j, hj, rfl⟩ := h9 i z hz
      rcases hcp j hj with h | h
      · exact Or.inr h.1
      · exact Or.inl h.1
    refine ⟨1, P, f, g, δ, le_rfl, h1, h2, h3, h4, h5, h6, fun i => ⟨?_, ?_⟩, fun i z hz => ?_,
      fun i j => ⟨?_, ?_⟩, fun z hz => ?_⟩
    · obtain ⟨j, hj, hj', e⟩ := h7 i
      rw [e]; exact (hcH j hj hj').1
    · obtain ⟨j, hj, hj', e⟩ := h8 i
      rw [e]; exact (hcH j hj hj').1
    · rcases hPm i z hz with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ haH)
    · obtain ⟨k, hk, hk', e⟩ := h7 i
      intro h
      rw [e] at h
      rcases hPm j _ h with h | h
      · exact hHZ _ (hcH k hk hk').1 h
      · exact (hcH k hk hk').2 h
    · obtain ⟨k, hk, hk', e⟩ := h8 i
      intro h
      rw [e] at h
      rcases hPm j _ h with h | h
      · exact hHZ _ (hcH k hk hk').1 h
      · exact (hcH k hk hk').2 h
    · obtain ⟨j, hj, rfl⟩ := hptS z hz
      by_cases hjx : x ≤ j
      · obtain ⟨i, hi⟩ := h10 (j - x) (by omega)
        refine ⟨i, ?_⟩
        have : pt' (j - x) = pt j := by
          simp only [hpt', show j - x < n₀ - x by omega, ite_true, show x + (j - x) = j by omega]
        rwa [this] at hi
      · obtain ⟨i, hi⟩ := h10 (j + (n₀ - x) + 1) (by omega)
        refine ⟨i, ?_⟩
        have : pt' (j + (n₀ - x) + 1) = pt j := by
          simp only [hpt', show ¬ j + (n₀ - x) + 1 < n₀ - x by omega,
            show ¬ j + (n₀ - x) + 1 = n₀ - x by omega, ite_false,
            show j + (n₀ - x) + 1 - (n₀ - x) - 1 = j by omega]
        rwa [this] at hi
  · obtain ⟨P, f, g, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := red_pieces_aux (G := G) pt N sg
      (q + 1) 0 n₀ rfl hptI (fun j hj => (hptA j hj).1) (fun j => cen (pt j)) ∅ (by simp)
      (fun j hj h => absurd h (hptC j hj)) (by simp) (by simp) hends
      (fun j hj _ => (hcen _ (hptZ j hj)).2) (by omega) (fun v => by
        refine le_trans (card_le_card_of_injOn pt (t := Z.filter fun x => cen x = v)
          (fun j hj => ?_) fun i hi j hj h => ?_) ((hq v).trans (Nat.le_succ _))
        · rw [mem_coe, mem_filter, mem_range] at hj
          rw [mem_coe, mem_filter]
          exact ⟨hptZ j hj.1, hj.2⟩
        · rw [mem_coe, mem_filter, mem_range] at hi hj
          exact hptI i hi.1 j hj.1 h) hsg hN
    have hf : ∀ i, f i ∈ Hits := fun i => by
      obtain ⟨j, hj, -, e⟩ := h7 i
      rw [e]; exact (hcen _ (hptZ j hj)).1
    have hg : ∀ i, g i ∈ Hits := fun i => by
      obtain ⟨j, hj, -, e⟩ := h8 i
      rw [e]; exact (hcen _ (hptZ j hj)).1
    have hPm : ∀ i, ∀ z ∈ P i, z ∈ Z := fun i z hz => by
      obtain ⟨j, hj, rfl⟩ := h9 i z hz
      exact hptZ j hj
    refine ⟨0, P, f, g, δ, by omega, h1, h2, h3, h4, h5, h6, fun i => ⟨hf i, hg i⟩,
      fun i z hz => Or.inl (hPm i z hz), fun i j => ⟨fun h => hHZ _ (hf i) (hPm j _ h),
        fun h => hHZ _ (hg i) (hPm j _ h)⟩, fun z hz => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hptS z hz
    exact h10 j hj
end ReduceCPart

/-! ### Routes through the reservoir -/

section ReduceDPart
open Finset

private theorem red_route_trans {V : Type*} {G : SimpleGraph V} {x y z : V} {m₁ m₂ : List V}
    (h₁ : Route G x y m₁) (h₂ : Route G y z m₂) : Route G x z (m₁ ++ y :: m₂) := by
  unfold Route at *
  induction m₁ generalizing x with
  | nil =>
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at h₁
    simp only [List.nil_append, List.cons_append, List.isChain_cons_cons]
    exact ⟨h₁, h₂⟩
  | cons w m₁ ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2⟩

/-- Routes for the reservoir tasks: cut the path spanning `Z` into pieces, and join the star
centres of their ends to the ends `u i`, `v i` of the tasks through the gadget. -/
private theorem red_res {V : Type*} [DecidableEq V] {G G' : SimpleGraph V} (hGG' : G ≤ G')
    {cls cen π : V → V} {Z Hits A S T : Finset V} {N sg q h m T₀ κ : ℕ} {u v : Fin N → V}
    (hlink : ∀ (N : ℕ) (u v : Fin N → V), (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
      Function.Injective (Sum.elim u v) → ∀ q : Fin N → ℕ, (∀ i, 2 * h ≤ q i) →
      ∑ i, q i + 96 * m ≤ A.card →
      ∃ mid : Fin N → List V, RouteSys G u v mid ∧ (∀ i, (mid i).length = 3 * q i + 2) ∧
        ∀ i, ∀ z ∈ mid i, z ∈ T)
    (hH : HamOn (cut cls G') Z) (hZ : Z.card = 3 * (N * sg))
    (hcen : ∀ x ∈ Z, cen x ∈ Hits ∧ G.Adj (cen x) x)
    (hcls : ∀ x ∈ Z, ∀ y ∈ Z, cen x = cen y → cls x = cls y)
    (hq : ∀ v, (Z.filter fun x => cen x = v).card ≤ q) (hsg : 8 * (q + 1) ≤ sg) (hN : 3 ≤ N)
    (hHS : Hits ⊆ S) (hZS : Disjoint Z S) (hZT : Disjoint Z T) (hST : Disjoint S T)
    (hu : ∀ i, u i ∈ S \ Hits ∧ π (u i) ∈ S \ Hits ∧ G.Adj (u i) (π (u i)))
    (hv : ∀ i, v i ∈ S \ Hits ∧ π (v i) ∈ S \ Hits ∧ G.Adj (v i) (π (v i)))
    (huv : Function.Injective (Sum.elim u v))
    (hπ : Function.Injective (Sum.elim (fun i => π (u i)) (fun i => π (v i))))
    (hπn : ∀ x y, Sum.elim u v x ≠ π (Sum.elim u v y))
    (hT₀ : 2 * h + 2 + 4 * (q + 1) ≤ T₀) (hκ : κ = 3 * sg + 6 * T₀)
    (hroom : 4 * (N * T₀) + 96 * m ≤ A.card) :
    ∃ mid : Fin N → List V, RouteSys G' u v mid ∧ (∀ i, (mid i).length = κ) ∧
      (∀ z ∈ Z, ∃ i, z ∈ mid i) ∧ ∀ i, ∀ z ∈ mid i, z ∈ Z ∨ z ∈ Hits ∨ z ∈ T ∨
        ∃ y, z = π (Sum.elim u v y) := by
  classical
  have hHZ : Disjoint Hits Z := (hZS.mono_right hHS).symm
  obtain ⟨e, P, f, g, δ, he, hδ, hPl, hPc, hPn, hPd, hfg, hfgH, hPm, hfgP, hPZ⟩ :=
    red_pieces hH hZ (fun x hx => ⟨(hcen x hx).1, hGG' (hcen x hx).2⟩) hHZ hcls hq hsg hN
  -- which tasks use the partners of their ends
  set fl : Fin N → ℕ := fun i => if i.1 + 1 = N then e else 0 with hfl
  have hfl1 : ∀ i, fl i ≤ 1 := fun i => by
    simp only [hfl]; split_ifs <;> omega
  set st : V → Fin N → V := fun x i => if fl i = 1 then π x else x with hst
  -- the links
  let lu : Fin N ⊕ Fin N → V := Sum.elim (fun i => st (u i) i) g
  let lv : Fin N ⊕ Fin N → V := Sum.elim f (fun i => st (v i) i)
  let lq : Fin N ⊕ Fin N → ℕ := Sum.elim (fun _ => 2 * h)
    (fun i => 2 * T₀ + δ i - (2 + fl i + 2 * h + δ (i + 1)))
  have hstS : ∀ x i, x ∈ S \ Hits → π x ∈ S \ Hits → st x i ∈ S \ Hits := by
    intro x i h1 h2
    simp only [hst]; split_ifs
    · exact h2
    · exact h1
  have hstu : ∀ x y : Fin N ⊕ Fin N, ∀ i j : Fin N,
      st (Sum.elim u v x) i = st (Sum.elim u v y) j → x = y := by
    intro x y i j hxy
    have hπ' : ∀ x y, π (Sum.elim u v x) = π (Sum.elim u v y) → x = y := by
      intro x y hxy
      refine hπ ?_
      rcases x with x | x <;> rcases y with y | y <;> exact hxy
    simp only [hst] at hxy
    split_ifs at hxy
    · exact hπ' x y hxy
    · exact absurd hxy.symm (hπn y x)
    · exact absurd hxy (hπn x y)
    · exact huv hxy
  have hstu' : ∀ i j, st (u i) i ≠ st (v j) j := fun i j hh => by
    have := hstu (Sum.inl i) (Sum.inr j) i j hh
    simp at this
  have hnH : ∀ x i, x ∈ S \ Hits → π x ∈ S \ Hits → ∀ y ∈ Hits, st x i ≠ y :=
    fun x i h1 h2 y hy hh => (mem_sdiff.1 (hstS x i h1 h2)).2 (hh ▸ hy)
  have hff : Function.Injective f := fun i j hh => by
    simpa using @hfg (Sum.inl i) (Sum.inl j) hh
  have hgg : Function.Injective g := fun i j hh => by
    simpa using @hfg (Sum.inr i) (Sum.inr j) hh
  have hfg' : ∀ i j, f i ≠ g j := fun i j hh => by
    simpa using @hfg (Sum.inl i) (Sum.inr j) hh
  have hinj : Function.Injective (Sum.elim lu lv) := by
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hh
    · have := hstu (Sum.inl i) (Sum.inl j) i j hh
      rw [this]
    · exact absurd hh (hnH _ i (hu i).1 (hu i).2.1 _ (hfgH j).2)
    · exact absurd hh (hnH _ i (hu i).1 (hu i).2.1 _ (hfgH j).1)
    · exact absurd hh (hstu' i j)
    · exact absurd hh.symm (hnH _ j (hu j).1 (hu j).2.1 _ (hfgH i).2)
    · rw [hgg hh]
    · exact absurd hh.symm (hfg' j i)
    · exact absurd hh.symm (hnH _ j (hv j).1 (hv j).2.1 _ (hfgH i).2)
    · exact absurd hh.symm (hnH _ j (hu j).1 (hu j).2.1 _ (hfgH i).1)
    · exact absurd hh (hfg' i j)
    · rw [hff hh]
    · exact absurd hh.symm (hnH _ j (hv j).1 (hv j).2.1 _ (hfgH i).1)
    · exact absurd hh.symm (hstu' j i)
    · exact absurd hh (hnH _ i (hv i).1 (hv i).2.1 _ (hfgH j).2)
    · exact absurd hh (hnH _ i (hv i).1 (hv i).2.1 _ (hfgH j).1)
    · have := hstu (Sum.inr i) (Sum.inr j) i j hh
      rw [this]
  have hluS : ∀ x, lu x ∈ S := by
    rintro (i | i)
    · exact (mem_sdiff.1 (hstS _ i (hu i).1 (hu i).2.1)).1
    · exact hHS (hfgH i).2
  have hlvS : ∀ x, lv x ∈ S := by
    rintro (i | i)
    · exact hHS (hfgH i).1
    · exact (mem_sdiff.1 (hstS _ i (hv i).1 (hv i).2.1)).1
  have hlq : ∀ x, 2 * h ≤ lq x := by
    rintro (i | i)
    · exact le_rfl
    · have h1 := hδ (i + 1)
      have h2 := hfl1 i
      change 2 * h ≤ 2 * T₀ + δ i - (2 + fl i + 2 * h + δ (i + 1))
      omega
  have hsum : ∑ x, lq x + 96 * m ≤ A.card := by
    have : ∑ x, lq x ≤ N * (4 * T₀) := by
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      refine (sum_le_card_nsmul univ _ (4 * T₀) fun i _ => ?_).trans (by simp)
      change 2 * h + (2 * T₀ + δ i - (2 + fl i + 2 * h + δ (i + 1))) ≤ 4 * T₀
      have h1 := hδ i
      omega
    have h2 : N * (4 * T₀) = 4 * (N * T₀) := by ring
    omega
  let eq : Fin N ⊕ Fin N ≃ Fin (N + N) := finSumFinEquiv
  obtain ⟨L', hL'1, hL'2, hL'3⟩ := hlink (N + N) (lu ∘ eq.symm) (lv ∘ eq.symm)
    (fun i => hluS _) (fun i => hlvS _) (by
      have : Sum.elim (lu ∘ eq.symm) (lv ∘ eq.symm) = Sum.elim lu lv ∘ Sum.map eq.symm eq.symm := by
        funext x; rcases x with x | x <;> rfl
      rw [this]
      exact hinj.comp (Sum.map_injective.2 ⟨eq.symm.injective, eq.symm.injective⟩))
    (lq ∘ eq.symm) (fun i => hlq _) (by
      have : ∑ i, (lq ∘ eq.symm) i = ∑ x, lq x := eq.symm.sum_comp lq
      rw [this]; exact hsum)
  set L : Fin N ⊕ Fin N → List V := fun x => L' (eq x) with hL
  have hLr : ∀ x, Route G' (lu x) (lv x) (L x) := fun x => by
    have := (hL'1.route (eq x))
    simp only [Function.comp, Equiv.symm_apply_apply] at this
    exact this.imp fun _ _ hh => hGG' hh
  have hLn : ∀ x, (L x).Nodup := fun x => hL'1.nodup _
  have hLd : ∀ x y, x ≠ y → (L x).Disjoint (L y) := fun x y hxy =>
    hL'1.disj _ _ fun hh => hxy (eq.injective hh)
  have hLl : ∀ x, (L x).length = 3 * lq x + 2 := fun x => by
    simp only [hL, hL'2, Function.comp, Equiv.symm_apply_apply]
  have hLT : ∀ x, ∀ z ∈ L x, z ∈ T := fun x => hL'3 _
  -- first and last parts of the routes
  set α : Fin N → List V := fun i => if fl i = 1 then π (u i) :: L (Sum.inl i) else L (Sum.inl i)
    with hα
  set β : Fin N → List V := fun i => if fl i = 1 then L (Sum.inr i) ++ [π (v i)] else L (Sum.inr i)
    with hβ
  have hαr : ∀ i, Route G' (u i) (f i) (α i) := by
    intro i
    have hh := hLr (Sum.inl i)
    change Route G' (st (u i) i) (f i) _ at hh
    simp only [hα]
    simp only [hst] at hh
    split_ifs at hh ⊢
    · have h1 : Route G' (u i) (π (u i)) [] := by
        simpa [Route] using hGG' (hu i).2.2
      exact red_route_trans h1 hh
    · exact hh
  have hβr : ∀ i, Route G' (g i) (v i) (β i) := by
    intro i
    have hh := hLr (Sum.inr i)
    change Route G' (g i) (st (v i) i) _ at hh
    simp only [hβ]
    simp only [hst] at hh
    split_ifs at hh ⊢
    · have h1 : Route G' (π (v i)) (v i) [] := by
        simpa [Route] using hGG' (hv i).2.2.symm
      exact red_route_trans hh h1
    · exact hh
  have hαl : ∀ i, (α i).length = fl i + 3 * lq (Sum.inl i) + 2 := by
    intro i
    simp only [hα]
    split_ifs with hh
    · rw [List.length_cons, hLl, hh]; ring
    · have := hfl1 i
      rw [hLl, show fl i = 0 by omega]; ring
  have hβl : ∀ i, (β i).length = fl i + 3 * lq (Sum.inr i) + 2 := by
    intro i
    simp only [hβ]
    split_ifs with hh
    · rw [List.length_append, hLl, hh, List.length_singleton]; ring
    · have := hfl1 i
      rw [hLl, show fl i = 0 by omega]; ring
  have hαm : ∀ i, ∀ z ∈ α i, z ∈ L (Sum.inl i) ∨ z = π (u i) := by
    intro i z hz
    simp only [hα] at hz
    split_ifs at hz
    · rcases List.mem_cons.1 hz with hz | hz
      · exact Or.inr hz
      · exact Or.inl hz
    · exact Or.inl hz
  have hβm : ∀ i, ∀ z ∈ β i, z ∈ L (Sum.inr i) ∨ z = π (v i) := by
    intro i z hz
    simp only [hβ] at hz
    split_ifs at hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (List.mem_singleton.1 hz)
    · exact Or.inl hz
  -- separation of the different kinds of vertices
  have hπS : ∀ x, π (Sum.elim u v x) ∈ S \ Hits := by
    rintro (i | i)
    exacts [(hu i).2.1, (hv i).2.1]
  have hπI : ∀ x y, π (Sum.elim u v x) = π (Sum.elim u v y) → x = y := by
    intro x y hxy
    refine hπ ?_
    rcases x with x | x <;> rcases y with y | y <;> exact hxy
  have hST' : ∀ z ∈ S, z ∉ T := fun z h1 h2 => disjoint_left.1 hST h1 h2
  have hZS' : ∀ z ∈ Z, z ∉ S := fun z h1 h2 => disjoint_left.1 hZS h1 h2
  have hZT' : ∀ z ∈ Z, z ∉ T := fun z h1 h2 => disjoint_left.1 hZT h1 h2
  -- the outer parts
  set Ot : Fin N ⊕ Fin N → List V := Sum.elim α β with hOt
  have hOm : ∀ x, ∀ z ∈ Ot x, z ∈ L x ∨ z = π (Sum.elim u v x) := by
    rintro (i | i) z hz
    exacts [hαm i z hz, hβm i z hz]
  have hOn : ∀ x, (Ot x).Nodup := by
    rintro (i | i)
    · change (α i).Nodup
      simp only [hα]
      split_ifs
      · exact List.nodup_cons.2 ⟨fun hh => hST' _ (mem_sdiff.1 (hu i).2.1).1 (hLT _ _ hh), hLn _⟩
      · exact hLn _
    · change (β i).Nodup
      simp only [hβ]
      split_ifs
      · refine List.nodup_append.2 ⟨hLn _, by simp, ?_⟩
        intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        exact hST' _ (mem_sdiff.1 (hv i).2.1).1 (hLT _ _ (hy ▸ hxy ▸ hx))
      · exact hLn _
  have hOd : ∀ x y, x ≠ y → (Ot x).Disjoint (Ot y) := by
    intro x y hxy z hz1 hz2
    rcases hOm x z hz1 with h1 | h1 <;> rcases hOm y z hz2 with h2 | h2
    · exact hLd x y hxy h1 h2
    · exact hST' _ (mem_sdiff.1 (hπS y)).1 (h2 ▸ hLT _ _ h1)
    · exact hST' _ (mem_sdiff.1 (hπS x)).1 (h1 ▸ hLT _ _ h2)
    · exact hxy (hπI x y (h1.symm.trans h2))
  have hOH : ∀ x, ∀ z ∈ Ot x, z ∉ Hits := by
    intro x z hz hzH
    rcases hOm x z hz with h1 | h1
    · exact hST' z (hHS hzH) (hLT _ _ h1)
    · exact (mem_sdiff.1 (hπS x)).2 (h1 ▸ hzH)
  have hOZ : ∀ x, ∀ z ∈ Ot x, z ∉ Z := by
    intro x z hz hzH
    rcases hOm x z hz with h1 | h1
    · exact hZT' z hzH (hLT _ _ h1)
    · exact hZS' z hzH (h1 ▸ (mem_sdiff.1 (hπS x)).1)
  have hOP : ∀ x i, ∀ z ∈ Ot x, z ∉ P i := by
    intro x i z hz hzP
    rcases hPm i z hzP with h1 | h1
    · exact hOZ x z hz h1
    · exact hOH x z hz h1
  -- the routes
  have hmem : ∀ i z, z ∈ (α i ++ f i :: P i) ++ g i :: β i ↔
      z ∈ Ot (Sum.inl i) ∨ z = f i ∨ z ∈ P i ∨ z = g i ∨ z ∈ Ot (Sum.inr i) := by
    intro i z
    simp only [List.mem_append, List.mem_cons, hOt, Sum.elim_inl, Sum.elim_inr, or_assoc]
  refine ⟨fun i => (α i ++ f i :: P i) ++ g i :: β i, ⟨fun i => ?_, fun i => ?_, ?_⟩, fun i => ?_,
    fun z hz => ?_, fun i z hz => ?_⟩
  · exact red_route_trans (red_route_trans (hαr i) (hPc i)) (hβr i)
  · have h1 := hOn (Sum.inl i)
    have h2 := hOn (Sum.inr i)
    refine List.nodup_append.2 ⟨List.nodup_append.2
      ⟨h1, List.nodup_cons.2 ⟨(hfgP i i).1, hPn i⟩, ?_⟩,
      List.nodup_cons.2 ⟨fun hh => hOH _ _ (show g i ∈ Ot (Sum.inr i) from hh) (hfgH i).2, h2⟩, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_cons.1 hy with hy | hy
      · exact hOH (Sum.inl i) x hx (hy ▸ (hfgH i).1)
      · exact hOP (Sum.inl i) i x hx hy
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_cons.1 hy with hy | hy
        · exact hOH (Sum.inl i) x hx (hy ▸ (hfgH i).2)
        · exact hOd (Sum.inl i) (Sum.inr i) (by simp) hx hy
      · rcases List.mem_cons.1 hx with hx | hx
        · rcases List.mem_cons.1 hy with hy | hy
          · exact hfg' i i (hx.symm.trans hy)
          · exact hOH (Sum.inr i) x hy (hx ▸ (hfgH i).1)
        · rcases List.mem_cons.1 hy with hy | hy
          · exact (hfgP i i).2 (hy ▸ hx)
          · exact hOP (Sum.inr i) i x hy hx
  · intro i j hij z hz1 hz2
    rw [hmem] at hz1 hz2
    have n1 : (Sum.inl i : Fin N ⊕ Fin N) ≠ Sum.inl j := fun hh => hij (Sum.inl_injective hh)
    have n2 : (Sum.inr i : Fin N ⊕ Fin N) ≠ Sum.inr j := fun hh => hij (Sum.inr_injective hh)
    rcases hz1 with h1 | h1 | h1 | h1 | h1 <;> rcases hz2 with h2 | h2 | h2 | h2 | h2
    · exact hOd _ _ n1 h1 h2
    · exact hOH _ z h1 (h2 ▸ (hfgH j).1)
    · exact hOP _ _ z h1 h2
    · exact hOH _ z h1 (h2 ▸ (hfgH j).2)
    · exact hOd _ _ (by simp) h1 h2
    · exact hOH _ z h2 (h1 ▸ (hfgH i).1)
    · exact hij (hff (h1.symm.trans h2))
    · exact (hfgP i j).1 (h1 ▸ h2)
    · exact hfg' i j (h1.symm.trans h2)
    · exact hOH _ z h2 (h1 ▸ (hfgH i).1)
    · exact hOP _ _ z h2 h1
    · exact (hfgP j i).1 (h2 ▸ h1)
    · exact hPd i j hij h1 h2
    · exact (hfgP j i).2 (h2 ▸ h1)
    · exact hOP _ _ z h2 h1
    · exact hOH _ z h2 (h1 ▸ (hfgH i).2)
    · exact hfg' j i (h2.symm.trans h1)
    · exact (hfgP i j).2 (h1 ▸ h2)
    · exact hij (hgg (h1.symm.trans h2))
    · exact hOH _ z h2 (h1 ▸ (hfgH i).2)
    · exact hOd _ _ (by simp) h1 h2
    · exact hOH _ z h1 (h2 ▸ (hfgH j).1)
    · exact hOP _ _ z h1 h2
    · exact hOH _ z h1 (h2 ▸ (hfgH j).2)
    · exact hOd _ _ n2 h1 h2
  · have h1 := hPl i
    have h2 := hδ i
    have h3 := hδ (i + 1)
    have h4 := hfl1 i
    have h5 : lq (Sum.inr i) = 2 * T₀ + δ i - (2 + fl i + 2 * h + δ (i + 1)) := rfl
    have h6 : lq (Sum.inl i) = 2 * h := rfl
    have h7 : (if i.1 + 1 = N then e else 0) = fl i := rfl
    simp only [List.length_append, List.length_cons, hαl, hβl, h5, h6, hκ]
    rw [h7] at h1
    omega
  · obtain ⟨i, hi⟩ := hPZ z hz
    exact ⟨i, (hmem i z).2 (Or.inr (Or.inr (Or.inl hi)))⟩
  · rw [hmem] at hz
    have hO : ∀ x, z ∈ Ot x → z ∈ Z ∨ z ∈ Hits ∨ z ∈ T ∨ ∃ y, z = π (Sum.elim u v y) := by
      intro x hx
      rcases hOm x z hx with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (hLT _ _ h1)))
      · exact Or.inr (Or.inr (Or.inr ⟨x, h1⟩))
    rcases hz with h1 | h1 | h1 | h1 | h1
    · exact hO _ h1
    · exact Or.inr (Or.inl (h1 ▸ (hfgH i).1))
    · rcases hPm i z h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl (h1 ▸ (hfgH i).2))
    · exact hO _ h1
end ReduceDPart

/-! ### The base structure for long bare paths -/

section ReduceEPart
open Finset

private theorem red_base {V : Type*} [Finite V] [DecidableEq V] {Δ m₀ N κ ρ sg : ℕ}
    {G : SimpleGraph V}
    {cls : V → V} {W₀ Rabs Rb Yr M : Finset V} {ι : Type} [Fintype ι] {u v : Fin N → V}
    {ud vd : ι → V} {κd : ι → ℕ}
    (hres : ∀ G', G ≤ G' → ∀ Z ⊆ W₀, HamOn (cut cls G') Z → Z.card = 3 * (N * sg) →
      ∃ mid : Fin N → List V, RouteSys G' u v mid ∧ (∀ i, (mid i).length = κ) ∧
        (∀ z ∈ Z, ∃ i, z ∈ mid i) ∧ ∀ i, ∀ z ∈ mid i, z ∈ Z ∨ z ∈ Rabs)
    (hdev : DevOK G Rb Yr M ρ ud vd κd) (hRb : Rabs ⊆ Rb)
    (hc1 : 3 * (N * sg) + Rabs.card = ρ + N * κ) (hc2 : ρ + Yr.card = M.card + ∑ i, κd i)
    (hd1 : Disjoint W₀ Rabs) (hd2 : Disjoint W₀ Yr) (hd3 : Disjoint Rabs Yr) :
    BaseOK Δ 0 m₀ G cls W₀ (Rabs ∪ Yr) M (Sum.elim u ud) (Sum.elim v vd)
      (Sum.elim (fun _ => κ) κd) := by
  classical
  have := Fintype.ofFinite V
  intro G' hG' s _ _ _ _ Z hZ hH _ W _ _ t par dep D3 _ _ hD3 hcount
  have hD : D3 = ∅ := by
    rw [← card_eq_zero]; omega
  subst hD
  rw [card_union_of_disjoint hd3, Fintype.sum_sum_type] at hcount
  simp only [card_empty, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hcount
  obtain ⟨mid, h1, h2, h3, h4⟩ := hres G' hG' Z hZ hH (by omega)
  have hcov : cov mid ⊆ Z ∪ Rabs := by
    intro z hz
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset] at hz
    obtain ⟨i, hi⟩ := hz
    rw [mem_union]
    exact h4 i z hi
  have hZcov : Z ⊆ cov mid := by
    intro z hz
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    exact h3 z hz
  have hcc : (cov mid).card = N * κ := by
    unfold cov
    rw [card_biUnion]
    · rw [sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (h1.nodup i)).trans (h2 i)]
      simp
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
      exact h1.disj i j hij (List.mem_toFinset.1 hz1) (List.mem_toFinset.1 hz2)
  have hZR : Disjoint Z Rabs := disjoint_of_subset_left hZ hd1
  set U := (Z ∪ Rabs) \ cov mid with hU
  have hUR : U ⊆ Rabs := by
    intro z hz
    rw [hU, mem_sdiff, mem_union] at hz
    exact hz.1.resolve_left fun h => hz.2 (hZcov h)
  have hUc : U.card = ρ := by
    have := card_sdiff_add_card_eq_card hcov
    rw [card_union_of_disjoint hZR, hcc, ← hU] at this
    omega
  obtain ⟨mid', μ, g1, g2, g3, g4, g5⟩ := hdev U (hUR.trans hRb) hUc
  have hcov' : ∀ i, ∀ z ∈ mid' i, z ∈ U ∪ Yr := fun i z hz => g3 (by
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    exact ⟨i, hz⟩)
  have hcovm : ∀ i, ∀ z ∈ mid i, z ∈ cov mid := fun i z hz => by
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    exact ⟨i, hz⟩
  have hsep : ∀ z ∈ cov mid, z ∉ U ∪ Yr := by
    intro z hz hz'
    rcases mem_union.1 hz' with h | h
    · exact (mem_sdiff.1 h).2 hz
    · rcases mem_union.1 (hcov hz) with h' | h'
      · exact disjoint_left.1 hd2 (hZ h') h
      · exact disjoint_left.1 hd3 h' h
  have hcu : cov (Sum.elim mid mid' : Fin N ⊕ ι → List V) = cov mid ∪ cov mid' := by
    ext z
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset, mem_union, Sum.exists,
      Sum.elim_inl, Sum.elim_inr]
  refine ⟨Sum.elim mid mid', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact h1.route i
    · exact (g1.route i).imp fun _ _ h => hG' h
  · rintro (i | i)
    · exact h1.nodup i
    · exact g1.nodup i
  · rintro (i | i) (j | j) hij
    · exact h1.disj i j fun h => hij (by rw [h])
    · intro z hz1 hz2
      exact hsep z (hcovm i z hz1) (hcov' j z hz2)
    · intro z hz1 hz2
      exact hsep z (hcovm j z hz2) (hcov' i z hz1)
    · exact g1.disj i j fun h => hij (by rw [h])
  · rintro (i | i)
    · exact h2 i
    · exact g2 i
  · rw [hcu]
    refine union_subset (hcov.trans (union_subset_union le_rfl subset_union_left)) ?_
    exact g3.trans (union_subset (hUR.trans (subset_union_left.trans subset_union_right))
      (subset_union_right.trans subset_union_right))
  · refine ⟨μ, fun _ => s, g4, fun x hx => ⟨?_, hG' (g5 x hx).2⟩, by simp, by simp, by simp⟩
    have h := mem_sdiff.1 (g5 x hx).1
    rw [hcu, mem_sdiff, mem_union (s := cov mid), not_or]
    refine ⟨?_, fun h' => hsep _ h' h.1, h.2⟩
    rcases mem_union.1 h.1 with h' | h'
    · exact mem_union_right _ (mem_union_left _ (hUR h'))
    · exact mem_union_right _ (mem_union_right _ h')

/-- All deterministic choices: from the stars, the gadget and the device to a base structure. -/
private theorem red_det {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {Core Rest J₁ J : Finset V} {π : V → V} {c : V → ℕ → V} {s q : ℕ}
    {M₁ : Finset (V × V × ℕ)} (hJ : J = Core ∪ Rest ∪ J₁ ∪ J₁.image π)
    (d12 : Disjoint Core Rest) (d3 : Disjoint (Core ∪ Rest) J₁)
    (d4 : Disjoint (Core ∪ Rest ∪ J₁) (J₁.image π)) (hπ : Set.InjOn π J₁)
    (hπa : ∀ x ∈ J₁, G.Adj x (π x)) (hS : RedStars G J c (s + q))
    (hG : Gadget G J c s M₁ 1000 J.card) {R W' : Finset V}
    (hR : R = J ∪ M₁.image fun e => c e.1 e.2.2)
    (hW' : W' = (J ×ˢ range q).image fun x => c x.1 (s + x.2))
    {B Yr M : Finset V} {ι : Type} [Fintype ι] {ud vd : ι → V} {κd : ι → ℕ} {ρ : ℕ}
    (hdev : DevOK G (R \ B) Yr M ρ ud vd κd) (hBc : 1000 * B.card ≤ J.card)
    (hYO : Disjoint Yr (R ∪ W')) (hc2 : ρ + Yr.card = M.card + ∑ i, κd i)
    (hρ1 : 1000 * R.card ≤ 1000 * ρ + 51 * J.card) (hρ2 : 1000 * ρ + 49 * J.card ≤ 1000 * R.card)
    {h N sg T₀ : ℕ} (hr : 10 ^ 5 ≤ J.card) (hCc : Core.card = J.card / 2)
    (hJ₁c : J₁.card = J.card / 50) (hh : J.card / 1000 + 1 ≤ 4 ^ h)
    (hh' : 4 ^ h ≤ 4 * (J.card / 1000 + 1)) (hq0 : 0 < q) (hsg : 8 * (q + 1) ≤ sg) (hN : 3 ≤ N)
    (hT₀ : 2 * h + 2 + 4 * (q + 1) ≤ T₀) (hroom : 1000 * (2 * N + 6 * (N * T₀)) ≤ 30 * J.card) :
    Disjoint W' R ∧ ∃ (cls : V → V) (W₀ Rabs : Finset V) (u v : Fin N → V), W₀ ⊆ W' ∧
      W₀.card = J.card / 10 * q ∧ Rabs ⊆ R ∧ (∀ i, u i ∈ R ∧ u i ∉ Rabs) ∧
      (∀ i, v i ∈ R ∧ v i ∉ Rabs) ∧ Function.Injective (Sum.elim u v) ∧
      Rabs.card = ρ + 6 * (N * T₀) ∧
      (∀ x ∈ W₀, (W₀.filter fun y => cls y = cls x).card ≤ q) ∧
      (∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y) ∧
      ∀ Δ m₀, BaseOK Δ 0 m₀ G cls W₀ (Rabs ∪ Yr) M (Sum.elim u ud) (Sum.elim v vd)
        (Sum.elim (fun _ => 3 * sg + 6 * T₀) κd) := by
  classical
  have := Fintype.ofFinite V
  have hCoreJ : Core ⊆ J := by
    rw [hJ, union_assoc, union_assoc]; exact subset_union_left
  have hRestJ : Rest ⊆ J := by
    rw [hJ, union_assoc, union_assoc]; exact subset_union_left.trans subset_union_right
  have hJ₁J : J₁ ⊆ J := by
    rw [hJ, union_assoc]; exact subset_union_left.trans subset_union_right
  have hJ₂J : J₁.image π ⊆ J := by
    rw [hJ]; exact subset_union_right
  have hJR : J ⊆ R := by rw [hR]; exact subset_union_left
  have hRc : J.card = J.card / 2 + Rest.card + J.card / 50 + J.card / 50 := by
    have h1 : J.card = Core.card + Rest.card + J₁.card + (J₁.image π).card := by
      conv_lhs => rw [hJ]
      rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d12]
    rw [card_image_of_injOn hπ, hCc, hJ₁c] at h1
    exact h1
  have hS' : RedStars G J c s :=
    ⟨fun i hi t ht => hS.adj i hi t (by omega), fun i hi t ht => hS.notMem i hi t (by omega),
      fun i hi i' hi' t ht t' ht' => hS.inj i hi i' hi' t (by omega) t' (by omega)⟩
  -- leaves
  have hLv : ∀ z, (∃ i j t, (i, j, t) ∈ M₁ ∧ z = c i t) → z ∈ R := by
    rintro z ⟨i, j, t, h1, rfl⟩
    rw [hR]
    exact mem_union_right _ (mem_image.2 ⟨(i, j, t), h1, rfl⟩)
  have hLvJ : ∀ z, (∃ i j t, (i, j, t) ∈ M₁ ∧ z = c i t) → z ∉ J := by
    rintro z ⟨i, j, t, h1, rfl⟩
    have := hG.mem _ _ _ h1
    exact hS'.notMem _ this.1 _ this.2.2.2.1
  have hW'J : ∀ z ∈ W', z ∉ J ∧ ¬ ∃ i j t, (i, j, t) ∈ M₁ ∧ z = c i t := by
    intro z hz
    rw [hW', mem_image] at hz
    obtain ⟨⟨i, t⟩, hit, rfl⟩ := hz
    rw [mem_product, mem_range] at hit
    refine ⟨hS.notMem _ hit.1 _ (by have := hit.2; simp only at this ⊢; omega), ?_⟩
    rintro ⟨i', j, t', h1, h2⟩
    have h3 := hG.mem _ _ _ h1
    have := (hS.inj _ hit.1 _ h3.1 _ (by have := hit.2; simp only at this ⊢; omega) _
      (by have := h3.2.2.2.1; omega) h2).2
    have := h3.2.2.2.1
    simp only at *
    omega
  have hW'R : Disjoint W' R := by
    rw [disjoint_left]
    intro z hz hz'
    rw [hR, mem_union, mem_image] at hz'
    rcases hz' with h1 | ⟨⟨i, j, t⟩, h1, h2⟩
    · exact (hW'J z hz).1 h1
    · exact (hW'J z hz).2 ⟨i, j, t, h1, h2.symm⟩
  refine ⟨hW'R, ?_⟩
  -- links
  set m := J.card / 1000 + 1 with hm
  have hCB : J.card / 2 ≤ (Core \ B).card + B.card := by
    have := le_card_sdiff B Core
    rw [hCc] at this
    omega
  obtain ⟨B', hB'J, hB'c, hlink⟩ := red_rlink hG hS' hCoreJ (B := B) (m := m) (h := h) (by omega)
    (by omega) (by omega) hh hh' (by omega)
  set A := (Core \ B) \ B' with hA
  have hAc : (Core \ B).card ≤ A.card + B'.card := by
    have := le_card_sdiff B' (Core \ B)
    rw [← hA] at this
    omega
  set Bad := B ∪ B' with hBad
  have hBadc : Bad.card ≤ B.card + B'.card := card_union_le _ _
  -- good star centres
  have hRg : Rest.card ≤ (Rest \ Bad).card + Bad.card := by
    have := le_card_sdiff Bad Rest
    omega
  obtain ⟨Hits, hHs, hHc⟩ := exists_subset_card_eq (s := Rest \ Bad) (n := J.card / 10) (by omega)
  -- ends of the tasks
  set Gp := J₁.filter fun x => x ∉ Bad ∧ π x ∉ Bad with hGp
  have hGpc : J.card / 50 ≤ Gp.card + 2 * Bad.card := by
    have h1 : J₁ ⊆ Gp ∪ (J₁ ∩ Bad) ∪ (J₁.filter fun x => π x ∈ Bad) := by
      intro x hx
      by_cases h2 : x ∈ Bad
      · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hx, h2⟩))
      · by_cases h3 : π x ∈ Bad
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h3⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h2, h3⟩))
    have h2 : (J₁.filter fun x => π x ∈ Bad).card ≤ Bad.card :=
      card_le_card_of_injOn π (fun x hx => (mem_filter.1 hx).2)
        fun x hx y hy e => hπ (mem_filter.1 hx).1 (mem_filter.1 hy).1 e
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_union_le Gp (J₁ ∩ Bad)
    have h5 : (J₁ ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
    rw [hJ₁c] at h3
    omega
  have hNT : 6 * N ≤ N * T₀ := by
    rw [mul_comm N T₀]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Ent, hEs, hEc⟩ := exists_subset_card_eq (s := Gp) (n := N + N) (by omega)
  set ent : Fin N ⊕ Fin N → V := fun x => (Ent.equivFinOfCardEq hEc).symm (finSumFinEquiv x)
    with hent
  have hentI : Function.Injective ent := fun x y hxy =>
    finSumFinEquiv.injective ((Ent.equivFinOfCardEq hEc).symm.injective (Subtype.ext hxy))
  have hentE : ∀ x, ent x ∈ Ent := fun x => ((Ent.equivFinOfCardEq hEc).symm _).2
  have hentG : ∀ x, ent x ∈ J₁ ∧ ent x ∉ Bad ∧ π (ent x) ∉ Bad := fun x =>
    mem_filter.1 (hEs (hentE x))
  have huv : Sum.elim (fun i => ent (Sum.inl i)) (fun i => ent (Sum.inr i)) = ent := by
    funext x; rcases x with x | x <;> rfl
  -- the vertices that are dropped
  have hRBc : R.card ≤ (R \ B).card + B.card := by
    have := le_card_sdiff B R
    omega
  have hRBc' : (R \ B).card ≤ R.card := card_le_card sdiff_subset
  obtain ⟨Drop, hDs, hDc⟩ := exists_subset_card_eq (s := (Rest \ Bad) \ Hits)
    (n := (R \ B).card - (N + N) - 6 * (N * T₀) - ρ) (by
      have := le_card_sdiff Hits (Rest \ Bad)
      omega)
  have hDR : ∀ x ∈ Drop, x ∈ Rest ∧ x ∉ Bad ∧ x ∉ Hits := fun x hx => by
    have := hDs hx
    rw [mem_sdiff, mem_sdiff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hHR : ∀ x ∈ Hits, x ∈ Rest ∧ x ∉ Bad := fun x hx => mem_sdiff.1 (hHs hx)
  have hBadB : ∀ x, x ∉ Bad → x ∉ B ∧ x ∉ B' := fun x hx => by
    rw [hBad, mem_union, not_or] at hx
    exact hx
  -- the four parts of `J` are disjoint
  have e12 : ∀ x ∈ Core, x ∉ Rest := fun x h1 h2 => disjoint_left.1 d12 h1 h2
  have e13 : ∀ x ∈ Core, x ∉ J₁ := fun x h1 h2 => disjoint_left.1 d3 (mem_union_left _ h1) h2
  have e23 : ∀ x ∈ Rest, x ∉ J₁ := fun x h1 h2 => disjoint_left.1 d3 (mem_union_right _ h1) h2
  have e14 : ∀ x ∈ Core, x ∉ J₁.image π := fun x h1 h2 =>
    disjoint_left.1 d4 (mem_union_left _ (mem_union_left _ h1)) h2
  have e24 : ∀ x ∈ Rest, x ∉ J₁.image π := fun x h1 h2 =>
    disjoint_left.1 d4 (mem_union_left _ (mem_union_right _ h1)) h2
  have e34 : ∀ x ∈ J₁, x ∉ J₁.image π := fun x h1 h2 =>
    disjoint_left.1 d4 (mem_union_right _ h1) h2
  set Rabs := ((R \ B) \ Ent) \ Drop with hRabs
  have hRabsm : ∀ x, x ∈ R → x ∉ B → x ∉ Ent → x ∉ Drop → x ∈ Rabs := fun x h1 h2 h3 h4 => by
    rw [hRabs, mem_sdiff, mem_sdiff, mem_sdiff]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hEJ : ∀ x ∈ Ent, x ∈ J₁ ∧ x ∉ Bad := fun x hx =>
    ⟨(mem_filter.1 (hEs hx)).1, (mem_filter.1 (hEs hx)).2.1⟩
  have hRabsc : Rabs.card = ρ + 6 * (N * T₀) := by
    have h1 : Ent ⊆ R \ B := fun x hx =>
      mem_sdiff.2 ⟨hJR (hJ₁J (hEJ x hx).1), (hBadB x (hEJ x hx).2).1⟩
    have h2 : Drop ⊆ (R \ B) \ Ent := fun x hx => by
      have h3 := hDR x hx
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hJR (hRestJ h3.1), (hBadB x h3.2.1).1⟩,
        fun h4 => e23 x h3.1 (hEJ x h4).1⟩
    rw [hRabs, card_sdiff_of_subset h2, card_sdiff_of_subset h1, hDc, hEc]
    omega
  -- the zone
  set lf : V × ℕ → V := fun x => c x.1 (s + x.2) with hlf
  have hlfi : Set.InjOn lf (J ×ˢ range q : Finset (V × ℕ)) := by
    rintro ⟨i, t⟩ h1 ⟨i', t'⟩ h2 e
    rw [mem_coe, mem_product, mem_range] at h1 h2
    have h1' : t < q := h1.2
    have h2' : t' < q := h2.2
    obtain ⟨e1, e2⟩ := hS.inj _ h1.1 _ h2.1 _ (by simp only; omega) _ (by simp only; omega) e
    simp only at e1 e2
    rw [e1, show t = t' by omega]
  have hHJ : Hits ⊆ J := fun x hx => hRestJ (hHR x hx).1
  have hHq : Hits ×ˢ range q ⊆ J ×ˢ range q := product_subset_product hHJ le_rfl
  set W₀ := (Hits ×ˢ range q).image lf with hW₀
  have hW₀W : W₀ ⊆ W' := by
    rw [hW', hW₀]
    exact image_subset_image hHq
  have hW₀c : W₀.card = J.card / 10 * q := by
    rw [hW₀, card_image_of_injOn (hlfi.mono (coe_subset.2 hHq)), card_product, hHc, card_range]
  have hW₀m : ∀ x ∈ W₀, ∃ i ∈ Hits, ∃ t < q, x = c i (s + t) := fun x hx => by
    rw [hW₀, mem_image] at hx
    obtain ⟨⟨i, t⟩, hit, rfl⟩ := hx
    rw [mem_product, mem_range] at hit
    exact ⟨i, hit.1, t, hit.2, rfl⟩
  have hW₀m' : ∀ i ∈ Hits, ∀ t < q, c i (s + t) ∈ W₀ := fun i hi t ht =>
    mem_image.2 ⟨(i, t), mem_product.2 ⟨hi, mem_range.2 ht⟩, rfl⟩
  have hcenex : ∃ cen : V → V, ∀ i ∈ Hits, ∀ t < q, cen (c i (s + t)) = i := by
    refine ⟨fun x => if h : ∃ i ∈ Hits, ∃ t < q, x = c i (s + t) then h.choose else x, ?_⟩
    intro i hi t ht
    have hex : ∃ i' ∈ Hits, ∃ t' < q, c i (s + t) = c i' (s + t') := ⟨i, hi, t, ht, rfl⟩
    simp only [hex, dite_true]
    obtain ⟨h1, t', h2, h3⟩ := hex.choose_spec
    exact (hS.inj _ (hHJ hi) _ (hHJ h1) _ (by omega) _ (by omega) h3).1.symm
  obtain ⟨cen, hcen⟩ := hcenex
  have hcenH : ∀ x ∈ W₀, cen x ∈ Hits ∧ G.Adj (cen x) x ∧ ∃ t < q, x = c (cen x) (s + t) := by
    intro x hx
    obtain ⟨i, hi, t, ht, rfl⟩ := hW₀m x hx
    rw [hcen i hi t ht]
    exact ⟨hi, hS.adj i (hHJ hi) _ (by omega), t, ht, rfl⟩
  have hcenq : ∀ v, (W₀.filter fun x => cen x = v).card ≤ q := by
    intro v
    calc (W₀.filter fun x => cen x = v).card ≤ ((range q).image fun t => c v (s + t)).card := by
          refine card_le_card fun x hx => ?_
          rw [mem_filter] at hx
          obtain ⟨t, ht, h1⟩ := (hcenH x hx.1).2.2
          rw [hx.2] at h1
          exact mem_image.2 ⟨t, mem_range.2 ht, h1.symm⟩
      _ ≤ q := card_image_le.trans (card_range q).le
  set cls : V → V := fun x => if x ∈ W₀ then c (cen x) (s + 0) else x with hcls
  have hcls1 : ∀ x ∈ W₀, cls x = c (cen x) (s + 0) := fun x hx => by
    simp only [hcls, hx, ite_true]
  have hcls2 : ∀ x, x ∉ W₀ → cls x = x := fun x hx => by
    simp only [hcls, hx, ite_false]
  -- the reservoir
  set S := ((J \ B) \ B') \ Core with hSd
  have hSm : ∀ x, x ∈ J → x ∉ Bad → x ∉ Core → x ∈ S := fun x h1 h2 h3 => by
    have := hBadB x h2
    rw [hSd, mem_sdiff, mem_sdiff, mem_sdiff]
    exact ⟨⟨⟨h1, this.1⟩, this.2⟩, h3⟩
  have hSm' : ∀ x ∈ S, x ∈ J ∧ x ∉ B ∧ x ∉ B' ∧ x ∉ Core := fun x hx => by
    rw [hSd, mem_sdiff, mem_sdiff, mem_sdiff] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
  set T := A ∪ (M₁.image fun e => c e.1 e.2.2) \ B with hTd
  have hTm : ∀ x ∈ T, (x ∈ Core ∧ x ∉ Bad) ∨
      ((∃ i j t, (i, j, t) ∈ M₁ ∧ x = c i t) ∧ x ∉ B) := by
    intro x hx
    rcases mem_union.1 hx with h1 | h1
    · have h3 := mem_sdiff.1 h1
      have h4 := mem_sdiff.1 h3.1
      refine Or.inl ⟨h4.1, fun h2 => ?_⟩
      rcases mem_union.1 h2 with h2 | h2
      exacts [h4.2 h2, h3.2 h2]
    · obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
      obtain ⟨⟨i, j, t⟩, h1, h2⟩ := mem_image.1 h3
      exact Or.inr ⟨⟨i, j, t, h1, h2.symm⟩, h4⟩
  have hentS : ∀ x, ent x ∈ S \ Hits ∧ π (ent x) ∈ S \ Hits := by
    intro x
    obtain ⟨h1, h2, h3⟩ := hentG x
    have h4 : π (ent x) ∈ J₁.image π := mem_image_of_mem _ h1
    exact ⟨mem_sdiff.2 ⟨hSm _ (hJ₁J h1) h2 fun h => e13 _ h h1, fun h => e23 _ (hHR _ h).1 h1⟩,
      mem_sdiff.2 ⟨hSm _ (hJ₂J h4) h3 fun h => e14 _ h h4, fun h => e24 _ (hHR _ h).1 h4⟩⟩
  have hres : ∀ G', G ≤ G' → ∀ Z ⊆ W₀, HamOn (cut cls G') Z → Z.card = 3 * (N * sg) →
      ∃ mid : Fin N → List V,
        RouteSys G' (fun i => ent (Sum.inl i)) (fun i => ent (Sum.inr i)) mid ∧
        (∀ i, (mid i).length = 3 * sg + 6 * T₀) ∧
        (∀ z ∈ Z, ∃ i, z ∈ mid i) ∧ ∀ i, ∀ z ∈ mid i, z ∈ Z ∨ z ∈ Rabs := by
    intro G' hG' Z hZ hH hZc
    obtain ⟨mid, h1, h2, h3, h4⟩ := red_res (π := π) (A := A) (S := S) (T := T) (Hits := Hits)
      (cen := cen) (q := q) (h := h) (m := m) (T₀ := T₀) (κ := 3 * sg + 6 * T₀)
      (u := fun i => ent (Sum.inl i)) (v := fun i => ent (Sum.inr i)) hG'
      (by
        intro N' u v hu hv huv q' hq' hroom'
        obtain ⟨mid, g1, g2, g3⟩ := hlink N' u v (fun i => hSm' _ (hu i)) (fun i => hSm' _ (hv i))
          huv q' hq' hroom'
        refine ⟨mid, g1, g2, fun i z hz => ?_⟩
        rcases g3 i z hz with h | ⟨i', j, t, h, h', h''⟩
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_image.2 ⟨(i', j, t), h, h'.symm⟩, h''⟩))
      hH hZc (fun x hx => ⟨(hcenH x (hZ hx)).1, (hcenH x (hZ hx)).2.1⟩)
      (fun x hx y hy e => by rw [hcls1 x (hZ hx), hcls1 y (hZ hy), e])
      (fun v => (card_le_card (filter_subset_filter _ hZ)).trans (hcenq v)) hsg hN
      (fun x hx => hSm x (hHJ hx) (hHR x hx).2 fun h => e12 x h (hHR x hx).1)
      (disjoint_left.2 fun x hx hx' => (hW'J x (hW₀W (hZ hx))).1 (hSm' x hx').1)
      (disjoint_left.2 fun x hx hx' => by
        rcases hTm x hx' with h | h
        · exact (hW'J x (hW₀W (hZ hx))).1 (hCoreJ h.1)
        · exact (hW'J x (hW₀W (hZ hx))).2 h.1)
      (disjoint_left.2 fun x hx hx' => by
        rcases hTm x hx' with h | h
        · exact (hSm' x hx).2.2.2 h.1
        · exact hLvJ x h.1 (hSm' x hx).1)
      (fun i => ⟨(hentS _).1, (hentS _).2, hπa _ (hentG _).1⟩)
      (fun i => ⟨(hentS _).1, (hentS _).2, hπa _ (hentG _).1⟩)
      (by rw [huv]; exact hentI)
      (by
        have : Sum.elim (fun i => π (ent (Sum.inl i))) (fun i => π (ent (Sum.inr i))) =
            fun x => π (ent x) := by
          funext x; rcases x with x | x <;> rfl
        rw [this]
        exact fun x y e => hentI (hπ (hentG x).1 (hentG y).1 e))
      (fun x y => by
        rw [huv]
        exact fun e => e34 _ (hentG x).1 (e ▸ mem_image_of_mem _ (hentG y).1))
      hT₀ rfl (by omega)
    refine ⟨mid, h1, h2, h3, fun i z hz => ?_⟩
    rcases h4 i z hz with h | h | h | ⟨y, h⟩
    · exact Or.inl h
    · refine Or.inr (hRabsm z (hJR (hHJ h)) (hBadB z (hHR z h).2).1 (fun h' => ?_) fun h' => ?_)
      · exact e23 z (hHR z h).1 (hEJ z h').1
      · exact (hDR z h').2.2 h
    · rcases hTm z h with h | h
      · refine Or.inr (hRabsm z (hJR (hCoreJ h.1)) (hBadB z h.2).1 (fun h' => ?_) fun h' => ?_)
        · exact e13 z h.1 (hEJ z h').1
        · exact e12 z h.1 (hDR z h').1
      · refine Or.inr (hRabsm z (hLv z h.1) h.2 (fun h' => ?_) fun h' => ?_)
        · exact hLvJ z h.1 (hJ₁J (hEJ z h').1)
        · exact hLvJ z h.1 (hRestJ (hDR z h').1)
    · rw [huv] at h
      obtain ⟨h1, h2, h3⟩ := hentG y
      have h4 : z ∈ J₁.image π := h ▸ mem_image_of_mem _ h1
      rw [← h] at h3
      refine Or.inr (hRabsm z (hJR (hJ₂J h4)) (hBadB z h3).1 (fun h' => ?_) fun h' => ?_)
      · exact e34 z (hEJ z h').1 h4
      · exact e24 z (hDR z h').1 h4
  have hRabsR : Rabs ⊆ R \ B := sdiff_subset.trans sdiff_subset
  rw [disjoint_union_right] at hYO
  refine ⟨cls, W₀, Rabs, fun i => ent (Sum.inl i), fun i => ent (Sum.inr i), hW₀W, hW₀c,
    hRabsR.trans sdiff_subset, fun i => ⟨hJR (hJ₁J (hentG _).1), fun h => ?_⟩,
    fun i => ⟨hJR (hJ₁J (hentG _).1), fun h => ?_⟩, by rw [huv]; exact hentI, hRabsc,
    fun x hx => ?_, fun x hx y e => ?_, fun Δ m₀ => ?_⟩
  · exact (mem_sdiff.1 (mem_sdiff.1 h).1).2 (hentE _)
  · exact (mem_sdiff.1 (mem_sdiff.1 h).1).2 (hentE _)
  · refine (card_le_card fun y hy => ?_).trans (hcenq (cen x))
    rw [mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have h1 := hy.2
    rw [hcls1 x hx, hcls1 y hy.1] at h1
    exact (hS.inj _ (hHJ (hcenH y hy.1).1) _ (hHJ (hcenH x hx).1) _ (by omega) _ (by omega) h1).1
  · rw [hcls2 x hx] at e
    by_cases hy : y ∈ W₀
    · rw [hcls1 y hy] at e
      exact absurd (e ▸ hW₀m' _ (hcenH y hy).1 0 hq0) hx
    · rwa [hcls2 y hy] at e
  · exact red_base hres hdev hRabsR (by rw [hRabsc]; ring) hc2
      (disjoint_of_subset_left hW₀W (disjoint_of_subset_right (hRabsR.trans sdiff_subset) hW'R))
      (disjoint_of_subset_left hW₀W hYO.2.symm)
      (disjoint_of_subset_left (hRabsR.trans sdiff_subset) hYO.1.symm)
end ReduceEPart

/-! ### Numerical choices -/

section ReduceFPart
open Finset Filter

private theorem red_log_pow (Λ : ℝ) (j : ℕ) : ∀ᶠ n : ℕ in atTop, Λ * Real.log n ^ j ≤ n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := j)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := h.bound (show (0 : ℝ) < 1 / (|Λ| + 1) by positivity)
  filter_upwards [h1] with n hn
  simp only [Function.comp, id, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hn
  have h2 : Λ * Real.log n ^ j ≤ |Λ| * |Real.log n ^ j| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |Λ| * |Real.log n ^ j| ≤ (|Λ| + 1) * (1 / (|Λ| + 1) * n) :=
    mul_le_mul (by linarith) hn (abs_nonneg _) (by positivity)
  have h4 : (|Λ| + 1) * (1 / (|Λ| + 1) * n) = (n : ℝ) := by field_simp
  linarith

/-- Bounds for the unit `r = n / (K₃ k) + 1`. -/
private theorem red_numA {n k K₃ r₀ r : ℕ} {L : ℝ} (hK₃ : 0 < K₃) (hL5 : (10 : ℝ) ^ 5 ≤ L)
    (hk1 : (10 ^ 5 : ℝ) * L ≤ k) (hkR : (k : ℝ) ≤ L ^ 2 + 1)
    (hn : 2 * K₃ * (10 ^ 5 + r₀) * L ^ 4 ≤ (n : ℝ)) (hr : r = n / (K₃ * k) + 1) :
    (k : ℝ) ≤ 2 * L ^ 2 ∧ (10 : ℝ) ^ 10 ≤ k ∧ (n : ℝ) ≤ K₃ * k * r ∧ 10 ^ 5 * L ^ 2 ≤ (r : ℝ) ∧
      (r₀ : ℝ) ≤ r ∧ 10 ^ 5 * L * (r : ℝ) ≤ 2 * n := by
  have hK₃' : (1 : ℝ) ≤ K₃ := by exact_mod_cast hK₃
  have p5 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  have hk2L : (k : ℝ) ≤ 2 * L ^ 2 := by nlinarith
  have hk5 : (10 : ℝ) ^ 10 ≤ k := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hb0 : 0 < K₃ * k := Nat.mul_pos hK₃ hk0'
  have r1 : (n : ℝ) ≤ K₃ * k * r := by
    have := (Nat.lt_mul_div_succ n hb0).le
    rw [← hr] at this
    exact_mod_cast this
  have r2 : (K₃ : ℝ) * k * r ≤ n + K₃ * k := by
    have h1 := Nat.mul_div_le n (K₃ * k)
    have h2 : K₃ * k * r ≤ n + K₃ * k := by rw [hr, mul_add, mul_one]; omega
    exact_mod_cast h2
  have hL4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hKL : 2 * (K₃ : ℝ) * L ^ 4 * 10 ^ 5 ≤ n := by
    have : 0 ≤ (K₃ : ℝ) * r₀ * L ^ 4 := by positivity
    linarith
  have hKk : (K₃ : ℝ) * k ≤ K₃ * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hk2L (by linarith)
  have hKk' : (K₃ : ℝ) * k ≤ n := by
    have g1 : (K₃ : ℝ) * L ^ 2 ≤ K₃ * L ^ 4 := mul_le_mul_of_nonneg_left hL4 (by linarith)
    have g2 : 0 ≤ (K₃ : ℝ) * L ^ 4 := by positivity
    linarith
  have rbig : (10 ^ 5 + r₀ : ℝ) * L ^ 2 ≤ r := by
    have h1 : 2 * (K₃ : ℝ) * (10 ^ 5 + r₀) * L ^ 4 ≤ K₃ * (2 * L ^ 2) * r :=
      hn.trans (r1.trans (mul_le_mul_of_nonneg_right hKk (Nat.cast_nonneg _)))
    have h2 : 0 < 2 * (K₃ : ℝ) * L ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hrL : 0 ≤ (r₀ : ℝ) * L ^ 2 := by positivity
  have hrL' : (r₀ : ℝ) * 1 ≤ r₀ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 p5
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨hk2L, hk5, r1, by linarith, by linarith, ?_⟩
  have g1 : 10 ^ 5 * L * (r : ℝ) ≤ k * r := mul_le_mul_of_nonneg_right hk1 r0
  have g2 : 1 * ((k : ℝ) * r) ≤ K₃ * (k * r) := mul_le_mul_of_nonneg_right hK₃' (by positivity)
  linarith

/-- The numbers of leaves. -/
private theorem red_numB {n k K₃ r D₀ E C₃ s₀ : ℕ} {L : ℝ} (hK₃ : 0 < K₃) (hC₃ : 0 < C₃)
    (hC1 : 2000 * E * K₃ ≤ C₃) (hC2 : 64 * D₀ * K₃ ≤ C₃) (hL5 : (10 : ℝ) ^ 5 ≤ L)
    (hLs : 10 * (s₀ : ℝ) ≤ L) (hk2L : (k : ℝ) ≤ 2 * L ^ 2) (r1 : (n : ℝ) ≤ K₃ * k * r)
    (r5 : (0 : ℝ) < r) (rn : 10 ^ 5 * L * (r : ℝ) ≤ 2 * n) :
    ∃ s q : ℕ, s₀ ≤ s ∧ 2 ≤ q ∧ 4 * (s : ℝ) ≤ L ∧ 100 * (q : ℝ) ≤ L ∧
      2 * (D₀ : ℝ) * n ≤ C₃ * L * (r * s) ∧ (E : ℝ) * n ≤ C₃ * L * (r * q) ∧
      2000 * L * (q - 3) ≤ k ∧ L * ((q : ℝ) * r) ≤ n := by
  have hK₃' : (1 : ℝ) ≤ K₃ := by exact_mod_cast hK₃
  have hC₃' : (0 : ℝ) < C₃ := by exact_mod_cast hC₃
  have p6 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have p7 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  have p8 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  have hLr : 0 < C₃ * L * (r : ℝ) := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = E * n / (C₃ * L * r) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * D₀ * n / (C₃ * L * r) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have yr : C₃ * L * (r : ℝ) * y = E * n := by rw [hy]; field_simp
  have xr : C₃ * L * (r : ℝ) * x = 2 * D₀ * n := by rw [hx]; field_simp
  have hC1' : 2000 * (E : ℝ) * K₃ ≤ C₃ := by exact_mod_cast hC1
  have hC2' : 64 * (D₀ : ℝ) * K₃ ≤ C₃ := by exact_mod_cast hC2
  have hrk : 0 ≤ (r : ℝ) * k := by positivity
  have yk : 2000 * L * y ≤ k := by
    have h1 : C₃ * (r : ℝ) * (2000 * L * y) ≤ C₃ * r * k := by
      have g1 : (E : ℝ) * n ≤ E * (K₃ * k * r) := mul_le_mul_of_nonneg_left r1 p6
      have g2 := mul_le_mul_of_nonneg_right hC1' hrk
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have xk : 32 * L * x ≤ k := by
    have h1 : C₃ * (r : ℝ) * (32 * L * x) ≤ C₃ * r * k := by
      have g1 : (D₀ : ℝ) * n ≤ D₀ * (K₃ * k * r) := mul_le_mul_of_nonneg_left r1 p7
      have g2 := mul_le_mul_of_nonneg_right hC2' hrk
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have yL : 1000 * y ≤ L := by
    refine le_of_mul_le_mul_left ?_ hL0
    linarith
  have xL : 16 * x ≤ L := by
    refine le_of_mul_le_mul_left ?_ hL0
    linarith
  have q1 : y + 2 ≤ ((⌈y⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil y]
  have q2 : ((⌈y⌉₊ + 2 : ℕ) : ℝ) ≤ y + 3 := by push_cast; linarith [Nat.ceil_lt_add_one y0]
  have s1 : x ≤ ((s₀ + ⌈x⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil x, (Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)]
  have s2 : ((s₀ + ⌈x⌉₊ : ℕ) : ℝ) ≤ s₀ + x + 1 := by
    push_cast; linarith [Nat.ceil_lt_add_one x0]
  refine ⟨s₀ + ⌈x⌉₊, ⌈y⌉₊ + 2, by omega, by omega, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left s1 hLr.le
    linarith
  · have := mul_le_mul_of_nonneg_left (by linarith : y ≤ ((⌈y⌉₊ + 2 : ℕ) : ℝ)) hLr.le
    linarith
  · have := mul_le_mul_of_nonneg_left (by linarith : ((⌈y⌉₊ + 2 : ℕ) : ℝ) - 3 ≤ y)
      (by linarith : 0 ≤ 2000 * L)
    linarith
  · have h1 : 2000 * (L * (y * r)) ≤ n := by
      refine le_of_mul_le_mul_left ?_ hC₃'
      have g1 : (E : ℝ) * n * 1 ≤ E * n * K₃ := mul_le_mul_of_nonneg_left hK₃' (by positivity)
      have g2 := mul_le_mul_of_nonneg_right hC1' p8
      linarith
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q2 r5.le) hL0.le
    linarith

/-- The number of steps in the auxiliary graph. -/
private theorem red_numC {n r : ℕ} (hr5 : 10 ^ 5 ≤ r) (hrn : r ≤ n) :
    ∃ h : ℕ, r / 1000 + 1 ≤ 4 ^ h ∧ 4 ^ h ≤ 4 * (r / 1000 + 1) ∧ (h : ℝ) ≤ Real.log n := by
  classical
  have hmex : ∃ h, r / 1000 + 1 ≤ 4 ^ h := ⟨r / 1000 + 1, (Nat.lt_pow_self (by norm_num)).le⟩
  have h2 : 4 ^ Nat.find hmex ≤ 4 * (r / 1000 + 1) := by
    rcases Nat.eq_zero_or_pos (Nat.find hmex) with h0 | h0
    · rw [h0, pow_zero]; omega
    · have := Nat.find_min hmex (m := Nat.find hmex - 1) (by omega)
      have e : 4 ^ Nat.find hmex = 4 * 4 ^ (Nat.find hmex - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      omega
  refine ⟨Nat.find hmex, Nat.find_spec hmex, h2, ?_⟩
  have e1 : (4 : ℝ) ^ Nat.find hmex ≤ n := by
    have : 4 ^ Nat.find hmex ≤ n := h2.trans (by omega)
    exact_mod_cast this
  have e4 := Real.log_le_log (by positivity) e1
  rw [Real.log_pow] at e4
  have e5 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have : (Nat.find hmex : ℝ) * 1 ≤ Nat.find hmex * Real.log 4 :=
    mul_le_mul_of_nonneg_left e5 (Nat.cast_nonneg _)
  linarith

/-- The numbers and lengths of the pieces. -/
private theorem red_numD {k r q : ℕ} {L : ℝ} (hL5 : (10 : ℝ) ^ 5 ≤ L) (hk1 : (10 ^ 5 : ℝ) * L ≤ k)
    (hk2L : (k : ℝ) ≤ 2 * L ^ 2) (rL : 10 ^ 5 * L ^ 2 ≤ (r : ℝ)) (hq : 2 ≤ q)
    (hqk : 2000 * L * (q - 3 : ℝ) ≤ k) :
    ∃ N sg : ℕ, 3 ≤ N ∧ 30 * sg ≤ k ∧ 8 * (q + 1) ≤ sg ∧ 3 * ((k : ℝ) * N) ≤ r * q ∧
      12 * (N * sg) ≤ r / 10 * q ∧ r / 10 * q ≤ 24 * (N * sg) ∧
      1000 * ((N : ℝ) * L) ≤ r := by
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hk5 : (10 : ℝ) ^ 10 ≤ k := by linarith
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = k / 30 := ⟨_, rfl⟩
  have sg1 : 30 * sg ≤ k := by omega
  have sg2 : (k : ℝ) ≤ 31 * sg := by
    have h1 : (k : ℝ) ≤ 30 * sg + 30 := by exact_mod_cast (show k ≤ 30 * sg + 30 by omega)
    linarith
  have sg1' : 30 * (sg : ℝ) ≤ k := by exact_mod_cast sg1
  have sg0' : 0 < sg := by
    have : (0 : ℝ) < sg := by linarith
    exact_mod_cast this
  obtain ⟨W, hW⟩ : ∃ W, W = r / 10 * q := ⟨_, rfl⟩
  have W1 : (W : ℝ) ≤ r * q / 10 := by
    have h1 : ((r / 10 : ℕ) : ℝ) ≤ r / 10 := Nat.cast_div_le
    rw [hW]; push_cast
    have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  have W2 : 36 * sg ≤ W := by
    have h0 : (r : ℝ) ≤ 10 * (r / 10 : ℕ) + 10 := by
      exact_mod_cast (show r ≤ 10 * (r / 10) + 10 by omega)
    have h1 : ((r / 10 : ℕ) : ℝ) * 2 ≤ W := by
      rw [hW]; push_cast
      exact mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg _)
    have h2 : 36 * (sg : ℝ) ≤ W := by linarith
    exact_mod_cast h2
  obtain ⟨N, hN⟩ : ∃ N, N = W / (12 * sg) := ⟨_, rfl⟩
  have N1 : 12 * sg * N ≤ W := by rw [hN]; exact Nat.mul_div_le _ _
  have N2 : W < 12 * sg * (N + 1) := by rw [hN]; exact Nat.lt_mul_div_succ _ (by omega)
  have N3 : 3 ≤ N := by
    rw [hN, Nat.le_div_iff_mul_le (by omega)]
    omega
  have N1' : 12 * (sg : ℝ) * N ≤ r * q / 10 := le_trans (by exact_mod_cast N1) W1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hrq : 0 ≤ (r : ℝ) * q := by positivity
  have kN : 3 * ((k : ℝ) * N) ≤ r * q := by
    have := mul_le_mul_of_nonneg_right sg2 hN0
    linarith
  refine ⟨N, sg, N3, sg1, ?_, kN, ?_, ?_, ?_⟩
  · have : ((8 * (q + 1) : ℕ) : ℝ) ≤ sg := by
      push_cast
      have : 2000 * ((q : ℝ) - 3) ≤ k ∨ (q : ℝ) ≤ 3 := by
        rcases le_or_gt (q : ℝ) 3 with h | h
        · exact Or.inr h
        · left; nlinarith
      rcases this with h | h <;> linarith
    exact_mod_cast this
  · rw [← hW]
    have : 12 * (N * sg) = 12 * sg * N := by ring
    omega
  · rw [← hW]
    have g1 : sg * 1 ≤ sg * N := Nat.mul_le_mul_left _ (by omega)
    have g2 : 12 * sg * (N + 1) = 12 * (sg * N) + 12 * sg := by ring
    have g3 : N * sg = sg * N := mul_comm _ _
    omega
  · refine le_of_mul_le_mul_left ?_ hk0
    have g1 : 3 * ((k : ℝ) * N) * L ≤ r * q * L := mul_le_mul_of_nonneg_right kN hL0.le
    have g2 : 1000 * ((q : ℝ) * L) ≤ k := by linarith
    have g3 := mul_le_mul_of_nonneg_left g2 r0
    have g4 : 0 ≤ (r : ℝ) * k := by positivity
    linarith

/-- All numerical choices of the reduction. -/
private theorem red_num (D₀ s₀ r₀ KR Klev E b K₃ C₃ : ℕ) (hK₃ : 0 < K₃) (hC₃ : 0 < C₃)
    (hC1 : 2000 * E * K₃ ≤ C₃) (hC2 : 64 * D₀ * K₃ ≤ C₃) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (10 ^ 5 : ℝ) * Real.log n ≤ k → k ≤ kHi n + 1 → ∀ r, r = n / (K₃ * k) + 1 →
    ∃ s q h N sg T₀ : ℕ, 10 ^ 5 ≤ r ∧ r₀ ≤ r ∧ s₀ ≤ s ∧ s ≤ r ∧ s + q ≤ ⌊Real.log n⌋₊ ∧
      2 * (r * (⌊Real.log n⌋₊ + 1)) ≤ n / 4 ∧
      2 * (D₀ : ℝ) * n ≤ C₃ * Real.log n * (r * s) ∧ 0 < q ∧ (q : ℝ) ≤ Real.log n ∧
      (E : ℝ) * n ≤ C₃ * Real.log n * (r * q) ∧
      2 * Klev * (r / 10 * q + KR * r + 2 * N) ≤ n ∧ 2 * (KR * r + r * q) ≤ n ∧
      16 * b * k * N ≤ n ∧ 2 * (3 * sg + 6 * T₀) ≤ k ∧
      r / 1000 + 1 ≤ 4 ^ h ∧ 4 ^ h ≤ 4 * (r / 1000 + 1) ∧ 8 * (q + 1) ≤ sg ∧ 3 ≤ N ∧
      2 * h + 2 + 4 * (q + 1) ≤ T₀ ∧ 1000 * (2 * N + 6 * (N * T₀)) ≤ 30 * r ∧
      r / 10 * q ≤ 24 * (N * sg) ∧ 12 * (N * sg) ≤ r / 10 * q ∧
      Real.log n ≤ Real.sqrt r ∧ kLo n ≤ k := by
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogT.eventually_ge_atTop (10 ^ 5 + 10 * s₀ + 10 * b +
      2 * Klev * (4 + KR) + 2 * (KR + 1) : ℝ),
    red_log_pow (2 * K₃ * (10 ^ 5 + r₀)) 4] with n hL hn k hk1 hk2 r hr
  have hk3 : (k : ℝ) ≤ Real.log n ^ 2 + 1 := by
    have h1 : (kHi n : ℝ) ≤ Real.log n ^ 2 := Nat.floor_le (by positivity)
    have h2 : (k : ℝ) ≤ kHi n + 1 := by exact_mod_cast hk2
    linarith
  have hkLo : kLo n = ⌈10 ^ 4 * Real.log n / Real.log (Real.log n)⌉₊ := rfl
  have hC := fun h1 h2 => red_numC (n := n) (r := r) h1 h2
  rw [hkLo]
  generalize Real.log (n : ℝ) = L at *
  have p1 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ Klev := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ KR := Nat.cast_nonneg _
  have p34 : 0 ≤ (Klev : ℝ) * (4 + KR) := by positivity
  have hL5 : (10 : ℝ) ^ 5 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLb : 10 * (b : ℝ) ≤ L := by linarith
  have hLK : 2 * Klev * (4 + KR : ℝ) ≤ L := by linarith
  have hLR : 2 * (KR + 1 : ℝ) ≤ L := by linarith
  obtain ⟨hk2L, hk5, r1, rL, rr₀, rn⟩ := red_numA hK₃ hL5 hk1 hk3 hn hr
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have r5 : (10 : ℝ) ^ 5 ≤ r := by linarith
  have r0 : (0 : ℝ) < r := by linarith
  have r5' : 10 ^ 5 ≤ r := by exact_mod_cast r5
  obtain ⟨s, q, s1, q1, s2, hqL, s3, q2, hqk, hqr⟩ := red_numB (s₀ := s₀) hK₃ hC₃ hC1 hC2 hL5
    (by linarith) hk2L r1 r0 rn
  obtain ⟨N, sg, N3, sg1, sg2, kN, N1, N2, N4⟩ := red_numD hL5 hk1 hk2L rL q1 hqk
  have hrn : (r : ℝ) ≤ n := by
    have : (r : ℝ) * 1 ≤ r * (10 ^ 5 * L / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) r0.le
    linarith
  obtain ⟨h, h1, h2, h3⟩ := hC r5' (by exact_mod_cast hrn)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hfl1 : L - 1 ≤ (⌊L⌋₊ : ℝ) := (Nat.sub_one_lt_floor L).le
  have hfl2 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
  have hqrn : 0 ≤ (q : ℝ) * r := by positivity
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast q1
  have hKRq : (KR : ℝ) * r * 1 ≤ KR * r * q :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have T1 : ((2 * h + 2 + 4 * (q + 1) : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 2 * h + 2 + 4 * (q + 1) := ⟨_, rfl⟩
  rw [← hT₀] at T1
  have hNk : 2 * (N : ℝ) ≤ r * q := by
    have := mul_le_mul_of_nonneg_right hk5 hN0
    linarith
  refine ⟨s, q, h, N, sg, T₀, r5', by exact_mod_cast rr₀, s1, ?_, ?_, ?_, s3, by omega,
    by linarith, q2, ?_, ?_, ?_, ?_, h1, h2, sg2, N3, hT₀.ge, ?_, N2, N1, ?_, ?_⟩
  · have : (s : ℝ) ≤ r := by linarith
    exact_mod_cast this
  · have : ((s + q : ℕ) : ℝ) ≤ ⌊L⌋₊ := by push_cast; linarith
    exact_mod_cast this
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ((2 * (r * (⌊L⌋₊ + 1)) * 4 : ℕ) : ℝ) ≤ n := by
      push_cast
      have e1 : (r : ℝ) * (⌊L⌋₊ + 1) ≤ r * (2 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) r0.le
      linarith
    exact_mod_cast this
  · have : ((2 * Klev * (r / 10 * q + KR * r + 2 * N) : ℕ) : ℝ) ≤ n := by
      have W1 : ((r / 10 : ℕ) : ℝ) * q ≤ r / 10 * q :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
      push_cast
      have e2 : ((r / 10 : ℕ) : ℝ) * q + KR * r + 2 * N ≤ (4 + KR) * (q * r) := by linarith
      have e3 := mul_le_mul_of_nonneg_left e2 p3
      have e4 := mul_le_mul_of_nonneg_right hLK hqrn
      linarith
    exact_mod_cast this
  · have : ((2 * (KR * r + r * q) : ℕ) : ℝ) ≤ n := by
      push_cast
      have := mul_le_mul_of_nonneg_right hLR hqrn
      linarith
    exact_mod_cast this
  · have : ((16 * b * k * N : ℕ) : ℝ) ≤ n := by
      push_cast
      have e1 := mul_le_mul_of_nonneg_left kN p2
      have e2 := mul_le_mul_of_nonneg_right hLb hqrn
      have e3 : 0 ≤ (b : ℝ) * (q * r) := by positivity
      linarith
    exact_mod_cast this
  · have : ((2 * (3 * sg + 6 * T₀) : ℕ) : ℝ) ≤ k := by
      have : 30 * (sg : ℝ) ≤ k := by exact_mod_cast sg1
      push_cast; linarith
    exact_mod_cast this
  · have : ((1000 * (2 * N + 6 * (N * T₀)) : ℕ) : ℝ) ≤ 30 * r := by
      push_cast
      have e1 : (N : ℝ) * T₀ ≤ N * (3 * L) := mul_le_mul_of_nonneg_left T1 hN0
      have e2 : (N : ℝ) * 1 ≤ N * L := mul_le_mul_of_nonneg_left (by linarith) hN0
      linarith
    exact_mod_cast this
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · have e1 : (1 : ℝ) ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL0]
      linarith [Real.exp_one_lt_d9]
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (α := ℝ) k)
    linarith
end ReduceFPart

/-! ### Fixed sets and the rounds of exposure -/

section ReduceGPart
open Finset Filter unitInterval

private theorem red_lep {c : ℝ} {n : ℕ} (hc : 0 ≤ c) (h : c * Real.log n ≤ n) :
    ((logEdgeProb c n : I) : ℝ) = c * Real.log n / n := by
  have h1 : 0 ≤ c * Real.log n / n :=
    div_nonneg (mul_nonneg hc (Real.log_natCast_nonneg n)) (Nat.cast_nonneg n)
  have h2 : c * Real.log n / n ≤ 1 := div_le_one_of_le₀ h (Nat.cast_nonneg n)
  unfold logEdgeProb
  rw [Set.coe_projIcc, min_eq_right h2, max_eq_right h1]

private theorem red_lep_add {a b c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c)
    (h : c * Real.log n ≤ n) : ((logEdgeProb a n : I) : ℝ) + logEdgeProb b n ≤ logEdgeProb c n := by
  have hL := Real.log_natCast_nonneg n
  rw [red_lep ha ((mul_le_mul_of_nonneg_right (by linarith) hL).trans h),
    red_lep hb ((mul_le_mul_of_nonneg_right (by linarith) hL).trans h),
    red_lep (by linarith) h, ← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hL) (Nat.cast_nonneg n)

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem red_sprinkle [Finite V] {p₁ p₂ p : I} (hp : (p₁ : ℝ) + p₂ ≤ p) (Gb : SimpleGraph V)
    {ℬ 𝒜 : Set (SimpleGraph V)} (h𝒜 : IsUpperSet 𝒜) {δ₁ δ₂ : ℝ} (h₁ : Fail p₁ ℬ ≤ δ₁)
    (h₂ : ∀ G₁ ∈ ℬ, Fail p₂ {G | (Gb ⊔ G₁) ⊔ G ∈ 𝒜} ≤ δ₂) (hδ₂ : 0 ≤ δ₂) :
    Fail p {G | Gb ⊔ G ∈ 𝒜} ≤ δ₁ + δ₂ := by
  have := Fintype.ofFinite V
  refine sprinkle hp (fun G G' hG h => show Gb ⊔ G' ∈ 𝒜 from
    h𝒜 (sup_le_sup_left hG Gb) h) h₁ (fun G₁ hG₁ => ?_) hδ₂
  have := h₂ G₁ hG₁
  simp only [sup_assoc] at this
  exact this

omit [Fintype V] [DecidableEq V] in
private theorem red_treeIn_mono {G G' : SimpleGraph V} (h : G ≤ G') {W : Type*} {t : W}
    {par : W → W}
    (hT : TreeIn G t par) : TreeIn G' t par := by
  obtain ⟨ψ, h1, h2⟩ := hT
  exact ⟨ψ, h1, fun x hx => h (h2 x hx)⟩

omit [Fintype V] [DecidableEq V] in
private theorem red_gadget_mono [DecidableEq V] {G G' : SimpleGraph V} (h : G ≤ G') {J : Finset V}
    {c : V → ℕ → V} {s : ℕ} {M : Finset (V × V × ℕ)} {a y : ℕ} (hG : Gadget G J c s M a y) :
    Gadget G' J c s M a y :=
  ⟨fun i j t hm => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hG.mem i j t hm
    exact ⟨h1, h2, h3, h4, h h5⟩, hG.symm, hG.matching, hG.dense⟩

end

private theorem red_goodT_upper (n Δ b k w qn : ℕ) : IsUpperSet (GoodT n Δ b k w qn) :=
  fun _ _ h hG t par dep D3 β Q lf h1 h2 h3 h4 =>
    red_treeIn_mono h (hG t par dep D3 β Q lf h1 h2 h3 h4)

/-- The round that makes stars. -/
private theorem red_star_round : ∃ c₀ : ℕ, ∀ C : ℕ, c₀ ≤ C → ∀ᶠ n : ℕ in atTop, ∀
    (F : Finset (Fin n))
    (r : ℕ), F.card = n / 4 → 2 * (r * (⌊Real.log n⌋₊ + 1)) ≤ n / 4 →
    Fail (logEdgeProb C n) {G | ∀ U : Finset (Fin n), U.card ≤ r →
      ⌊Real.log n⌋₊ * U.card ≤ (nbIn G U (F \ U)).card} ≤ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (red_log_pow 40 1)
  refine ⟨m₀ + 1000, fun C hC => ?_⟩
  have hC1 : (1000 : ℝ) ≤ C := by exact_mod_cast (show 1000 ≤ C by omega)
  have hlog : 40 * Real.log (2 * C) ≤ 2 * C := by
    have := hm₀ (2 * C) (by omega)
    rw [pow_one] at this
    push_cast at this
    exact this
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogT.eventually_ge_atTop 10, red_log_pow C 1, eventually_ge_atTop 100]
    with n hL hCn hn F r hF hr
  rw [pow_one] at hCn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := red_lep (n := n) (c := C) (by linarith) hCn
  have hF1 : (n : ℝ) ≤ 5 * F.card := by
    rw [hF]; exact_mod_cast (show n ≤ 5 * (n / 4) by omega)
  have hF2 : 4 * (F.card : ℝ) ≤ n := by
    rw [hF]; exact_mod_cast (show 4 * (n / 4) ≤ n by omega)
  have key := rf_expand (logEdgeProb C n) F r ⌊Real.log n⌋₊
  rw [hp, Fintype.card_fin] at key
  set L := Real.log n with hLd
  have hL0 : 0 < L := by linarith
  have hfl1 : L - 1 ≤ (⌊L⌋₊ : ℝ) := (Nat.sub_one_lt_floor L).le
  have hfl2 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
  have hC0 : (0 : ℝ) < C := by linarith
  have e1 : C * L ≤ 5 * (C * L / n * F.card) := by
    have : C * L / n * n ≤ C * L / n * (5 * F.card) :=
      mul_le_mul_of_nonneg_left hF1 (by positivity)
    rw [div_mul_cancel₀ _ hn0.ne'] at this
    linarith
  have e2 : 4 * (C * L / n * F.card) ≤ C * L := by
    have : C * L / n * (4 * F.card) ≤ C * L / n * n :=
      mul_le_mul_of_nonneg_left hF2 (by positivity)
    rw [div_mul_cancel₀ _ hn0.ne'] at this
    linarith
  have hCL : 1000 * L ≤ C * L := mul_le_mul_of_nonneg_right hC1 hL0.le
  have hd0 : (0 : ℝ) < ⌊L⌋₊ := by linarith
  refine key (by exact_mod_cast hd0) (by rw [hF]; exact hr) (by linarith) ?_
  have g1 : 3 * (C * L / n) * F.card / ⌊L⌋₊ ≤ 2 * C := by
    rw [div_le_iff₀ hd0]
    have : 2 * (C : ℝ) * (L - 1) ≤ 2 * C * ⌊L⌋₊ := mul_le_mul_of_nonneg_left hfl1 (by linarith)
    have : (C : ℝ) * 10 ≤ C * L := mul_le_mul_of_nonneg_left hL hC0.le
    linarith
  have hFp : (0 : ℝ) < F.card := by linarith
  have g2 : Real.log (3 * (C * L / n) * F.card / ⌊L⌋₊) ≤ Real.log (2 * C) :=
    Real.log_le_log (by positivity) g1
  have g3 : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have g4 : 2 * (⌊L⌋₊ : ℝ) * Real.log (3 * (C * L / n) * F.card / ⌊L⌋₊) ≤
      2 * L * Real.log (2 * C) :=
    (mul_le_mul_of_nonneg_left g2 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) g3)
  have g5 : L * (40 * Real.log (2 * C)) ≤ L * (2 * C) := mul_le_mul_of_nonneg_left hlog hL0.le
  linarith

private theorem red_dOf {Δ n k : ℕ} (hL : 1 ≤ Real.log n) (hk : (10 ^ 5 : ℝ) * Real.log n ≤ k) :
    dOf Δ n k ≤ 30 * (Δ + 4) := by
  refine Nat.ceil_le.2 ?_
  push_cast
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : 1000 * Real.log n / k ≤ 1 := by
    rw [div_le_one hk0]; linarith
  have h2 : Real.exp (1000 * Real.log n / k) ≤ 3 :=
    (Real.exp_le_exp.2 h1).trans Real.exp_one_lt_three.le
  have h3 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 10 * (Δ + 4))
  linarith

/-- Fixed sets of given sizes. -/
private theorem red_sets {n r : ℕ} (hr : 100 ≤ r) (hrn : 4 * r ≤ n) :
    ∃ Core Rest J₁ P₀ P₁ : Finset (Fin n), Core.card = r / 2 ∧ J₁.card = r / 50 ∧
      Core.card + Rest.card + J₁.card + r / 50 = r ∧ P₀.card = n / 4 ∧ P₁.card = n / 4 ∧
      Disjoint Core Rest ∧ Disjoint (Core ∪ Rest) J₁ ∧ Disjoint (Core ∪ Rest ∪ J₁) P₀ ∧
      Disjoint (Core ∪ Rest ∪ J₁ ∪ P₀) P₁ := by
  classical
  obtain ⟨J₀, -, h0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r - r / 50)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have c1 := le_card_sdiff J₀ univ
  rw [card_univ, Fintype.card_fin] at c1
  obtain ⟨P₀, h1, h1'⟩ := exists_subset_card_eq (s := univ \ J₀) (n := n / 4) (by omega)
  have c2 := le_card_sdiff P₀ (univ \ J₀)
  obtain ⟨P₁, h2, h2'⟩ := exists_subset_card_eq (s := (univ \ J₀) \ P₀) (n := n / 4) (by omega)
  obtain ⟨Core, h3, h3'⟩ := exists_subset_card_eq (s := J₀) (n := r / 2) (by omega)
  have c3 := card_sdiff_add_card_eq_card h3
  obtain ⟨J₁, h4, h4'⟩ := exists_subset_card_eq (s := J₀ \ Core) (n := r / 50) (by omega)
  have c4 := card_sdiff_add_card_eq_card h4
  have hsub : Core ∪ (J₀ \ Core) \ J₁ ∪ J₁ ⊆ J₀ := by
    refine union_subset (union_subset h3 (sdiff_subset.trans sdiff_subset)) (h4.trans sdiff_subset)
  refine ⟨Core, (J₀ \ Core) \ J₁, J₁, P₀, P₁, h3', h4', by omega, h1', h2', ?_, ?_, ?_, ?_⟩
  · exact disjoint_of_subset_right sdiff_subset disjoint_sdiff
  · rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_right h4 disjoint_sdiff, sdiff_disjoint⟩
  · exact disjoint_of_subset_left hsub (disjoint_of_subset_right h1 disjoint_sdiff)
  · rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_left hsub (disjoint_of_subset_right (h2.trans sdiff_subset)
      disjoint_sdiff), disjoint_of_subset_right h2 disjoint_sdiff⟩
end ReduceGPart

/-! ### The last round -/

section ReduceHPart
open Finset Filter

/-- The last round: a base structure from the device, completed by `levels_embed`. -/
private theorem red_last {n Δ b k qn Kl C₃ : ℕ} (hKl : 0 < Kl)
    (hlev : ∀ (w qn : ℕ) (Gb : SimpleGraph (Fin n))
      (cls : Fin n → Fin n) (W₀ Res M : Finset (Fin n)) (ι : Type) [Fintype ι] [DecidableEq ι]
      (u v : ι → Fin n) (κ : ι → ℕ),
      Disjoint W₀ Res → Disjoint W₀ M → Disjoint Res M → Function.Injective (Sum.elim u v) →
      (∀ i, u i ∉ W₀ ∧ u i ∉ Res ∧ u i ∉ M) → (∀ i, v i ∉ W₀ ∧ v i ∉ Res ∧ v i ∉ M) →
      Kl * dOf Δ n k ^ 2 * n ≤ C₃ * Real.log n * W₀.card →
      Kl * (W₀.card + Res.card + M.card + 2 * Fintype.card ι) ≤ n →
      8 * b * k * Fintype.card ι ≤ n → (∀ i, 2 * κ i ≤ k) →
      (∀ x ∈ W₀, ((W₀.filter fun y => cls y = cls x).card : ℝ) ≤ Real.log n) →
      (∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y) →
      (M = ∅ ∨ Kl * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3) →
      (∀ τ, w ≤ τ → τ ≤ Δ * w → ∃ z₀, z₀ + Res.card = τ + M.card + ∑ i, κ i ∧
        W₀.card ≤ 100 * (Δ + 1) * z₀ ∧ 2 * z₀ ≤ W₀.card) →
      BaseOK Δ w (W₀.card / (Kl * dOf Δ n k)) Gb cls W₀ Res M u v κ →
      Fail (logEdgeProb C₃ n) {G | Gb ⊔ G ∈ GoodT n Δ b k w qn} ≤ 1 / n)
    {G : SimpleGraph (Fin n)} {cls : Fin n → Fin n} {R W' W₀ Rabs Yr M : Finset (Fin n)}
    {N sg q r ρ T₀ KR : ℕ} {ι : Type} [Fintype ι] {u v : Fin N → Fin n}
    {ud vd : ι → Fin n} {κd : ι → ℕ} (hWR : Disjoint W' R) (hWW : W₀ ⊆ W')
    (hWc : W₀.card = r / 10 * q) (hRR : Rabs ⊆ R) (hu : ∀ i, u i ∈ R ∧ u i ∉ Rabs)
    (hv : ∀ i, v i ∈ R ∧ v i ∉ Rabs) (huv : Function.Injective (Sum.elim u v))
    (hRc : Rabs.card = ρ + 6 * (N * T₀))
    (hcq : ∀ x ∈ W₀, (W₀.filter fun y => cls y = cls x).card ≤ q)
    (hcls : ∀ x, x ∉ W₀ → ∀ y, cls x = cls y → x = y)
    (hB : ∀ Δ m₀, BaseOK Δ 0 m₀ G cls W₀ (Rabs ∪ Yr) M (Sum.elim u ud) (Sum.elim v vd)
      (Sum.elim (fun _ => 3 * sg + 6 * T₀) κd))
    -- the device
    (hYM : Disjoint Yr M) (hYO : Disjoint Yr (R ∪ W')) (hMO : Disjoint M (R ∪ W'))
    (hud : Function.Injective (Sum.elim ud vd))
    (hu' : ∀ i, ud i ∉ R ∪ W' ∧ ud i ∉ Yr ∧ ud i ∉ M)
    (hv' : ∀ i, vd i ∉ R ∪ W' ∧ vd i ∉ Yr ∧ vd i ∉ M)
    (hK1 : 2 * Kl * (Yr.card + M.card + 2 * Fintype.card ι) ≤ n)
    (hK2 : 16 * b * k * Fintype.card ι ≤ n) (hκd : ∀ i, 2 * κd i ≤ k)
    (hM : M = ∅ ∨ 2 * Kl * M.card ≤ qn ∧ (n : ℝ) ≤ qn * Real.log n ^ 3)
    (hc2 : ρ + Yr.card = M.card + ∑ i, κd i)
    -- numbers
    (hL : 1 ≤ Real.log n) (hk : (10 ^ 5 : ℝ) * Real.log n ≤ k) (hr : 1000 ≤ r)
    (hRR' : R.card ≤ KR * r) (hq : (q : ℝ) ≤ Real.log n)
    (hE : ((20 * Kl * (30 * (Δ + 4)) ^ 2 : ℕ) : ℝ) * n ≤ C₃ * Real.log n * (r * q))
    (hn1 : 2 * Kl * (r / 10 * q + KR * r + 2 * N) ≤ n) (hn2 : 16 * b * k * N ≤ n)
    (hκ : 2 * (3 * sg + 6 * T₀) ≤ k) (hz1 : r / 10 * q ≤ 24 * (N * sg))
    (hz2 : 12 * (N * sg) ≤ r / 10 * q) :
    Fail (logEdgeProb C₃ n) {G' | G ⊔ G' ∈ GoodT n Δ b k 0 qn} ≤ 1 / n := by
  classical
  rw [disjoint_union_right] at hYO hMO
  have hW₀R : Disjoint W₀ R := disjoint_of_subset_left hWW hWR
  have hnW : ∀ x ∈ R, x ∉ W₀ := fun x hx hx' => disjoint_left.1 hW₀R hx' hx
  have hnY : ∀ x ∈ R, x ∉ Yr := fun x hx hx' => disjoint_left.1 hYO.1 hx' hx
  have hnM : ∀ x ∈ R, x ∉ M := fun x hx hx' => disjoint_left.1 hMO.1 hx' hx
  have hRY : Disjoint Rabs Yr := disjoint_of_subset_left hRR hYO.1.symm
  have hd : dOf Δ n k ≤ 30 * (Δ + 4) := red_dOf hL hk
  have hsep : ∀ i j, Sum.elim u v i ≠ Sum.elim ud vd j := by
    have h1 : ∀ i, Sum.elim u v i ∈ R := by rintro (i | i); exacts [(hu i).1, (hv i).1]
    have h2 : ∀ j, Sum.elim ud vd j ∉ R := by
      rintro (j | j) h
      exacts [(hu' j).1 (mem_union_left _ h), (hv' j).1 (mem_union_left _ h)]
    exact fun i j e => h2 j (e ▸ h1 i)
  refine hlev 0 qn G cls W₀ (Rabs ∪ Yr) M (Fin N ⊕ ι) (Sum.elim u ud) (Sum.elim v vd)
    (Sum.elim (fun _ => 3 * sg + 6 * T₀) κd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcls ?_ ?_ (hB _ _)
  · rw [disjoint_union_right]
    exact ⟨disjoint_of_subset_right hRR hW₀R, disjoint_of_subset_left hWW hYO.2.symm⟩
  · exact disjoint_of_subset_left hWW hMO.2.symm
  · rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_left hRR hMO.1.symm, hYM⟩
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j)) h
    · rw [Sum.inl_injective (@huv (Sum.inl i) (Sum.inl j) h)]
    · exact absurd h (hsep (Sum.inl i) (Sum.inl j))
    · exact absurd (@huv (Sum.inl i) (Sum.inr j) h) (by simp)
    · exact absurd h (hsep (Sum.inl i) (Sum.inr j))
    · exact absurd h.symm (hsep (Sum.inl j) (Sum.inl i))
    · rw [Sum.inl_injective (@hud (Sum.inl i) (Sum.inl j) h)]
    · exact absurd h.symm (hsep (Sum.inr j) (Sum.inl i))
    · exact absurd (@hud (Sum.inl i) (Sum.inr j) h) (by simp)
    · exact absurd (@huv (Sum.inr i) (Sum.inl j) h) (by simp)
    · exact absurd h (hsep (Sum.inr i) (Sum.inl j))
    · rw [Sum.inr_injective (@huv (Sum.inr i) (Sum.inr j) h)]
    · exact absurd h (hsep (Sum.inr i) (Sum.inr j))
    · exact absurd h.symm (hsep (Sum.inl j) (Sum.inr i))
    · exact absurd (@hud (Sum.inr i) (Sum.inl j) h) (by simp)
    · exact absurd h.symm (hsep (Sum.inr j) (Sum.inr i))
    · rw [Sum.inr_injective (@hud (Sum.inr i) (Sum.inr j) h)]
  · rintro (i | i)
    · refine ⟨hnW _ (hu i).1, ?_, hnM _ (hu i).1⟩
      rw [mem_union, not_or]
      exact ⟨(hu i).2, hnY _ (hu i).1⟩
    · have h1 := hu' i
      rw [mem_union, not_or] at h1
      refine ⟨fun h => h1.1.2 (hWW h), ?_, h1.2.2⟩
      rw [mem_union, not_or]
      exact ⟨fun h => h1.1.1 (hRR h), h1.2.1⟩
  · rintro (i | i)
    · refine ⟨hnW _ (hv i).1, ?_, hnM _ (hv i).1⟩
      rw [mem_union, not_or]
      exact ⟨(hv i).2, hnY _ (hv i).1⟩
    · have h1 := hv' i
      rw [mem_union, not_or] at h1
      refine ⟨fun h => h1.1.2 (hWW h), ?_, h1.2.2⟩
      rw [mem_union, not_or]
      exact ⟨fun h => h1.1.1 (hRR h), h1.2.1⟩
  · rw [hWc]
    push_cast at hE ⊢
    have hd' : (dOf Δ n k : ℝ) ≤ 30 * (Δ + 4) := by exact_mod_cast hd
    have h1 : (dOf Δ n k : ℝ) ^ 2 ≤ (30 * (Δ + 4)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Kl * n)
    have h3 : (r : ℝ) ≤ 20 * (r / 10 : ℕ) := by
      exact_mod_cast (show r ≤ 20 * (r / 10) by omega)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ C₃ * Real.log n * q)
    linarith
  · rw [Fintype.card_sum, Fintype.card_fin, card_union_of_disjoint hRY, hWc]
    have h1 := card_le_card hRR
    have h2 : Kl * (r / 10 * q + (Rabs.card + Yr.card) + M.card + 2 * (N + Fintype.card ι)) ≤
        Kl * (r / 10 * q + KR * r + 2 * N) + Kl * (Yr.card + M.card + 2 * Fintype.card ι) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * Kl * (r / 10 * q + KR * r + 2 * N) = 2 * (Kl * (r / 10 * q + KR * r + 2 * N)) :=
      mul_assoc _ _ _
    have h4 : 2 * Kl * (Yr.card + M.card + 2 * Fintype.card ι) =
        2 * (Kl * (Yr.card + M.card + 2 * Fintype.card ι)) := mul_assoc _ _ _
    omega
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h1 : 16 * b * k * N = 2 * (8 * b * k * N) := by ring
    have h2 : 16 * b * k * Fintype.card ι = 2 * (8 * b * k * Fintype.card ι) := by ring
    rw [mul_add]
    omega
  · rintro (i | i)
    exacts [hκ, hκd i]
  · intro x hx
    exact le_trans (by exact_mod_cast hcq x hx) hq
  · refine hM.imp_right fun h => ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) h.1, h.2⟩
  · intro τ _ hτ
    have hτ0 : τ = 0 := by omega
    subst hτ0
    refine ⟨3 * (N * sg), ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hRY, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have : N * (3 * sg + 6 * T₀) = 3 * (N * sg) + 6 * (N * T₀) := by ring
      omega
    · rw [hWc]
      have : 100 * 1 * (3 * (N * sg)) ≤ 100 * (Δ + 1) * (3 * (N * sg)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    · omega
end ReduceHPart

/-! ### Bare paths longer than order `log n` -/

section ReducePart
open Finset Filter

/-- Reduction of Cases C and D to the construction of an absorbing device. The set `R` contains
between `r₀` and `KR * r₀` vertices, and at most half of all vertices have to be avoided. -/
private theorem cd_reduce : ∃ L₁ KR : ℕ, 0 < L₁ ∧ 0 < KR ∧ ∀ Δ b : ℕ, 0 < b → ∃ K : ℕ, 0 < K ∧
    ∀ K₃ : ℕ, K ≤ K₃ → ∃ K₄ : ℕ, ∀ C : ℕ, K₄ ≤ C → ∀ᶠ n : ℕ in atTop, ∀ k qn : ℕ,
    (L₁ : ℝ) * Real.log n ≤ k → k ≤ kHi n + 1 →
    (∀ (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n)), R ⊆ O → 2 * O.card ≤ n →
      n / (K₃ * k) + 1 ≤ R.card → R.card ≤ KR * (n / (K₃ * k) + 1) →
      DevProv n b k (n / (K₃ * k) + 1) qn K (logEdgeProb C n) R O Gb) →
    Fail (logEdgeProb (2 * C) n) (GoodT n Δ b k 0 qn) ≤ 20 / n := by
  classical
  obtain ⟨D₀, s₀, r₀, hD₀, -, hgad⟩ := rf_gadget 1000 (by norm_num)
  refine ⟨10 ^ 5, 40 * D₀ + 1, by norm_num, by omega, fun Δ b hb => ?_⟩
  obtain ⟨Kl, hKl, hlev⟩ := levels_embed Δ b hb
  refine ⟨2 * Kl, by omega, fun K₃ hK₃ => ?_⟩
  obtain ⟨c₀, hstar⟩ := red_star_round
  obtain ⟨E, hE⟩ : ∃ E, E = 20 * Kl * (30 * (Δ + 4)) ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * (Kl + 2000 * E * K₃ + 64 * D₀ * K₃ + c₀ + 1), fun C hC => ?_⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = C / 3 := ⟨_, rfl⟩
  have hC₃' : Kl + 2000 * E * K₃ + 64 * D₀ * K₃ + c₀ + 1 ≤ C₃ := by
    rw [hC₃, Nat.le_div_iff_mul_le (by norm_num)]; omega
  have hCC : 3 * C₃ ≤ C := by omega
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [red_num D₀ s₀ r₀ (40 * D₀ + 1) Kl E b K₃ C₃ (by omega) (by omega) (by omega)
    (by omega), hlev C₃ (by omega), hstar C₃ (by omega), red_log_pow (2 * C) 1,
    hlogT.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hnum hlev hstar hCn hL hn1
    k qn hk1 hk2 hdev
  have hk1' : (10 ^ 5 : ℝ) * Real.log n ≤ k := by
    norm_num at hk1 ⊢; exact hk1
  obtain ⟨r, hr⟩ : ∃ r, r = n / (K₃ * k) + 1 := ⟨_, rfl⟩
  rw [← hr] at hdev
  obtain ⟨s, q, h, N, sg, T₀, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
    f17, f18, f19, f20, f21, f22, f23, f24⟩ := hnum k hk1' hk2 r hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL0 : 0 < Real.log n := by linarith
  have hrn : 8 * r ≤ n := by
    have : r * 1 ≤ r * (⌊Real.log n⌋₊ + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hr0 : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hdl : 1 ≤ ⌊Real.log n⌋₊ := by omega
  -- the fixed sets
  obtain ⟨Core, Rest, J₁, P₀, P₁, g1, g2, g3, g4, g5, d1, d2, d3, d4⟩ :=
    red_sets (n := n) (r := r) (by omega) (by omega)
  -- densities
  rw [pow_one] at hCn
  have hC₃R : (0 : ℝ) < C₃ := by
    have : 0 < C₃ := by omega
    exact_mod_cast this
  have hCR : 3 * (C₃ : ℝ) ≤ C := by exact_mod_cast hCC
  have hsub : ∀ c : ℝ, c ≤ 2 * C → c * Real.log n ≤ n := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hL0.le).trans hCn
  -- round 1: stars
  have hall : Fail (logEdgeProb (2 * C) n) {G | ⊥ ⊔ G ∈ GoodT n Δ b k 0 qn} ≤
      (2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2) + (1 / n + (5 / n + 1 / n)) := by
    refine red_sprinkle (p₁ := logEdgeProb C₃ n) (p₂ := logEdgeProb (C + 2 * C₃) n)
      (red_lep_add hC₃R.le (by positivity) (by linarith) (hsub _ le_rfl)) ⊥
      (red_goodT_upper n Δ b k 0 qn)
      ((fail_inter _ _ _).trans (add_le_add (hstar P₀ r g4 f6) (hstar P₁ r g5 f6))) ?_
      (by positivity)
    rintro G₁ ⟨hG1, hG2⟩
    -- partners of `J₁`
    have hJ₁r : J₁.card ≤ r := by omega
    obtain ⟨c0, hc0, hc0'⟩ := stars (G := G₁) (J := J₁) (P := P₀) (q := 1) (fun U hU => by
      refine le_trans ?_ ((hG1 U ((card_le_card hU).trans hJ₁r)).trans
        (card_le_card (nbIn_mono le_rfl le_rfl sdiff_subset)))
      exact Nat.mul_le_mul_right _ hdl)
    obtain ⟨π, hπd⟩ : ∃ π : Fin n → Fin n, ∀ x, π x = c0 x 0 := ⟨fun x => c0 x 0, fun _ => rfl⟩
    have hπ1 : ∀ x ∈ J₁, π x ∈ P₀ ∧ G₁.Adj x (π x) := fun x hx => by
      rw [hπd]; exact hc0 x hx 0 (by omega)
    have hπ2 : Set.InjOn π J₁ := fun x hx y hy e => by
      rw [hπd, hπd] at e
      exact (hc0' x hx y hy 0 (by omega) 0 (by omega) e).1
    have hJ₂ : J₁.image π ⊆ P₀ := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact (hπ1 y hy).1
    obtain ⟨J, hJ⟩ : ∃ J, J = Core ∪ Rest ∪ J₁ ∪ J₁.image π := ⟨_, rfl⟩
    have d3' : Disjoint (Core ∪ Rest ∪ J₁) (J₁.image π) := disjoint_of_subset_right hJ₂ d3
    have hJP : Disjoint J P₁ := by
      rw [hJ]
      exact disjoint_of_subset_left (union_subset_union le_rfl hJ₂) d4
    have hJc : J.card = r := by
      rw [hJ, card_union_of_disjoint d3', card_union_of_disjoint d2, card_union_of_disjoint d1,
        card_image_of_injOn hπ2]
      omega
    -- the stars
    obtain ⟨c, hc1, hc2⟩ := stars (G := G₁) (J := J) (P := P₁) (q := s + q) (fun U hU => by
      refine le_trans ?_ ((hG2 U ((card_le_card hU).trans hJc.le)).trans
        (card_le_card (nbIn_mono le_rfl le_rfl sdiff_subset)))
      exact Nat.mul_le_mul_right _ f5)
    have hS1 : RedStars G₁ J c (s + q) := ⟨fun i hi t ht => (hc1 i hi t ht).2,
      fun i hi t ht h => disjoint_left.1 hJP h (hc1 i hi t ht).1, hc2⟩
    -- round 2: the gadget
    have hs0 : (0 : ℝ) < s := by
      have h1 : 0 < 2 * (D₀ : ℝ) * n := by
        have : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
        positivity
      by_contra hcon
      have h2 : (s : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
      rw [h2, mul_zero, mul_zero] at f7
      linarith
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 * D₀ * n / (Real.log n * (r * s)) := ⟨_, rfl⟩
    have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
    have hc₂1 : c₂ ≤ C₃ := by
      rw [hc₂, div_le_iff₀ (by positivity)]
      linarith
    have hpv : (logEdgeProb c₂ n : ℝ) * s * J.card = 2 * D₀ := by
      rw [red_lep hc₂0 (hsub _ (by linarith)), hJc, hc₂]
      field_simp
    have hexp : Real.exp (-Real.sqrt J.card) ≤ 1 / n := by
      rw [hJc, one_div]
      calc Real.exp (-Real.sqrt r) ≤ Real.exp (-Real.log n) := Real.exp_le_exp.2 (neg_le_neg f23)
        _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn0]
    refine red_sprinkle (p₁ := logEdgeProb c₂ n) (p₂ := logEdgeProb (C + C₃) n)
      (red_lep_add hc₂0 (by positivity) (by linarith) (hsub _ (by linarith))) _
      (red_goodT_upper n Δ b k 0 qn)
      ((hgad (Fin n) (logEdgeProb c₂ n) J c s (fun i hi i' hi' t ht t' ht' e =>
        hc2 i hi i' hi' t (by omega) t' (by omega) e) (by omega) f3 (by omega)
        (by rw [hpv]; have : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
            linarith)
        (by rw [hpv]; have : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
            linarith)).trans hexp) ?_ (by positivity)
    rintro G₂ ⟨M₁, hM₁, hM₁c⟩
    -- round 3: the device
    obtain ⟨R, hR⟩ : ∃ R, R = J ∪ M₁.image fun e => c e.1 e.2.2 := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ W', W' = (J ×ˢ range q).image fun x => c x.1 (s + x.2) := ⟨_, rfl⟩
    have hR1 : r ≤ R.card := by
      rw [← hJc, hR]; exact card_le_card subset_union_left
    have hR2 : R.card ≤ (40 * D₀ + 1) * r := by
      have h1 : R.card ≤ J.card + M₁.card := by
        rw [hR]
        exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      rw [hJc] at h1 hM₁c
      have h2 : (40 * D₀ + 1) * r = 40 * D₀ * r + r := by ring
      omega
    have hW'c : W'.card ≤ r * q := by
      rw [hW']
      refine card_image_le.trans ?_
      rw [card_product, card_range, hJc]
    have hdev' := hdev R (R ∪ W') ((⊥ ⊔ G₁) ⊔ G₂) subset_union_left (by
      have := card_union_le R W'
      omega) hR1 hR2
    refine red_sprinkle (p₁ := logEdgeProb C n) (p₂ := logEdgeProb C₃ n)
      (red_lep_add (Nat.cast_nonneg _) hC₃R.le le_rfl (hsub _ (by linarith))) _
      (red_goodT_upper n Δ b k 0 qn) hdev' ?_ (by positivity)
    rintro G₃ ⟨B, Yr, M, ι, iF, iD, ud, vd, κd, ρ, hd1, -, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10,
      hd11, hd12, hd13, hd14, hd15, hd16⟩
    -- round 4: the levels
    have hG₁ : G₁ ≤ ((⊥ ⊔ G₁) ⊔ G₂) ⊔ G₃ := le_sup_right.trans (le_sup_left.trans le_sup_left)
    have hG₂ : G₂ ≤ ((⊥ ⊔ G₁) ⊔ G₂) ⊔ G₃ := le_sup_right.trans le_sup_left
    obtain ⟨w1, cls, W₀, Rabs, u, v, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := red_det
      (G := ((⊥ ⊔ G₁) ⊔ G₂) ⊔ G₃) (s := s) (q := q) (h := h) (N := N) (sg := sg) (T₀ := T₀) hJ d1 d2
      d3' hπ2 (fun x hx => hG₁ (hπ1 x hx).2)
      ⟨fun i hi t ht => hG₁ (hS1.adj i hi t ht), hS1.notMem, hS1.inj⟩
      (red_gadget_mono hG₂ hM₁) hR hW' hd1 (by rw [hJc]; exact hd3) hd5 hd14
      (by rw [hJc]; exact hd15) (by rw [hJc]; exact hd16)
      (by rw [hJc]; exact f1) (by rw [hJc]; exact g1) (by rw [hJc]; exact g2)
      (by rw [hJc]; exact f15) (by rw [hJc]; exact f16) f8 f17 f18 f19 (by rw [hJc]; exact f20)
    rw [hJc] at w3
    exact red_last hKl (fun w qn Gb cls W₀ Res M ι _ _ u v κ =>
      hlev k f24 hk2 w qn Gb cls W₀ Res M ι u v κ) w1 w2 w3 w4 w5 w6 w7
      w8 w9 w10 w11 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14
      hL hk1' (by omega) hR2 f9 (by rw [← hE]; exact f10) f11 f13 f14 f21 f22
  have e1 : {G : SimpleGraph (Fin n) | ⊥ ⊔ G ∈ GoodT n Δ b k 0 qn} = GoodT n Δ b k 0 qn := by
    ext G
    simp only [bot_sup_eq, Set.mem_ofPred_eq]
  rw [e1] at hall
  refine hall.trans ?_
  have h2 : 2 / (n : ℝ) ^ 2 ≤ 2 / n := by
    refine div_le_div_of_nonneg_left (by norm_num) hn0 ?_
    rw [pow_two]
    exact le_mul_of_one_le_left hn0.le hn1'
  have h3 : (20 : ℝ) / n = 2 / n + 2 / n + (1 / n + (5 / n + 1 / n)) + 9 / n := by ring
  have h4 : (0 : ℝ) ≤ 9 / n := by positivity
  linarith
end ReducePart

/-! ### Absorbers for single vertices -/

section CaseDAPart
open Finset

section Lists
variable {V : Type*}

/-- The path through a ladder with rungs `(x, P, y)` ending at `z`, started on the left side
(`true`) or on the right side (`false`). -/
private def casedLad : Bool → List (V × List V × V) → V → List V
  | _, [], z => [z]
  | true, e :: t, z => e.1 :: (e.2.1 ++ e.2.2 :: casedLad false t z)
  | false, e :: t, z => e.2.2 :: (e.2.1.reverse ++ e.1 :: casedLad true t z)

private lemma cased_lad_perm (z : V) : ∀ (t : List (V × List V × V)) (b : Bool),
    (casedLad b t z).Perm (t.flatMap (fun e => e.1 :: (e.2.1 ++ [e.2.2])) ++ [z])
  | [], b => by cases b <;> simp [casedLad]
  | e :: t, true => by
    have := cased_lad_perm z t false
    simp only [casedLad, List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append]
    exact ((this.cons _).append_left _).cons _
  | e :: t, false => by
    have := cased_lad_perm z t true
    simp only [casedLad, List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append]
    have h1 : (e.2.1.reverse ++ e.1 :: casedLad true t z).Perm
        (e.1 :: (e.2.1 ++ (t.flatMap (fun e => e.1 :: (e.2.1 ++ [e.2.2])) ++ [z]))) :=
      List.perm_middle.trans (((List.reverse_perm _).append this).cons _)
    refine (h1.cons _).trans ((List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_))
    exact List.perm_middle.symm

private lemma cased_lad_end (z : V) : ∀ (t : List (V × List V × V)) (b : Bool),
    ∃ l, casedLad b t z = l ++ [z]
  | [], b => ⟨[], by cases b <;> rfl⟩
  | e :: t, true => by
    obtain ⟨l, hl⟩ := cased_lad_end z t false
    exact ⟨e.1 :: (e.2.1 ++ e.2.2 :: l), by simp [casedLad, hl]⟩
  | e :: t, false => by
    obtain ⟨l, hl⟩ := cased_lad_end z t true
    exact ⟨e.2.2 :: (e.2.1.reverse ++ e.1 :: l), by simp [casedLad, hl]⟩

private lemma cased_lad_chain {r : V → V → Prop} (hr : ∀ x y, r x y → r y x) (z : V) :
    ∀ (t : List (V × List V × V)) (b : Bool) (s : V),
      (s :: (t.map (fun e => if b then e.1 else e.2.2) ++ [z])).IsChain r →
      (t.map (fun e => if b then e.2.2 else e.1) ++ [z]).IsChain r →
      (∀ e ∈ t, (e.1 :: (e.2.1 ++ [e.2.2])).IsChain r) → (s :: casedLad b t z).IsChain r
  | [], b, s, h, _, _ => by cases b <;> simpa [casedLad] using h
  | e :: t, true, s, h, h', hP => by
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons, ite_true] at h h'
    simp only [casedLad, List.isChain_cons_cons]
    refine ⟨h.1, ?_⟩
    rw [← List.cons_append, List.isChain_split]
    exact ⟨hP e List.mem_cons_self, cased_lad_chain hr z t false _ (by simpa using h')
      (by simpa using h.2.tail) fun e' he' => hP e' (List.mem_cons_of_mem _ he')⟩
  | e :: t, false, s, h, h', hP => by
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons, Bool.false_eq_true,
      ite_false] at h h'
    simp only [casedLad, List.isChain_cons_cons]
    refine ⟨h.1, ?_⟩
    rw [← List.cons_append, List.isChain_split]
    refine ⟨?_, cased_lad_chain hr z t true _ (by simpa using h')
      (by simpa using h.2.tail) fun e' he' => hP e' (List.mem_cons_of_mem _ he')⟩
    have h1 := hP e List.mem_cons_self
    rw [← List.isChain_reverse] at h1
    have h2 : (e.1 :: (e.2.1 ++ [e.2.2])).reverse = e.2.2 :: e.2.1.reverse ++ [e.1] := by simp
    rw [h2] at h1
    exact h1.imp fun a b hab => hr _ _ hab

/-- Chaining routes `link j` with walks from `b j` to `a (j + 1)`. -/
private lemma cased_concat {r : V → V → Prop} (a b : ℕ → V) (link p : ℕ → List V) (l : ℕ)
    (h1 : ∀ j ≤ l, (a j :: (link j ++ [b j])).IsChain r)
    (h2 : ∀ j < l, (b j :: (p j ++ [a (j + 1)])).IsChain r) :
    (a 0 :: (((List.range l).flatMap fun j => link j ++ b j :: (p j ++ [a (j + 1)])) ++
      (link l ++ [b l]))).IsChain r := by
  induction l with
  | zero => simpa using h1 0 le_rfl
  | succ l ih =>
    have h3 := ih (fun j hj => h1 j (by omega)) fun j hj => h2 j (by omega)
    have h4 := h1 (l + 1) le_rfl
    have h5 := h2 l (by omega)
    have e1 : a 0 :: (((List.range (l + 1)).flatMap fun j => link j ++ b j :: (p j ++ [a (j + 1)]))
        ++ (link (l + 1) ++ [b (l + 1)])) =
        (a 0 :: ((List.range l).flatMap fun j => link j ++ b j :: (p j ++ [a (j + 1)])) ++ link l)
          ++ b l :: (p l ++ a (l + 1) :: (link (l + 1) ++ [b (l + 1)])) := by
      simp [List.range_succ]
    rw [e1, List.isChain_split]
    refine ⟨by simpa using h3, ?_⟩
    rw [← List.cons_append, List.isChain_split]
    exact ⟨by simpa using h5, h4⟩

private lemma cased_range_chain {r : V → V → Prop} (w : ℕ → V) (n : ℕ)
    (h : ∀ j < n, r (w j) (w (j + 1))) : ((List.range (n + 1)).map w).IsChain r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (List.range (n + 1 + 1)).map w = (List.range n).map w ++ w n :: [w (n + 1)] := by
      simp [List.range_succ]
    rw [e1, List.isChain_split]
    refine ⟨?_, by simpa using h n (by omega)⟩
    have := ih fun j hj => h j (by omega)
    simpa [List.range_succ] using this

private lemma cased_range_ends (w : ℕ → V) (q : ℕ) :
    w 0 :: ((List.range q).map (fun t => w (t + 1)) ++ [w (q + 1)]) =
      (List.range (q + 2)).map w := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ]
  simp

private lemma cased_length_flatMap (f : ℕ → List V) (c : ℕ) :
    ((List.range c).flatMap f).length = ∑ j ∈ Finset.range c, (f j).length := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.range_succ, Finset.sum_range_succ, ih]

end Lists

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Lists that together have no more entries than distinct entries are duplicate-free and
pairwise disjoint. -/
private lemma cased_count {ι : Type*} [Fintype ι] (mid : ι → List V)
    (h : ∑ i, (mid i).length ≤ (cov mid).card) :
    (∀ i, (mid i).Nodup) ∧ ∀ i j, i ≠ j → (mid i).Disjoint (mid j) := by
  classical
  have key : ((univ : Finset ι).toList.map mid).flatten.Nodup := by
    have e1 : ((univ : Finset ι).toList.map mid).flatten.toFinset = cov mid := by
      ext x; simp [cov]
    have e2 : ((univ : Finset ι).toList.map mid).flatten.length = ∑ i, (mid i).length := by
      rw [List.length_flatten, List.map_map, ← Finset.sum_map_toList]; rfl
    rw [← List.dedup_eq_self]
    refine (List.dedup_sublist _).eq_of_length_le ?_
    rw [← List.card_toFinset, e1, e2]
    exact h
  rw [List.nodup_flatten, List.pairwise_map] at key
  refine ⟨fun i => key.1 _ (List.mem_map.2 ⟨i, by simp, rfl⟩), fun i j hij => ?_⟩
  have : Std.Symm fun a b => (mid a).Disjoint (mid b) := ⟨fun _ _ h => h.symm⟩
  exact key.2.forall (by simp) (by simp) hij

/-- `Ext.link_all` for index sets, with paths as functions, all of the same length. -/
private theorem cased_links {G : SimpleGraph V} {m d D h : ℕ} {A : Finset V} {r : V → ℕ}
    (hE : Ext G m A r) (hG : Joined G m) (hm : 0 < m) (hd : ∀ x, r x ≤ d) (hD : 2 ≤ D)
    (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m) (hr : ∀ x, D ≤ r x) {ι : Type*} (S : Finset ι)
    (a b : ι → V) (ha : ∀ i ∈ S, a i ∈ A) (hb : ∀ i ∈ S, b i ∈ A)
    (haa : ∀ i ∈ S, ∀ j ∈ S, a i = a j → i = j) (hbb : ∀ i ∈ S, ∀ j ∈ S, b i = b j → i = j)
    (hab : ∀ i ∈ S, ∀ j ∈ S, a i ≠ b j) (q : ℕ) (hq : 2 * h ≤ q)
    (hroom : A.card + S.card * q + 12 * (d + D) * m ≤ Fintype.card V) :
    ∃ (w : ι → ℕ → V) (N : Finset V), Disjoint N A ∧ N.card = S.card * q ∧
      (∀ i ∈ S, w i 0 = a i ∧ w i (q + 1) = b i) ∧
      (∀ i ∈ S, ∀ j ≤ q, G.Adj (w i j) (w i (j + 1))) ∧
      (∀ y, y ∈ N ↔ ∃ i ∈ S, ∃ j < q, w i (j + 1) = y) ∧
      (∀ i ∈ S, ∀ i' ∈ S, ∀ j ≤ q + 1, ∀ j' ≤ q + 1, w i j = w i' j' → i = i' ∧ j = j') ∧
      ∃ r' : V → ℕ, Ext G m (A ∪ N) r' ∧ (∀ x, r' x ≤ r x) ∧ ∀ x, r x - 1 ≤ r' x := by
  classical
  let e := S.equivFin
  have hes : ∀ t : Fin S.card, ((e.symm t : S) : ι) ∈ S := fun t => (e.symm t).2
  obtain ⟨mid, hR, hlen, hdis, r', hr', hr1, hr2, -⟩ := Ext.link_all hE hG hm hd hD hh hh'
    (fun x _ => hr x) (fun t : Fin S.card => a (e.symm t)) (fun t => b (e.symm t))
    (fun t => ha _ (hes t)) (fun t => hb _ (hes t))
    (by
      rintro (t | t) (t' | t') h
      · exact congrArg Sum.inl (e.symm.injective (Subtype.ext (haa _ (hes t) _ (hes t') h)))
      · exact (hab _ (hes t) _ (hes t') h).elim
      · exact (hab _ (hes t') _ (hes t) h.symm).elim
      · exact congrArg Sum.inr (e.symm.injective (Subtype.ext (hbb _ (hes t) _ (hes t') h))))
    (fun t => hr _) (fun t => hr _) (fun _ => q) (fun _ => hq) (by simpa using hroom)
  let L : Fin S.card → List V := fun t => a (e.symm t) :: (mid t ++ [b (e.symm t)])
  have hLlen : ∀ t, (L t).length = q + 2 := fun t => by simp [L, hlen t]
  have hcovA : ∀ t, ∀ x ∈ mid t, x ∉ A := fun t x hx =>
    disjoint_left.1 hdis (mem_biUnion.2 ⟨t, mem_univ _, List.mem_toFinset.2 hx⟩)
  have hLnd : ∀ t, (L t).Nodup := by
    intro t
    simp only [L, List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append]
    refine ⟨⟨fun hx => hcovA t _ hx (ha _ (hes t)), hab _ (hes t) _ (hes t)⟩, hR.nodup t,
      by simp, ?_⟩
    rintro x hx y rfl rfl
    exact hcovA t _ hx (hb _ (hes t))
  have hLL : ∀ t t' x, x ∈ L t → x ∈ L t' → t = t' := by
    intro t t' x hx hx'
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx hx'
    have iaa := fun h => e.symm.injective (Subtype.ext (haa _ (hes t) _ (hes t') h))
    have ibb := fun h => e.symm.injective (Subtype.ext (hbb _ (hes t) _ (hes t') h))
    rcases hx with hx | hx | hx <;> rcases hx' with hx' | hx' | hx'
    · exact iaa (hx.symm.trans hx')
    · exact (hcovA t' x hx' (hx ▸ ha _ (hes t))).elim
    · exact (hab _ (hes t) _ (hes t') (hx.symm.trans hx')).elim
    · exact (hcovA t x hx (hx' ▸ ha _ (hes t'))).elim
    · by_contra hne
      exact hR.disj t t' hne hx hx'
    · exact (hcovA t x hx (hx' ▸ hb _ (hes t'))).elim
    · exact (hab _ (hes t') _ (hes t) (hx'.symm.trans hx)).elim
    · exact (hcovA t' x hx' (hx ▸ hb _ (hes t))).elim
    · exact ibb (hx.symm.trans hx')
  let w : ι → ℕ → V := fun i j => if h : i ∈ S then (L (e ⟨i, h⟩)).getD j (a i) else a i
  have hw : ∀ i (hi : i ∈ S) j (hj : j ≤ q + 1),
      w i j = (L (e ⟨i, hi⟩))[j]'(by rw [hLlen]; omega) := by
    intro i hi j hj
    simp only [w, hi, dite_true]
    exact (List.getElem_eq_getD _).symm
  have hee : ∀ i (hi : i ∈ S), ((e.symm (e ⟨i, hi⟩) : S) : ι) = i := fun i hi => by simp
  have hwm : ∀ i (hi : i ∈ S) j (hj : j < q), w i (j + 1) = (mid (e ⟨i, hi⟩))[j]'(by
      rw [hlen]; exact hj) := by
    intro i hi j hj
    rw [hw i hi _ (by omega)]
    simp only [L, List.getElem_cons_succ]
    exact List.getElem_append_left _
  refine ⟨w, cov mid, hdis, ?_, ?_, ?_, ?_, ?_, r', hr', hr1, hr2⟩
  · rw [cov, card_biUnion]
    · simp [List.toFinset_card_of_nodup (hR.nodup _), hlen]
    · intro t _ t' _ hne
      exact List.disjoint_toFinset_iff_disjoint.2 (hR.disj t t' hne)
  · intro i hi
    refine ⟨?_, ?_⟩
    · rw [hw i hi 0 (by omega)]
      simp [L]
    · rw [hw i hi (q + 1) le_rfl]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hlen])]
      simp
  · intro i hi j hj
    rw [hw i hi j (by omega), hw i hi (j + 1) (by omega)]
    exact List.isChain_iff_getElem.1 (hR.route (e ⟨i, hi⟩)) j (by
      have := hLlen (e ⟨i, hi⟩); simp only [L] at this; omega)
  · intro y
    simp only [cov, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
      refine ⟨_, hes t, j, by rwa [hlen] at hj, ?_⟩
      rw [hwm _ (hes t) j (by rwa [hlen] at hj)]
      simp
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨e ⟨i, hi⟩, by rw [hwm i hi j hj]; exact List.getElem_mem _⟩
  · intro i hi i' hi' j hj j' hj' heq
    rw [hw i hi j hj, hw i' hi' j' hj'] at heq
    have h1 : e ⟨i, hi⟩ = e ⟨i', hi'⟩ := hLL _ _ _ (List.getElem_mem _)
      (by rw [heq]; exact List.getElem_mem _)
    have h2 : i = i' := congrArg Subtype.val (e.injective h1)
    subst h2
    exact ⟨rfl, (hLnd _).getElem_inj_iff.1 heq⟩
end CaseDAPart

/-! ### Building all absorbers -/

section CaseDBPart
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tasks `u i, v i`, each with `c` absorbers for the vertices `z i j`, whose private neighbours
are `x0 i j` and `y1 i j`: there is a set `S` such that for every choice of one absorber for each
task, `S` and the chosen vertices are split into routes, of the same length. -/
private theorem cased_build {G : SimpleGraph V} {m D h c : ℕ} {A : Finset V} {I : Type} [Fintype I]
    (hG : Joined G m) (hm : 0 < m) (hE : Ext G m A fun _ => D + 2) (hD : 2 ≤ D)
    (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m) (h1 : 1 ≤ h) (x0 y1 z : I → ℕ → V) (u v : I → V)
    (hxA : ∀ i, ∀ j < c, x0 i j ∈ A) (hyA : ∀ i, ∀ j < c, y1 i j ∈ A)
    (huA : ∀ i, u i ∈ A) (hvA : ∀ i, v i ∈ A)
    (hxx : ∀ i, ∀ j < c, ∀ i', ∀ j' < c, x0 i j = x0 i' j' → i = i' ∧ j = j')
    (hyy : ∀ i, ∀ j < c, ∀ i', ∀ j' < c, y1 i j = y1 i' j' → i = i' ∧ j = j')
    (hxy : ∀ i, ∀ j < c, ∀ i', ∀ j' < c, x0 i j ≠ y1 i' j')
    (huu : ∀ i i', u i = u i' → i = i') (hvv : ∀ i i', v i = v i' → i = i')
    (huv : ∀ i i', u i ≠ v i') (hux : ∀ i i', ∀ j < c, u i ≠ x0 i' j)
    (hvx : ∀ i i', ∀ j < c, v i ≠ x0 i' j)
    (hzx : ∀ i, ∀ j < c, G.Adj (z i j) (x0 i j)) (hzy : ∀ i, ∀ j < c, G.Adj (z i j) (y1 i j))
    (hroom : A.card + Fintype.card I * (c * (2 * h + 2 * h * h) + (c + 1) * (2 * h)) +
      12 * (2 * D + 2) * m ≤ Fintype.card V) :
    ∃ S : Finset V, (∀ y ∈ S, y ∉ A ∨ (∃ i, ∃ j < c, y = x0 i j) ∨ ∃ i, ∃ j < c, y = y1 i j) ∧
      ∀ g : I → ℕ, (∀ i, g i < c) → (∀ i i', z i (g i) = z i' (g i') → i = i') →
        (∀ i, z i (g i) ∉ S) → ∃ mid : I → List V, RouteSys G u v mid ∧
          (∀ i, (mid i).length = c * (2 * h * h + 4 * h + 2) + 2 * h + 1) ∧
          cov mid = S ∪ univ.image fun i => z i (g i) := by
  classical
  -- the closing paths of the absorbers
  let S₁ : Finset (I × ℕ) := univ ×ˢ range c
  have hS₁ : ∀ p : I × ℕ, p ∈ S₁ ↔ p.2 < c := fun p => by simp [S₁]
  have cS₁ : S₁.card = Fintype.card I * c := by simp [S₁]
  let S₂ : Finset ((I × ℕ) × ℕ) := S₁ ×ˢ range h
  have hS₂ : ∀ p : (I × ℕ) × ℕ, p ∈ S₂ ↔ p.1.2 < c ∧ p.2 < h := fun p => by
    simp only [S₂, mem_product, hS₁, mem_range]
  have cS₂ : S₂.card = Fintype.card I * c * h := by simp [S₂, cS₁]
  let S₃ : Finset (I × ℕ) := univ ×ˢ range (c + 1)
  have hS₃ : ∀ p : I × ℕ, p ∈ S₃ ↔ p.2 < c + 1 := fun p => by simp [S₃]
  have cS₃ : S₃.card = Fintype.card I * (c + 1) := by simp [S₃]
  have hroom' : A.card + Fintype.card I * c * (2 * h) + Fintype.card I * c * h * (2 * h) +
      Fintype.card I * (c + 1) * (2 * h) + 12 * (D + 2 + D) * m ≤ Fintype.card V := by
    refine le_trans (le_of_eq ?_) hroom
    ring
  obtain ⟨w₁, N₁, dN₁, cN₁, e₁, a₁, m₁, i₁, r₁, hE₁, hr₁, hr₁'⟩ := cased_links hE hG hm
    (fun _ => le_rfl) hD hh hh' (fun _ => by omega) S₁ (fun p => x0 p.1 p.2)
    (fun p => y1 p.1 p.2) (fun p hp => hxA _ _ ((hS₁ p).1 hp)) (fun p hp => hyA _ _ ((hS₁ p).1 hp))
    (fun p hp q hq hpq => Prod.ext_iff.2 (hxx _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq) hpq))
    (fun p hp q hq hpq => Prod.ext_iff.2 (hyy _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq) hpq))
    (fun p hp q hq => hxy _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq)) (2 * h) le_rfl
    (by rw [cS₁]; omega)
  have hw₁ : ∀ p ∈ S₁, ∀ j, 1 ≤ j → j ≤ 2 * h → w₁ p j ∈ N₁ := fun p hp j hj hj' =>
    (m₁ _).2 ⟨p, hp, j - 1, by omega, by rw [Nat.sub_add_cancel hj]⟩
  -- the rungs
  have hrung : ∀ p ∈ S₁, ∀ j, 1 ≤ j → j ≤ 2 * h + 1 → w₁ p j ∈ A ∪ N₁ := by
    intro p hp j hj hj'
    rcases Nat.lt_or_ge (2 * h) j with h2 | h2
    · obtain rfl : j = 2 * h + 1 := by omega
      rw [(e₁ p hp).2]
      exact mem_union_left _ (hyA _ _ ((hS₁ p).1 hp))
    · exact mem_union_right _ (hw₁ p hp j hj h2)
  obtain ⟨w₂, N₂, dN₂, cN₂, e₂, a₂, m₂, i₂, r₂, hE₂, hr₂, hr₂'⟩ := cased_links hE₁ hG hm
    (d := D + 2) hr₁ hD hh hh' (fun x => (by omega : D ≤ D + 2 - 1).trans (hr₁' x)) S₂
    (fun p => w₁ p.1 (p.2 + 1)) (fun p => w₁ p.1 (2 * h + 1 - p.2))
    (fun p hp => hrung _ ((hS₁ _).2 ((hS₂ p).1 hp).1) _ (by omega) (by
      have := ((hS₂ p).1 hp).2; omega))
    (fun p hp => hrung _ ((hS₁ _).2 ((hS₂ p).1 hp).1) _ (by
      have := ((hS₂ p).1 hp).2; omega) (by omega))
    (fun p hp q hq hpq => by
      have hp' := (hS₂ p).1 hp
      have hq' := (hS₂ q).1 hq
      have := i₁ _ ((hS₁ _).2 hp'.1) _ ((hS₁ _).2 hq'.1) _ (by omega) _ (by omega) hpq
      exact Prod.ext this.1 (by omega))
    (fun p hp q hq hpq => by
      have hp' := (hS₂ p).1 hp
      have hq' := (hS₂ q).1 hq
      have := i₁ _ ((hS₁ _).2 hp'.1) _ ((hS₁ _).2 hq'.1) _ (by omega) _ (by omega) hpq
      exact Prod.ext this.1 (by omega))
    (fun p hp q hq hpq => by
      have hp' := (hS₂ p).1 hp
      have hq' := (hS₂ q).1 hq
      have := i₁ _ ((hS₁ _).2 hp'.1) _ ((hS₁ _).2 hq'.1) _ (by omega) _ (by omega) hpq
      omega)
    (2 * h) le_rfl (by rw [cS₂, card_union_of_disjoint dN₁.symm, cN₁, cS₁]; omega)
  -- the links between the absorbers
  let a : I → ℕ → V := fun i j => if j = 0 then u i else w₁ (i, j - 1) (h + 1)
  let b : I → ℕ → V := fun i j => if j < c then x0 i j else v i
  have ha0 : ∀ i, a i 0 = u i := fun i => by simp [a]
  have has : ∀ i j, a i (j + 1) = w₁ (i, j) (h + 1) := fun i j => by simp [a]
  have hb : ∀ i, ∀ j < c, b i j = x0 i j := fun i j hj => by simp [b, hj]
  have hbc : ∀ i, b i c = v i := fun i => by simp [b]
  have hy0 : ∀ i, ∀ j < c, w₁ (i, j) (h + 1) ∈ N₁ := fun i j hj =>
    hw₁ _ ((hS₁ _).2 hj) _ (by omega) (by omega)
  have hN₁A : ∀ y ∈ N₁, y ∉ A := fun y hy => disjoint_left.1 dN₁ hy
  have haA : ∀ i, ∀ j < c + 1, a i j ∈ A ∪ N₁ := by
    intro i j hj
    rcases j with _ | j
    · rw [ha0]; exact mem_union_left _ (huA i)
    · rw [has]; exact mem_union_right _ (hy0 i j (by omega))
  have hbA : ∀ i, ∀ j < c + 1, b i j ∈ A := by
    intro i j hj
    rcases Nat.lt_or_ge j c with h2 | h2
    · rw [hb i j h2]; exact hxA i j h2
    · obtain rfl : j = c := by omega
      rw [hbc]; exact hvA i
  obtain ⟨w₃, N₃, dN₃, cN₃, e₃, a₃, m₃, i₃, -⟩ := cased_links hE₂ hG hm
    (d := D + 2) (fun x => (hr₂ x).trans (hr₁ x)) hD hh hh'
    (fun x => by have := hr₁' x; have := hr₂' x; omega) S₃
    (fun p => a p.1 p.2) (fun p => b p.1 p.2)
    (fun p hp => mem_union_left _ (haA _ _ ((hS₃ p).1 hp)))
    (fun p hp => mem_union_left _ (mem_union_left _ (hbA _ _ ((hS₃ p).1 hp))))
    (by
      rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
      rw [hS₃] at hp hq
      simp only at hp hq hpq
      rcases j with _ | j <;> rcases j' with _ | j'
      · rw [ha0, ha0] at hpq
        rw [huu _ _ hpq]
      · rw [ha0, has] at hpq
        exact (hN₁A _ (hy0 i' j' (by omega)) (hpq ▸ huA i)).elim
      · rw [ha0, has] at hpq
        exact (hN₁A _ (hy0 i j (by omega)) (hpq ▸ huA i')).elim
      · rw [has, has] at hpq
        have := i₁ _ ((hS₁ (i, j)).2 (by simpa using hp)) _ ((hS₁ (i', j')).2 (by simpa using hq))
          _ (by omega) _ (by omega) hpq
        simp only [Prod.mk.injEq] at this
        rw [this.1.1, this.1.2])
    (by
      rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
      rw [hS₃] at hp hq
      simp only at hp hq hpq
      rcases Nat.lt_or_ge j c with h2 | h2 <;> rcases Nat.lt_or_ge j' c with h3 | h3
      · rw [hb _ _ h2, hb _ _ h3] at hpq
        have := hxx _ _ h2 _ _ h3 hpq
        rw [this.1, this.2]
      · obtain rfl : j' = c := by omega
        rw [hb _ _ h2, hbc] at hpq
        exact (hvx _ _ _ h2 hpq.symm).elim
      · obtain rfl : j = c := by omega
        rw [hb _ _ h3, hbc] at hpq
        exact (hvx _ _ _ h3 hpq).elim
      · obtain rfl : j = c := by omega
        obtain rfl : j' = j := by omega
        rw [hbc, hbc] at hpq
        rw [hvv _ _ hpq])
    (by
      rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
      rw [hS₃] at hp hq
      simp only at hp hq hpq
      rcases j with _ | j
      · rw [ha0] at hpq
        rcases Nat.lt_or_ge j' c with h3 | h3
        · rw [hb _ _ h3] at hpq
          exact hux _ _ _ h3 hpq
        · obtain rfl : j' = c := by omega
          rw [hbc] at hpq
          exact huv _ _ hpq
      · rw [has] at hpq
        exact hN₁A _ (hy0 i j (by omega)) (hpq ▸ hbA i' j' hq))
    (2 * h) le_rfl (by
      rw [cS₃, card_union_of_disjoint dN₂.symm, card_union_of_disjoint dN₁.symm, cN₁, cN₂, cS₁, cS₂]
      omega)
  -- everything except the chosen vertices
  let X := S₁.image fun p => x0 p.1 p.2
  let Y := S₁.image fun p => y1 p.1 p.2
  have hXA : ∀ y ∈ X, y ∈ A := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact hxA _ _ ((hS₁ p).1 hp)
  have hYA : ∀ y ∈ Y, y ∈ A := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact hyA _ _ ((hS₁ p).1 hp)
  have cX : X.card = Fintype.card I * c := by
    rw [card_image_of_injOn, cS₁]
    intro p hp q hq hpq
    exact Prod.ext_iff.2 (hxx _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq) hpq)
  have cY : Y.card = Fintype.card I * c := by
    rw [card_image_of_injOn, cS₁]
    intro p hp q hq hpq
    exact Prod.ext_iff.2 (hyy _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq) hpq)
  have dXY : Disjoint X Y := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨q, hq, hpq⟩ := mem_image.1 hy'
    exact hxy _ _ ((hS₁ p).1 hp) _ _ ((hS₁ q).1 hq) hpq.symm
  have dXYA : ∀ y ∈ X ∪ Y, y ∈ A := fun y hy => (mem_union.1 hy).elim (hXA y) (hYA y)
  have cS : (N₁ ∪ N₂ ∪ N₃ ∪ (X ∪ Y)).card = Fintype.card I * (c * (2 * h * h + 4 * h + 2) +
      2 * h) := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
      card_union_of_disjoint dXY, cN₁, cN₂, cN₃, cX, cY, cS₁, cS₂, cS₃]
    · ring
    · exact (disjoint_union_right.1 dN₂).2.symm
    · rw [disjoint_union_left]
      exact ⟨(disjoint_union_right.1 (disjoint_union_right.1 dN₃).1).2.symm,
        (disjoint_union_right.1 dN₃).2.symm⟩
    · rw [disjoint_left]
      intro y hy hy'
      have hyA := dXYA y hy'
      simp only [mem_union] at hy
      rcases hy with (hy | hy) | hy
      · exact hN₁A y hy hyA
      · exact disjoint_left.1 dN₂ hy (mem_union_left _ hyA)
      · exact disjoint_left.1 dN₃ hy (mem_union_left _ (mem_union_left _ hyA))
  refine ⟨N₁ ∪ N₂ ∪ N₃ ∪ (X ∪ Y), ?_, fun g hg hgi hgS => ?_⟩
  · intro y hy
    simp only [mem_union] at hy
    rcases hy with ((hy | hy) | hy) | hy | hy
    · exact Or.inl (hN₁A y hy)
    · exact Or.inl fun hyA => disjoint_left.1 dN₂ hy (mem_union_left _ hyA)
    · exact Or.inl fun hyA => disjoint_left.1 dN₃ hy (mem_union_left _ (mem_union_left _ hyA))
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact Or.inr (Or.inl ⟨p.1, p.2, (hS₁ p).1 hp, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact Or.inr (Or.inr ⟨p.1, p.2, (hS₁ p).1 hp, rfl⟩)
  -- the routes
  let link : I → ℕ → List V := fun i j => (List.range (2 * h)).map fun t => w₃ (i, j) (t + 1)
  let rung : I → ℕ → ℕ → List V := fun i j s =>
    (List.range (2 * h)).map fun t => w₂ ((i, j), s) (t + 1)
  let trip : I → ℕ → List (V × List V × V) := fun i j => (List.range h).map fun s =>
    (w₁ (i, j) (s + 1), rung i j s, w₁ (i, j) (2 * h + 1 - s))
  let lad : I → ℕ → List V := fun i j =>
    if g i = j then z i j :: casedLad false (trip i j) (w₁ (i, j) (h + 1))
    else casedLad true (trip i j) (w₁ (i, j) (h + 1))
  have hladend : ∀ i j, ∃ l, lad i j = l ++ [w₁ (i, j) (h + 1)] := by
    intro i j
    simp only [lad]
    split_ifs
    · obtain ⟨l, hl⟩ := cased_lad_end (w₁ (i, j) (h + 1)) (trip i j) false
      exact ⟨z i j :: l, by rw [hl]; rfl⟩
    · exact cased_lad_end _ _ _
  choose p hp using hladend
  have hlink : ∀ i, ∀ j ≤ c, (a i j :: (link i j ++ [b i j])).IsChain G.Adj := by
    intro i j hj
    have hS : (i, j) ∈ S₃ := (hS₃ _).2 (by simp only; omega)
    have h2 := cased_range_ends (w₃ (i, j)) (2 * h)
    rw [(e₃ _ hS).1, (e₃ _ hS).2] at h2
    simp only [link]
    rw [h2]
    exact cased_range_chain _ _ fun t ht => a₃ _ hS t (by omega)
  have hsidel : ∀ i, ∀ j < c, (x0 i j :: ((trip i j).map (fun e => e.1) ++
      [w₁ (i, j) (h + 1)])).IsChain G.Adj := by
    intro i j hj
    have hS : (i, j) ∈ S₁ := (hS₁ _).2 hj
    have h2 := cased_range_ends (w₁ (i, j)) h
    rw [(e₁ _ hS).1] at h2
    have h3 : (trip i j).map (fun e => e.1) = (List.range h).map fun t => w₁ (i, j) (t + 1) := by
      simp [trip, Function.comp_def]
    rw [h3, h2]
    exact cased_range_chain _ _ fun t ht => a₁ _ hS t (by omega)
  have hsider : ∀ i, ∀ j < c, (z i j :: ((trip i j).map (fun e => e.2.2) ++
      [w₁ (i, j) (h + 1)])).IsChain G.Adj := by
    intro i j hj
    have hS : (i, j) ∈ S₁ := (hS₁ _).2 hj
    let w' : ℕ → V := fun t => if t = 0 then z i j else w₁ (i, j) (2 * h + 2 - t)
    have h2 := cased_range_ends w' h
    have h3 : (trip i j).map (fun e => e.2.2) = (List.range h).map fun t => w' (t + 1) := by
      simp only [trip, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [w', Function.comp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      congr 1; omega
    have h4 : w' (h + 1) = w₁ (i, j) (h + 1) := by
      simp only [w', Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      congr 1; omega
    rw [h3, ← h4, show z i j = w' 0 by simp [w'], h2]
    refine cased_range_chain _ _ fun t ht => ?_
    rcases t with _ | t
    · have h5 : w' 1 = y1 i j := by
        simp only [w', one_ne_zero, ite_false]
        exact (e₁ _ hS).2
      rw [show w' 0 = z i j by simp [w'], h5]
      exact hzy i j hj
    · have h5 := (a₁ _ hS (2 * h - t) (by omega)).symm
      simp only [w', Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      convert h5 using 2 <;> omega
  have hrungc : ∀ i, ∀ j < c, ∀ e ∈ trip i j, (e.1 :: (e.2.1 ++ [e.2.2])).IsChain G.Adj := by
    intro i j hj e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hs
    have hS : ((i, j), s) ∈ S₂ := (hS₂ _).2 ⟨hj, hs⟩
    have h2 := cased_range_ends (w₂ ((i, j), s)) (2 * h)
    rw [(e₂ _ hS).1, (e₂ _ hS).2] at h2
    simp only [rung]
    rw [h2]
    exact cased_range_chain _ _ fun t ht => a₂ _ hS t (by omega)
  have hladc : ∀ i, ∀ j < c, (b i j :: (p i j ++ [a i (j + 1)])).IsChain G.Adj := by
    intro i j hj
    rw [has, ← hp, hb i j hj]
    simp only [lad]
    split_ifs
    · rw [List.isChain_cons_cons]
      exact ⟨(hzx i j hj).symm, cased_lad_chain (fun _ _ h => h.symm) _ _ _ _
        (by simpa using hsider i j hj) (by simpa using (hsidel i j hj).tail) (hrungc i j hj)⟩
    · exact cased_lad_chain (fun _ _ h => h.symm) _ _ _ _
        (by simpa using hsidel i j hj) (by simpa using (hsider i j hj).tail) (hrungc i j hj)
  let mid : I → List V := fun i =>
    ((List.range c).flatMap fun j => link i j ++ b i j :: (p i j ++ [a i (j + 1)])) ++ link i c
  have hroute : ∀ i, Route G (u i) (v i) (mid i) := by
    intro i
    have h2 := cased_concat (a i) (b i) (link i) (p i) c (hlink i) (hladc i)
    rw [ha0, hbc] at h2
    simpa [Route, mid] using h2
  -- lengths
  have hperm : ∀ i j, ((lad i j).Perm (((if g i = j then [z i j] else []) ++
      (trip i j).flatMap (fun e => e.1 :: (e.2.1 ++ [e.2.2]))) ++ [w₁ (i, j) (h + 1)])) := by
    intro i j
    simp only [lad]
    split_ifs
    · exact (cased_lad_perm _ _ _).cons _
    · exact cased_lad_perm _ _ _
  have hladl : ∀ i j, (lad i j).length = (if g i = j then 1 else 0) + (2 * h * h + 2 * h + 1) := by
    intro i j
    rw [(hperm i j).length_eq]
    simp only [List.length_append, trip, List.flatMap_map, cased_length_flatMap, rung,
      List.length_cons, List.length_map, List.length_range, List.length_nil, sum_const, card_range,
      smul_eq_mul]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> ring
  have hlen : ∀ i, (mid i).length = c * (2 * h * h + 4 * h + 2) + 2 * h + 1 := by
    intro i
    have h2 : ∀ j, (link i j ++ b i j :: (p i j ++ [a i (j + 1)])).length =
        (if g i = j then 1 else 0) + (2 * h * h + 4 * h + 2) := by
      intro j
      rw [has, ← hp, List.length_append, List.length_cons, hladl]
      simp only [link, List.length_map, List.length_range]
      ring
    simp only [mid, List.length_append, cased_length_flatMap, h2, sum_add_distrib, sum_const,
      card_range, smul_eq_mul, sum_ite_eq, mem_range, hg i, ite_true, link, List.length_map,
      List.length_range]
    ring
  -- the routes cover everything
  have hin : ∀ i, ∀ j < c, ∀ y, (y ∈ link i j ∨ y = x0 i j ∨ y ∈ lad i j) → y ∈ mid i := by
    intro i j hj y hy
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩)
    rw [has, ← hp, hb i j hj, List.mem_append, List.mem_cons]
    exact hy
  have hladm : ∀ i j y, ((g i = j ∧ y = z i j) ∨ y = w₁ (i, j) (h + 1) ∨ ∃ s < h,
      y = w₁ (i, j) (s + 1) ∨ y = w₁ (i, j) (2 * h + 1 - s) ∨ y ∈ rung i j s) → y ∈ lad i j := by
    intro i j y hy
    rw [(hperm i j).mem_iff]
    simp only [List.mem_append, List.mem_flatMap, trip, List.mem_map, List.mem_range,
      List.mem_singleton]
    rcases hy with ⟨h2, rfl⟩ | rfl | ⟨s, hs, hy⟩
    · exact Or.inl (Or.inl (by simp [h2]))
    · exact Or.inr rfl
    · refine Or.inl (Or.inr ⟨_, ⟨s, hs, rfl⟩, ?_⟩)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto
  have hsub : N₁ ∪ N₂ ∪ N₃ ∪ (X ∪ Y) ∪ univ.image (fun i => z i (g i)) ⊆ cov mid := by
    have hcov : ∀ i y, y ∈ mid i → y ∈ cov mid := fun i y hy =>
      mem_biUnion.2 ⟨i, mem_univ _, List.mem_toFinset.2 hy⟩
    intro y hy
    simp only [mem_union] at hy
    rcases hy with (((hy | hy) | hy) | hy | hy) | hy
    · obtain ⟨⟨i, j⟩, hS, t, ht, rfl⟩ := (m₁ y).1 hy
      refine hcov i _ (hin i j ((hS₁ _).1 hS) _ (Or.inr (Or.inr (hladm i j _ ?_))))
      rcases lt_trichotomy t h with h2 | h2 | h2
      · exact Or.inr (Or.inr ⟨t, h2, Or.inl rfl⟩)
      · exact Or.inr (Or.inl (by rw [h2]))
      · refine Or.inr (Or.inr ⟨2 * h - t, by omega, Or.inr (Or.inl ?_)⟩)
        congr 1; omega
    · obtain ⟨⟨⟨i, j⟩, s⟩, hS, t, ht, rfl⟩ := (m₂ y).1 hy
      have hS' := (hS₂ _).1 hS
      refine hcov i _ (hin i j hS'.1 _ (Or.inr (Or.inr (hladm i j _ (Or.inr (Or.inr
        ⟨s, hS'.2, Or.inr (Or.inr ?_)⟩))))))
      exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
    · obtain ⟨⟨i, j⟩, hS, t, ht, rfl⟩ := (m₃ y).1 hy
      have hS' : j < c + 1 := (hS₃ _).1 hS
      have h2 : w₃ (i, j) (t + 1) ∈ link i j := List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
      rcases Nat.lt_or_ge j c with h3 | h3
      · exact hcov i _ (hin i j h3 _ (Or.inl h2))
      · obtain rfl : j = c := by omega
        exact hcov i _ (List.mem_append_right _ h2)
    · obtain ⟨⟨i, j⟩, hS, rfl⟩ := mem_image.1 hy
      exact hcov i _ (hin i j ((hS₁ _).1 hS) _ (Or.inr (Or.inl rfl)))
    · obtain ⟨⟨i, j⟩, hS, rfl⟩ := mem_image.1 hy
      refine hcov i _ (hin i j ((hS₁ _).1 hS) _ (Or.inr (Or.inr (hladm i j _ (Or.inr (Or.inr
        ⟨0, by omega, Or.inr (Or.inl ?_)⟩))))))
      exact (e₁ _ hS).2.symm
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact hcov i _ (hin i _ (hg i) _ (Or.inr (Or.inr (hladm i _ _ (Or.inl ⟨rfl, rfl⟩)))))
  have hcard : (N₁ ∪ N₂ ∪ N₃ ∪ (X ∪ Y) ∪ univ.image (fun i => z i (g i))).card =
      ∑ i, (mid i).length := by
    rw [card_union_of_disjoint, cS, card_image_of_injective _ fun i i' => hgi i i']
    · simp only [hlen, sum_const, card_univ, smul_eq_mul]
      ring
    · rw [disjoint_right]
      intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact hgS i
  have hc := cased_count mid (hcard ▸ card_le_card hsub)
  refine ⟨mid, ⟨hroute, hc.1, hc.2⟩, hlen, (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [hcard]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => List.toFinset_card_le _)
end CaseDBPart

/-! ### Candidates from a sparse template -/

section CaseDCPart
open Finset

/-- `exists_sparse_joined` on an arbitrary finite set, with a small set of exceptional vertices of
large degree. -/
private lemma cased_sparse_on (a : ℕ) (ha : 0 < a) : ∃ K N₀ : ℕ, ∀ {W : Type} [Fintype W]
    [DecidableEq W] (J : Finset W), N₀ ≤ J.card → ∃ H : SimpleGraph W,
      (∀ m, J.card ≤ a * m → JoinedOn H J m) ∧ ∃ D : Finset W,
        (∀ m, 0 < m → J.card ≤ a * m → D.card ≤ m) ∧ ∀ s, s ∉ D → (nbIn H {s} univ).card ≤ K := by
  classical
  obtain ⟨K, N₀, h⟩ := exists_sparse_joined a ha
  refine ⟨K * a, N₀, fun {W} _ _ J hJ => ?_⟩
  obtain ⟨H, E, hE, hEc, hH⟩ := h J.card hJ
  let e := J.equivFin
  let H' : SimpleGraph W :=
    { Adj := fun s t => ∃ (hs : s ∈ J) (ht : t ∈ J), H.Adj (e ⟨s, hs⟩) (e ⟨t, ht⟩)
      symm := ⟨fun _ _ ⟨hs, ht, h⟩ => ⟨ht, hs, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => H.loopless.irrefl _ h⟩ }
  let deg : Fin J.card → ℕ := fun x => (E.filter fun p => p.1 = x).card
  let D : Finset W := J.attach.image Subtype.val |>.filter fun s =>
    ∃ hs : s ∈ J, K * a < deg (e ⟨s, hs⟩)
  refine ⟨H', fun m hm X hX Y hY hXm hYm hXY => ?_, D, fun m hm0 hm => ?_, fun s hs => ?_⟩
  · let f : W → Finset (Fin J.card) := fun s => if hs : s ∈ J then {e ⟨s, hs⟩} else ∅
    let im : Finset W → Finset (Fin J.card) := fun X => X.attach.biUnion fun s => f s
    have him : ∀ X ⊆ J, ∀ i, i ∈ im X ↔ ((e.symm i : J) : W) ∈ X := by
      intro X hX i
      simp only [im, mem_biUnion, mem_attach, true_and, Subtype.exists, f]
      constructor
      · rintro ⟨s, hs, hi⟩
        rw [dite_eq_left_of_eq_true (eq_true (hX hs)), mem_singleton] at hi
        rw [hi]
        simpa using hs
      · intro hi
        exact ⟨_, hi, by simp⟩
    have himc : ∀ X ⊆ J, (im X).card = X.card := by
      intro X hX
      refine card_bij (fun i _ => ((e.symm i : J) : W)) (fun i hi => (him X hX i).1 hi)
        (fun i _ j _ hij => e.symm.injective (Subtype.ext hij))
        fun s hs => ⟨e ⟨s, hX hs⟩, (him X hX _).2 (by simpa using hs), by simp⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hH (im X) (im Y)
      (disjoint_left.2 fun i hi hi' =>
        disjoint_left.1 hXY ((him X hX i).1 hi) ((him Y hY i).1 hi'))
      (by rw [himc X hX]; exact hm.trans (Nat.mul_le_mul_left a hXm))
      (by rw [himc Y hY]; exact hm.trans (Nat.mul_le_mul_left a hYm))
    exact ⟨_, (him X hX x).1 hx, _, (him Y hY y).1 hy, (e.symm x).2, (e.symm y).2, by
      simpa using hxy⟩
  · have h1 : D.card * (K * a + 1) ≤ E.card := by
      have h2 : D.card = ((univ : Finset (Fin J.card)).filter fun x => K * a < deg x).card := by
        refine card_bij' (fun s _ => if hs : s ∈ J then e ⟨s, hs⟩ else e ⟨s, by
            by_contra; simp_all [D]⟩) (fun i _ => ((e.symm i : J) : W)) ?_ ?_ ?_ ?_
        · intro s hs
          obtain ⟨-, hs, h3⟩ := mem_filter.1 hs
          simpa [hs] using h3
        · intro i hi
          exact mem_filter.2 ⟨by simp, (e.symm i).2, by simpa using hi⟩
        · intro s hs
          obtain ⟨-, hs, h3⟩ := mem_filter.1 hs
          simp [hs]
        · intro i hi
          simp
      rw [h2]
      calc _ ≤ ∑ x ∈ univ.filter fun x => K * a < deg x, deg x := by
            rw [← smul_eq_mul]
            exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x, deg x := sum_le_sum_of_subset (subset_univ _)
        _ = E.card := (card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)).symm
    by_contra hc
    have h3 : (m + 1) * (K * a + 1) ≤ D.card * (K * a + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : K * J.card ≤ K * (a * m) := Nat.mul_le_mul_left K hm
    nlinarith
  · by_cases hsJ : s ∈ J
    · have h1 : deg (e ⟨s, hsJ⟩) ≤ K * a := by
        by_contra hc
        exact hs (mem_filter.2 ⟨by simpa using hsJ, hsJ, not_le.1 hc⟩)
      refine le_trans ?_ h1
      refine card_le_card_of_injOn
        (fun t => if ht : t ∈ J then (e ⟨s, hsJ⟩, e ⟨t, ht⟩) else (e ⟨s, hsJ⟩, e ⟨s, hsJ⟩)) ?_ ?_
      · intro t ht
        obtain ⟨-, x, hx, hxt⟩ := mem_nbIn.1 (mem_coe.1 ht)
        obtain rfl := mem_singleton.1 hx
        obtain ⟨_, ht, hst⟩ := hxt
        simp only [ht, dite_true, coe_filter, Set.mem_ofPred_eq, and_true]
        exact hE _ _ hst
      · intro t ht t' ht' htt
        obtain ⟨-, x, hx, hxt⟩ := mem_nbIn.1 (mem_coe.1 ht)
        obtain ⟨-, x', hx', hxt'⟩ := mem_nbIn.1 (mem_coe.1 ht')
        obtain ⟨_, ht, -⟩ := hxt
        obtain ⟨_, ht', -⟩ := hxt'
        simp only [ht, ht', dite_true, Prod.mk.injEq, true_and] at htt
        exact congrArg Subtype.val (e.injective htt)
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · refine eq_empty_of_forall_notMem fun t ht => ?_
        obtain ⟨-, x, hx, hxt⟩ := mem_nbIn.1 ht
        obtain rfl := mem_singleton.1 hx
        exact hsJ hxt.1

/-- Listing a nonempty set of at most `c` elements by `c` numbers. -/
private lemma cased_enum {W : Type*} (s : Finset W) (hs : s.Nonempty) (c : ℕ) (hc : s.card ≤ c) :
    ∃ φ : ℕ → W, (∀ j, φ j ∈ s) ∧ ∀ y ∈ s, ∃ j < c, φ j = y := by
  classical
  obtain ⟨y₀, hy₀⟩ := hs
  refine ⟨fun j => s.toList.getD j y₀, fun j => ?_, fun y hy => ?_⟩
  · rcases Nat.lt_or_ge j s.toList.length with h | h
    · simp only
      rw [← List.getElem_eq_getD (h := h)]
      exact mem_toList.1 (List.getElem_mem _)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]
      exact hy₀
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_toList.2 hy)
    exact ⟨j, by rw [length_toList] at hj; omega, (List.getElem_eq_getD _).symm⟩

/-- The template: `x` tasks with `c` candidates each, such that every set `U` of `ρ` vertices of
`R \ B`, together with `Y'`, is a system of distinct representatives. -/
private theorem cased_template (KR : ℕ) : ∃ c q N₀ : ℕ, 0 < c ∧ ∀ r₀, N₀ ≤ r₀ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (R Y : Finset V), Disjoint Y R → Y.card = R.card →
    r₀ ≤ R.card → R.card ≤ KR * r₀ → ∃ (x ρ : ℕ) (B Y' : Finset V) (nb : Fin x → ℕ → V),
      B ⊆ R ∧ Y' ⊆ Y ∧ 1000 * B.card ≤ r₀ ∧ x ≤ 2 * R.card ∧
      (∀ i, ∀ j < c, nb i j ∈ Y' ∪ (R \ B)) ∧
      (∀ y, (((univ : Finset (Fin x)) ×ˢ range c).filter fun p => nb p.1 p.2 = y).card ≤ q) ∧
      1000 * R.card ≤ 1000 * ρ + 51 * r₀ ∧ 1000 * ρ + 49 * r₀ ≤ 1000 * R.card ∧
      ρ ≤ (R \ B).card ∧ ∀ U ⊆ R \ B, U.card = ρ → ∃ g : Fin x → ℕ, (∀ i, g i < c) ∧
        (∀ i i', nb i (g i) = nb i' (g i') → i = i') ∧
        univ.image (fun i => nb i (g i)) = Y' ∪ U := by
  classical
  obtain ⟨K, N₀, hK⟩ := cased_sparse_on (40000 * KR + 1) (by omega)
  refine ⟨K + 1, K * (K + 1), max N₀ 5000, by omega, fun r₀ hr₀ {V} _ _ R Y hYR hYc hR hR' => ?_⟩
  have hr1 : N₀ ≤ r₀ := (le_max_left _ _).trans hr₀
  have hr2 : 5000 ≤ r₀ := (le_max_right _ _).trans hr₀
  let x₀ := 2 * R.card - r₀ / 20
  have hx₀ : x₀ = 2 * R.card - r₀ / 20 := rfl
  let X : Finset (Fin x₀ ⊕ V) := univ.map Function.Embedding.inl
  let i₂ : V ↪ Fin x₀ ⊕ V := Function.Embedding.inr
  have hi₂ : ∀ {Z : Finset V} {y : V}, Sum.inr y ∈ Z.map i₂ ↔ y ∈ Z := by
    intro Z y; simp [i₂]
  have hi₂' : ∀ {Z : Finset V} {y : Fin x₀}, Sum.inl y ∉ Z.map i₂ := by
    intro Z y; simp [i₂]
  have dXY : ∀ Z : Finset V, Disjoint X (Z.map i₂) := by
    intro Z
    rw [disjoint_left]
    rintro (y | y) hy hy'
    · exact hi₂' hy'
    · simp [X] at hy
  have dYR : Disjoint (Y.map i₂) (R.map i₂) := (disjoint_map i₂).2 hYR
  let J := X ∪ Y.map i₂ ∪ R.map i₂
  have cX : X.card = x₀ := by simp [X]
  have cJ : J.card = x₀ + Y.card + R.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨dXY R, dYR⟩),
      card_union_of_disjoint (dXY Y), cX, card_map, card_map]
  obtain ⟨H, hJ, D, hD, hdeg⟩ := hK J (by omega)
  let m := r₀ / 5000
  have hm : 5000 * m ≤ r₀ ∧ r₀ ≤ 10000 * m := by omega
  have hJm : J.card ≤ (40000 * KR + 1) * m := by
    have h1 : KR * r₀ ≤ KR * (10000 * m) := Nat.mul_le_mul_left KR hm.2
    have h2 : (40000 * KR + 1) * m = 4 * (KR * (10000 * m)) + m := by ring
    omega
  have hDm := hD m (by omega) hJm
  have hsd : ∀ Z : Finset (Fin x₀ ⊕ V), Z.card ≤ (Z \ D).card + m := fun Z => by
    have := le_card_sdiff D Z
    omega
  obtain ⟨B₂, -, hB₂, hmatch⟩ := tmpl_matching (H := H) (X := X \ D) (Y := Y.map i₂ \ D)
    (R := R.map i₂ \ D) (m := m) (by omega) ((dXY Y).mono sdiff_subset sdiff_subset)
    ((dXY R).mono sdiff_subset sdiff_subset) (dYR.mono sdiff_subset sdiff_subset)
    ((hJ m hJm).mono le_rfl (union_subset_union (union_subset_union sdiff_subset sdiff_subset)
      sdiff_subset) le_rfl)
    (by have := hsd X; omega) (by have := hsd (Y.map i₂); rw [card_map] at this; omega)
  -- the good parts
  let X' := (X \ D) \ B₂
  let Y' := Y.filter fun y => (Sum.inr y : Fin x₀ ⊕ V) ∉ D ∧ (Sum.inr y : Fin x₀ ⊕ V) ∉ B₂
  let B := R.filter fun y => (Sum.inr y : Fin x₀ ⊕ V) ∈ D ∨ (Sum.inr y : Fin x₀ ⊕ V) ∈ B₂
  have hY'm : (Y.map i₂ \ D) \ B₂ = Y'.map i₂ := by
    ext (y | y)
    · simp only [mem_sdiff, hi₂', false_and]
    · simp only [mem_sdiff, hi₂, Y', mem_filter, and_assoc]
  have hRm : (R.map i₂ \ D) \ B₂ = (R \ B).map i₂ := by
    ext (y | y)
    · simp only [mem_sdiff, hi₂', false_and]
    · simp only [mem_sdiff, hi₂, B, mem_filter]
      tauto
  have hsd2 : ∀ Z : Finset (Fin x₀ ⊕ V), Z.card ≤ ((Z \ D) \ B₂).card + 3 * m := fun Z => by
    have := le_card_sdiff B₂ (Z \ D)
    have := hsd Z
    omega
  have hX'c : x₀ ≤ X'.card + 3 * m := cX.ge.trans (hsd2 X)
  have hX'c' : X'.card ≤ x₀ :=
    (card_le_card (sdiff_subset.trans sdiff_subset)).trans cX.le
  have hY'c : Y.card ≤ Y'.card + 3 * m := by
    have := hsd2 (Y.map i₂)
    rwa [hY'm, card_map, card_map] at this
  have hY'c' : Y'.card ≤ Y.card := card_le_card (filter_subset _ _)
  have hRc : R.card ≤ (R \ B).card + 3 * m := by
    have := hsd2 (R.map i₂)
    rwa [hRm, card_map, card_map] at this
  have hBR : B ⊆ R := filter_subset _ _
  have hBc : B.card ≤ 3 * m := by
    have := card_sdiff_add_card_eq_card hBR
    omega
  -- matchings in terms of `V`
  have hM : ∀ U ⊆ R \ B, U.card = X'.card - Y'.card → ∃ f : Fin x₀ ⊕ V → V, Set.InjOn f X' ∧
      X'.image f = Y' ∪ U ∧ ∀ s ∈ X', H.Adj s (Sum.inr (f s)) := by
    intro U hU hUc
    obtain ⟨f, hf, hfi, hfa⟩ := hmatch (U.map i₂) (by rw [hRm]; exact map_subset_map.2 hU)
      (by rw [hY'm, card_map, card_map]; change _ = X'.card; omega)
    rw [hY'm, ← map_union] at hfi hfa
    have hf' : ∀ s ∈ X', ∃ y ∈ Y' ∪ U, f s = Sum.inr y := by
      intro s hs
      obtain ⟨y, hy, hys⟩ := mem_map.1 (hfa s hs).1
      exact ⟨y, hy, hys.symm⟩
    obtain ⟨v₀, -⟩ : R.Nonempty := card_pos.1 (by omega)
    let f' : Fin x₀ ⊕ V → V := fun s => (f s).elim (fun _ => v₀) id
    have hf'' : ∀ s ∈ X', f' s ∈ Y' ∪ U ∧ f s = Sum.inr (f' s) := by
      intro s hs
      obtain ⟨y, hy, hys⟩ := hf' s hs
      simp only [f', hys, Sum.elim_inr, id]
      exact ⟨hy, trivial⟩
    refine ⟨f', fun s hs t ht hst => ?_, ?_, fun s hs => ?_⟩
    · refine hf hs ht ?_
      rw [(hf'' s hs).2, (hf'' t ht).2, hst]
    · refine eq_of_subset_of_card_le (image_subset_iff.2 fun s hs => (hf'' s hs).1) ?_
      rw [card_image_of_injOn]
      · have h1 : (X'.image f).card = X'.card := card_image_of_injOn hf
        change (X'.image f) = _ at hfi
        rw [← h1, hfi, card_map]
      · intro s hs t ht hst
        refine hf hs ht ?_
        rw [(hf'' s hs).2, (hf'' t ht).2, hst]
    · rw [← (hf'' s hs).2]
      exact (hfa s hs).2
  have hρ : X'.card - Y'.card ≤ (R \ B).card := by omega
  -- the candidates
  let L : Fin x₀ ⊕ V → Finset V := fun s =>
    (Y' ∪ (R \ B)).filter fun y => H.Adj s (Sum.inr y)
  have hXD : ∀ s ∈ X', s ∉ D := fun s hs => (mem_sdiff.1 (mem_sdiff.1 hs).1).2
  have hLne : ∀ s ∈ X', (L s).Nonempty := by
    intro s hs
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hρ
    obtain ⟨f, -, hfi, hfa⟩ := hM U hU hUc
    refine ⟨f s, mem_filter.2 ⟨?_, hfa s hs⟩⟩
    have : f s ∈ Y' ∪ U := hfi ▸ mem_image_of_mem f hs
    exact union_subset_union le_rfl hU this
  have hLc : ∀ s ∈ X', (L s).card ≤ K + 1 := by
    intro s hs
    refine (card_le_card_of_injOn (t := nbIn H {s} univ) (fun y => (Sum.inr y : Fin x₀ ⊕ V))
      (fun y hy => ?_) (fun y _ y' _ h => Sum.inr_injective h)).trans
        ((hdeg s (hXD s hs)).trans (Nat.le_succ _))
    exact mem_coe.2 (mem_nbIn.2 ⟨mem_univ _, s, mem_singleton_self s,
      (mem_filter.1 (mem_coe.1 hy)).2⟩)
  let e := X'.equivFin
  have he : ∀ i, ((e.symm i : X') : Fin x₀ ⊕ V) ∈ X' := fun i => (e.symm i).2
  choose nb hnb hnb' using fun i => cased_enum _ (hLne _ (he i)) _ (hLc _ (he i))
  refine ⟨X'.card, X'.card - Y'.card, B, Y', nb, hBR, filter_subset _ _, by omega, by omega,
    fun i j _ => (mem_filter.1 (hnb i j)).1, fun y => ?_, by omega, by omega, hρ,
    fun U hU hUc => ?_⟩
  · by_cases hy : y ∈ Y' ∪ (R \ B)
    · have hyD : (Sum.inr y : Fin x₀ ⊕ V) ∉ D := by
        rcases mem_union.1 hy with hy | hy
        · exact (mem_filter.1 hy).2.1
        · intro h
          exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, Or.inl h⟩)
      calc _ ≤ (nbIn H {Sum.inr y} univ ×ˢ range (K + 1)).card := by
            refine card_le_card_of_injOn
              (fun p => (((e.symm p.1 : X') : Fin x₀ ⊕ V), p.2)) ?_ ?_
            · intro p hp
              obtain ⟨hp, hpy⟩ := mem_filter.1 (mem_coe.1 hp)
              refine mem_coe.2 (mem_product.2 ⟨mem_nbIn.2 ⟨mem_univ _, _, mem_singleton_self _, ?_⟩,
                (mem_product.1 hp).2⟩)
              have := (mem_filter.1 (hnb p.1 p.2)).2
              rw [hpy] at this
              exact this.symm
            · intro p _ p' _ hpp
              simp only [Prod.mk.injEq] at hpp
              exact Prod.ext (e.symm.injective (Subtype.ext hpp.1)) hpp.2
        _ ≤ _ := by
            rw [card_product, card_range]
            exact Nat.mul_le_mul_right _ (hdeg _ hyD)
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · refine filter_eq_empty_iff.2 fun p _ hpy => hy ?_
        rw [← hpy]
        exact (mem_filter.1 (hnb p.1 p.2)).1
  · obtain ⟨f, hf, hfi, hfa⟩ := hM U hU hUc
    have h1 : ∀ i, ∃ j < K + 1, nb i j = f (e.symm i) := by
      intro i
      refine hnb' i _ (mem_filter.2 ⟨?_, hfa _ (he i)⟩)
      have : f (e.symm i) ∈ Y' ∪ U := hfi ▸ mem_image_of_mem f (he i)
      exact union_subset_union le_rfl hU this
    choose g hg hg' using h1
    refine ⟨g, hg, fun i i' hii => ?_, ?_⟩
    · rw [hg', hg'] at hii
      exact e.symm.injective (Subtype.ext (hf (he i) (he i') hii))
    · rw [← hfi]
      ext y
      simp only [mem_image, mem_univ, true_and, hg']
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, he i, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨e ⟨s, hs⟩, by simp⟩
end CaseDCPart

/-! ### The device made of absorbers -/

section CaseDDPart
open Finset

/-- Numbering the elements of each fibre. -/
private lemma cased_rank {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (q : ℕ)
    (h : ∀ y, (S.filter fun a => f a = y).card ≤ q) : ∃ rk : α → ℕ, (∀ a ∈ S, rk a < q) ∧
      ∀ a ∈ S, ∀ a' ∈ S, f a = f a' → rk a = rk a' → a = a' := by
  classical
  refine ⟨fun a => (S.filter fun a' => f a' = f a).toList.idxOf a, fun a ha => ?_,
    fun a ha a' ha' hf hr => ?_⟩
  · refine lt_of_lt_of_le (List.idxOf_lt_length_of_mem (by simpa using ha)) ?_
    rw [length_toList]
    exact h _
  · simp only [← hf] at hr
    exact (List.idxOf_inj (by simpa using ha)).1 hr

/-- The device in a graph with the needed properties. `P` contains the private neighbours, `F` is
the region for linking. -/
private theorem cased_device {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {m D h c q x ρ : ℕ} {R B Y' O P F : Finset V} {nb : Fin x → ℕ → V} {u v : Fin x → V}
    (hG : Joined G m) (hm : 0 < m) (hD : 2 ≤ D) (hh : m ≤ D ^ h) (hh' : D ^ h ≤ D * m)
    (h1 : 1 ≤ h) (hEF : ∀ U : Finset V, U.card ≤ 2 * m → (D + 2) * U.card ≤ (nbIn G U F).card)
    (hEP : ∀ U ⊆ Y' ∪ (R \ B), 2 * q * U.card ≤ (nbIn G U P).card)
    (hRO : R ⊆ O) (hYO : Disjoint Y' O) (hPO : Disjoint P O) (hFO : Disjoint F O)
    (hPF : Disjoint P F) (hYP : Disjoint Y' P) (hYF : Disjoint Y' F)
    (hu : ∀ i, u i ∉ Y' ∧ u i ∉ P ∧ u i ∉ F) (hv : ∀ i, v i ∉ Y' ∧ v i ∉ P ∧ v i ∉ F)
    (huv : Function.Injective (Sum.elim u v))
    (hnb : ∀ i, ∀ j < c, nb i j ∈ Y' ∪ (R \ B))
    (hq : ∀ y, (((univ : Finset (Fin x)) ×ˢ range c).filter fun p => nb p.1 p.2 = y).card ≤ q)
    (hρ : ρ ≤ (R \ B).card)
    (hT : ∀ U ⊆ R \ B, U.card = ρ → ∃ g : Fin x → ℕ, (∀ i, g i < c) ∧
        (∀ i i', nb i (g i) = nb i' (g i') → i = i') ∧
        univ.image (fun i => nb i (g i)) = Y' ∪ U)
    (hroom : x * (c * (2 * h + 2 * h * h) + (c + 1) * (2 * h)) + 12 * (2 * D + 2) * m ≤ F.card) :
    ∃ Yr : Finset V, DevOK G (R \ B) Yr ∅ ρ u v
        (fun _ => c * (2 * h * h + 4 * h + 2) + 2 * h + 1) ∧ Disjoint Yr O ∧
      (∀ i, u i ∉ Yr) ∧ (∀ i, v i ∉ Yr) ∧
      ρ + Yr.card = x * (c * (2 * h * h + 4 * h + 2) + 2 * h + 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨l, hl, hl'⟩ := stars hEP
  obtain ⟨rk, hrk, hrk'⟩ := cased_rank _ (fun p : Fin x × ℕ => nb p.1 p.2) q hq
  have hmem : ∀ i, ∀ j < c, (i, j) ∈ (univ : Finset (Fin x)) ×ˢ range c := fun i j hj => by
    simpa using hj
  have hrk1 : ∀ i, ∀ j < c, rk (i, j) < q := fun i j hj => hrk _ (hmem i j hj)
  have hJO : ∀ y ∈ Y' ∪ (R \ B), y ∉ P ∧ y ∉ F := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact ⟨disjoint_left.1 hYP hy, disjoint_left.1 hYF hy⟩
    · have := hRO (mem_sdiff.1 hy).1
      exact ⟨disjoint_right.1 hPO this, disjoint_right.1 hFO this⟩
  have hPF' : ∀ y ∈ P, y ∈ Fᶜ := fun y hy => mem_compl.2 (disjoint_left.1 hPF hy)
  have hx0 : ∀ i, ∀ j < c, l (nb i j) (2 * rk (i, j)) ∈ P ∧
      G.Adj (nb i j) (l (nb i j) (2 * rk (i, j))) := fun i j hj =>
    hl _ (hnb i j hj) _ (by have := hrk1 i j hj; omega)
  have hy1 : ∀ i, ∀ j < c, l (nb i j) (2 * rk (i, j) + 1) ∈ P ∧
      G.Adj (nb i j) (l (nb i j) (2 * rk (i, j) + 1)) := fun i j hj =>
    hl _ (hnb i j hj) _ (by have := hrk1 i j hj; omega)
  have hE : Ext G m Fᶜ fun _ => D + 2 := by
    intro U hU
    rw [sum_const, smul_eq_mul, mul_comm]
    refine (hEF U hU).trans (card_le_card fun y hy => ?_)
    obtain ⟨hyF, hy⟩ := mem_nbIn.1 hy
    exact mem_sdiff.2 ⟨mem_nb.2 hy, by simpa using hyF⟩
  obtain ⟨S, hS, hS'⟩ := cased_build (I := Fin x) (c := c) hG hm hE hD hh hh' h1
    (fun i j => l (nb i j) (2 * rk (i, j))) (fun i j => l (nb i j) (2 * rk (i, j) + 1)) nb u v
    (fun i j hj => hPF' _ (hx0 i j hj).1) (fun i j hj => hPF' _ (hy1 i j hj).1)
    (fun i => mem_compl.2 (hu i).2.2) (fun i => mem_compl.2 (hv i).2.2)
    (fun i j hj i' j' hj' h => by
      have h2 := hl' _ (hnb i j hj) _ (hnb i' j' hj') _ (by have := hrk1 i j hj; omega) _
        (by have := hrk1 i' j' hj'; omega) h
      exact Prod.ext_iff.1 (hrk' _ (hmem i j hj) _ (hmem i' j' hj') h2.1 (by omega)))
    (fun i j hj i' j' hj' h => by
      have h2 := hl' _ (hnb i j hj) _ (hnb i' j' hj') _ (by have := hrk1 i j hj; omega) _
        (by have := hrk1 i' j' hj'; omega) h
      exact Prod.ext_iff.1 (hrk' _ (hmem i j hj) _ (hmem i' j' hj') h2.1 (by omega)))
    (fun i j hj i' j' hj' h => by
      have h2 := hl' _ (hnb i j hj) _ (hnb i' j' hj') _ (by have := hrk1 i j hj; omega) _
        (by have := hrk1 i' j' hj'; omega) h
      omega)
    (fun i i' h => Sum.inl_injective (huv h)) (fun i i' h => Sum.inr_injective (huv h))
    (fun i i' h => Sum.inl_ne_inr (huv (a₁ := Sum.inl i) (a₂ := Sum.inr i') h))
    (fun i i' j hj h => (hu i).2.1 (h ▸ (hx0 i' j hj).1))
    (fun i i' j hj h => (hv i).2.1 (h ▸ (hx0 i' j hj).1))
    (fun i j hj => (hx0 i j hj).2) (fun i j hj => (hy1 i j hj).2)
    (by
      have := card_add_card_compl F
      rw [Fintype.card_fin]
      omega)
  have hSFP : ∀ y ∈ S, y ∈ F ∨ y ∈ P := by
    intro y hy
    rcases hS y hy with h | ⟨i, j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr (hx0 i j hj).1
    · exact Or.inr (hy1 i j hj).1
  have hSJ : ∀ y ∈ Y' ∪ (R \ B), y ∉ S := fun y hy hyS =>
    (hSFP y hyS).elim (hJO y hy).2 (hJO y hy).1
  have key : ∀ U ⊆ R \ B, U.card = ρ → ∃ mid : Fin x → List V, RouteSys G u v mid ∧
      (∀ i, (mid i).length = c * (2 * h * h + 4 * h + 2) + 2 * h + 1) ∧
      cov mid = U ∪ (Y' ∪ S) := by
    intro U hU hUc
    obtain ⟨g, hg, hgi, him⟩ := hT U hU hUc
    obtain ⟨mid, h2, h3, h4⟩ := hS' g hg hgi fun i => hSJ _ (hnb i _ (hg i))
    refine ⟨mid, h2, h3, ?_⟩
    rw [h4, him]
    ext y
    simp only [mem_union]
    tauto
  have hYrO : Disjoint (Y' ∪ S) O := by
    rw [disjoint_union_left]
    refine ⟨hYO, disjoint_left.2 fun y hy hyO => ?_⟩
    exact (hSFP y hy).elim (fun h => disjoint_left.1 hFO h hyO)
      (fun h => disjoint_left.1 hPO h hyO)
  refine ⟨Y' ∪ S, fun U hU hUc => ?_, hYrO, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨mid, h2, h3, h4⟩ := key U hU hUc
    exact ⟨mid, id, h2, h3, h4.le, by simp, by simp⟩
  · rcases mem_union.1 hi with hi | hi
    · exact (hu i).1 hi
    · exact (hSFP _ hi).elim (hu i).2.2 (hu i).2.1
  · rcases mem_union.1 hi with hi | hi
    · exact (hv i).1 hi
    · exact (hSFP _ hi).elim (hv i).2.2 (hv i).2.1
  · obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hρ
    obtain ⟨mid, h2, h3, h4⟩ := key U hU hUc
    rw [← hUc, ← card_union_of_disjoint (hYrO.symm.mono_left ((hU.trans sdiff_subset).trans hRO)),
      ← h4, cov, card_biUnion]
    · simp [List.toFinset_card_of_nodup (h2.nodup _), h3]
    · intro i _ j _ hij
      exact List.disjoint_toFinset_iff_disjoint.2 (h2.disj i j hij)
end CaseDDPart

/-! ### Random events and estimates for the absorbers -/

section CaseDEPart
open Finset Filter unitInterval

private lemma cased_log : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma cased_ge_log (x : ℝ) : ∀ᶠ n
    : ℕ in atTop, x ≤ Real.log n := cased_log.eventually_ge_atTop x

private lemma cased_ge_loglog (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ Real.log (Real.log n) :=
  (Real.tendsto_log_atTop.comp cased_log).eventually_ge_atTop x

/-- `A * log log n ≤ log n` for large `n`. -/
private lemma cased_loglog_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (Real.log n) ≤ Real.log n := by
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto cased_log).def (inv_pos.2 hA)
  filter_upwards [h1, cased_ge_loglog 0, cased_ge_log 0] with n h2 h3 h4
  simp only [Function.comp, id, Real.norm_eq_abs, abs_of_nonneg h3, abs_of_nonneg h4] at h2
  rwa [inv_mul_eq_div, le_div_iff₀' hA] at h2

/-- `A * log n ^ 2 ≤ n` for large `n`. -/
private lemma cased_log_sq_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * Real.log n ^ 2 ≤ n := by
  have h1 := ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (inv_pos.2 hA)
  filter_upwards [h1] with n h2
  simp only [Function.comp, id, Real.norm_eq_abs, abs_pow, sq_abs, Nat.abs_cast] at h2
  rwa [inv_mul_eq_div, le_div_iff₀' hA] at h2

private lemma cased_lep {C n : ℕ} (hn : 0 < n) (h : C * Real.log n ≤ n) :
    ((logEdgeProb C n : I) : ℝ) = C * Real.log n / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (C : ℝ) * Real.log n / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').2 h⟩
  rw [logEdgeProb, Set.projIcc_of_mem _ h1]

/-- Expansion into a fixed linear sized set. -/
private lemma cased_rf_expand (C d : ℕ) (hC : 160 ≤ C) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Fin n), n ≤ 16 * F.card → ∀ u, 2 * (u * (d + 1)) ≤ F.card →
      Fail (logEdgeProb C n) {G | ∀ U : Finset (Fin n), U.card ≤ u →
        d * U.card ≤ (nbIn G U (F \ U)).card} ≤ 2 / (n : ℝ) ^ 2 := by
  have hC' : (160 : ℝ) ≤ C := by exact_mod_cast hC
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [eventually_gt_atTop 0, cased_ge_log (max 1 (4 * d * Real.log (3 * C))),
    cased_log_sq_le C (by linarith), cased_ge_log d, cased_loglog_le (4 * d) (by linarith)]
    with n hn hL hCL hLd hll F hF u hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL1 : 1 ≤ Real.log n := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  have hp := cased_lep (C := C) hn (by nlinarith)
  have hF' : (n : ℝ) ≤ 16 * F.card := by exact_mod_cast hF
  have hFn : (F.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ F).trans (Fintype.card_fin n).le
  have h1 : 10 * Real.log n ≤ (logEdgeProb C n : I) * F.card := by
    rw [hp, div_mul_eq_mul_div, le_div_iff₀ hn']
    have h2 : 160 * Real.log n * n ≤ C * Real.log n * (16 * F.card) := by gcongr
    linarith
  have h1' : ((logEdgeProb C n : I) : ℝ) * F.card ≤ C * Real.log n := by
    rw [hp, div_mul_eq_mul_div, div_le_iff₀ hn']
    gcongr
  have h3 := rf_expand (logEdgeProb C n) F u d hd hu (by linarith) (by
    rw [Fintype.card_fin]
    have h4 : Real.log (3 * (logEdgeProb C n : I) * F.card / d) ≤ Real.log (3 * C) +
        Real.log (Real.log n) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (div_pos (by nlinarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]
      have h5 : 3 * C * Real.log n * 1 ≤ 3 * C * Real.log n * d := by gcongr
      linarith
    have h6 : 2 * d * Real.log (3 * (logEdgeProb C n : I) * F.card / d) ≤
        2 * d * (Real.log (3 * C) + Real.log (Real.log n)) := by gcongr
    linarith)
  rwa [Fintype.card_fin] at h3

/-- Joinedness at the scale `n log log n / log n`. -/
private lemma cased_rf_joined (C : ℕ) (hC : 160 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n * Real.log (Real.log n) ≤ m * Real.log n → Real.log n ≤ m →
      Fail (logEdgeProb C n) {G : SimpleGraph (Fin n) | Joined G m} ≤ 1 / n := by
  have hC' : (160 : ℝ) ≤ C := by exact_mod_cast hC
  filter_upwards [eventually_gt_atTop 0, cased_ge_log 2, cased_log_sq_le C (by linarith),
    cased_ge_loglog 1] with n hn hL hCL hll m hm hmL
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp := cased_lep (C := C) hn (by nlinarith)
  have hm2 : (2 : ℝ) ≤ m := hL.trans hmL
  have hm2' : 2 ≤ m := by exact_mod_cast hm2
  have h1 := rf_joined (logEdgeProb C n) (univ : Finset (Fin n)) id 1 m (by omega)
    (fun x _ => by simp [filter_eq']) (by omega) (by
      rw [card_univ, Fintype.card_fin, hp]
      have h2 : Real.log (Real.exp 1 * n / m) ≤ 1 + Real.log (Real.log n) := by
        rw [← Real.log_exp 1, ← Real.log_mul (by positivity) (by positivity), Real.log_exp]
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ (by linarith), mul_assoc]
        have h3 : (n : ℝ) * 1 ≤ n * Real.log (Real.log n) := by gcongr
        have h4 : (n : ℝ) ≤ Real.log n * m := by linarith
        gcongr
      have h5 : C * Real.log (Real.log n) ≤ C * Real.log n / n * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn']
        have : C * (n * Real.log (Real.log n)) ≤ C * (m * Real.log n) := by gcongr
        linarith
      nlinarith)
  have h6 : {G : SimpleGraph (Fin n) | JoinedOn (cut id G) univ m} ⊆ {G | Joined G m} := by
    intro G hG X Y hX hY hXY
    obtain ⟨x, hx, y, hy, h⟩ := hG X (subset_univ _) Y (subset_univ _) hX hY hXY
    exact ⟨x, hx, y, hy, h.1⟩
  refine (fail_anti h6).trans (h1.trans ?_)
  · rw [one_div, ← Real.exp_log hn', ← Real.exp_neg, Real.exp_le_exp]
    linarith

/-- The scale of joinedness is small compared with `n`. -/
private lemma cased_scale (A : ℕ) : ∀ᶠ n : ℕ in atTop,
    A * ⌈n * Real.log (Real.log n) / Real.log n⌉₊ ≤ n ∧
      Real.log n ≤ ⌈n * Real.log (Real.log n) / Real.log n⌉₊ := by
  filter_upwards [cased_ge_log 1, cased_loglog_le (2 * (A + 1)) (by positivity),
    eventually_ge_atTop (2 * (A + 1)), cased_log_sq_le 1 one_pos, cased_ge_loglog 1]
    with n hL hll hn hLn hll1
  have hn' : 2 * ((A : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hL0 : 0 < Real.log n := by linarith
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ n * Real.log (Real.log n) / Real.log n := by positivity
  constructor
  · have h1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (A + 1) * (n * Real.log (Real.log n) / Real.log n) ≤ n / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hL0]
      have : (n : ℝ) * (2 * (A + 1) * Real.log (Real.log n)) ≤ n * Real.log n := by gcongr
      linarith
    have h3 : ((A : ℝ) + 1) * ⌈n * Real.log (Real.log n) / Real.log n⌉₊ ≤
        (A + 1) * (n * Real.log (Real.log n) / Real.log n + 1) := by gcongr
    have h4 : ((A * ⌈n * Real.log (Real.log n) / Real.log n⌉₊ : ℕ) : ℝ) ≤ n := by
      push_cast
      have h5 : (0 : ℝ) ≤ ⌈n * Real.log (Real.log n) / Real.log n⌉₊ := Nat.cast_nonneg _
      linarith
    exact_mod_cast h4
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hL0]
    have : (n : ℝ) * 1 ≤ n * Real.log (Real.log n) := by gcongr
    linarith
end CaseDEPart

/-! ### Absorbing by bare paths -/

section CaseDPart
open Finset Filter unitInterval

/-- The size of `R`. -/
private lemma cased_num_R {n k r K b KR K₃ : ℕ} (hK₃ : 100 * (KR + 1) * (K + b + 1) ≤ K₃)
    (hn : (K₃ : ℝ) * Real.log n ^ 2 ≤ n) (hk : Real.log n ^ 2 ≤ 2 * k)
    (hr : r ≤ KR * (n / (K₃ * k) + 1)) :
    32 * (r * (K + b + 1) * Real.log n ^ 2) ≤ (n : ℝ) := by
  set L := Real.log n ^ 2 with hLdef
  have hL : 0 ≤ L := sq_nonneg _
  have hK₃' : 100 * ((KR : ℝ) + 1) * (K + b + 1) ≤ K₃ := by exact_mod_cast hK₃
  have h1 : ((n / (K₃ * k) : ℕ) : ℝ) * (K₃ * k) ≤ n := by exact_mod_cast Nat.div_mul_le_self _ _
  have hr' : (r : ℝ) ≤ KR * ((n / (K₃ * k) : ℕ) + 1) := by exact_mod_cast hr
  set y : ℝ := ((n / (K₃ * k) : ℕ) : ℝ) with hy
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have h2 : (y + 1) * (K₃ * L) ≤ 3 * n := by
    have : y * (K₃ * L) ≤ y * (K₃ * (2 * k)) := by gcongr
    linarith
  have h3 : (r : ℝ) * (100 * ((KR : ℝ) + 1) * (K + b + 1) * L) ≤ KR * (3 * n) := by
    calc (r : ℝ) * (100 * ((KR : ℝ) + 1) * (K + b + 1) * L) ≤ (KR * (y + 1)) * (K₃ * L) := by
          gcongr
      _ = KR * ((y + 1) * (K₃ * L)) := by ring
      _ ≤ _ := by gcongr
  have h4 : ((KR : ℝ) + 1) * (100 * (r * (K + b + 1) * L)) ≤ (KR + 1) * (3 * n) := by
    have : (KR : ℝ) * (3 * n) ≤ (KR + 1) * (3 * n) := by gcongr; linarith
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have : (0 : ℝ) ≤ r * (K + b + 1) * L := by positivity
  linarith

/-- The height of the linking trees, and the length of a task. -/
private lemma cased_num_h {n m c : ℕ} (hc : 0 < c) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hL : ((176 * c : ℕ) : ℝ) ≤ Real.log n) : ∃ h, m ≤ (4 ^ (176 * c)) ^ h ∧
      (4 ^ (176 * c)) ^ h ≤ 4 ^ (176 * c) * m ∧ 1 ≤ h ∧
      4 * ((c * (2 * h * h + 4 * h + 2) + 2 * h + 1 : ℕ) : ℝ) ≤ Real.log n ^ 2 := by
  have hD : 1 < 4 ^ (176 * c) := Nat.one_lt_pow (by omega) (by omega)
  have h1 : 0 < Nat.clog (4 ^ (176 * c)) m := Nat.clog_pos hD hm
  have h2 : (4 ^ (176 * c)) ^ (Nat.clog (4 ^ (176 * c)) m - 1) < m :=
    Nat.pow_pred_clog_lt_self _ hm
  refine ⟨Nat.clog (4 ^ (176 * c)) m, Nat.le_pow_clog hD m, ?_, h1, ?_⟩
  · obtain ⟨g, hg⟩ : ∃ g, Nat.clog (4 ^ (176 * c)) m = g + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
    rw [hg] at h2 ⊢
    rw [Nat.add_sub_cancel] at h2
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h2.le
  · obtain ⟨g, hg⟩ : ∃ g, Nat.clog (4 ^ (176 * c)) m = g + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
    rw [hg] at h2 ⊢
    rw [Nat.add_sub_cancel, ← pow_mul] at h2
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3 : ((176 * c * g : ℕ) : ℝ) ≤ Real.log n := by
      have h4 : (4 : ℝ) ^ (176 * c * g) ≤ n := by exact_mod_cast h2.le.trans hmn
      have h5 := Real.log_le_log (by positivity) h4
      rw [Real.log_pow] at h5
      have h6 : 1 ≤ Real.log 4 := by
        have h7 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num at h7 ⊢
        linarith
      have h7 : ((176 * c * g : ℕ) : ℝ) * 1 ≤ ((176 * c * g : ℕ) : ℝ) * Real.log 4 := by gcongr
      linarith
    push_cast at hL h3 ⊢
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    set H : ℝ := (g : ℝ) + 1 with hH
    have hH1 : 1 ≤ H := by have : (0 : ℝ) ≤ g := Nat.cast_nonneg _; linarith
    have h4 : 88 * c * H ≤ Real.log n := by rw [hH]; linarith
    have h5 : (88 * c * H) ^ 2 ≤ Real.log n ^ 2 := by gcongr
    have h6 : (1 : ℝ) ≤ c * H := by nlinarith
    have h7 : c * H ≤ (c * H) ^ 2 := by nlinarith
    have h8 : (c : ℝ) ≤ c * H := by nlinarith
    have h9 : c * (H * H) ≤ (c * H) ^ 2 := by
      have : c * (H * H) ≤ c * (c * (H * H)) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ H) (by linarith : 0 ≤ H)]
      linarith
    have h10 : H ≤ c * H := by nlinarith
    nlinarith

/-- Private ends of the tasks, and the two regions. -/
private lemma cased_regions {V : Type*} [Fintype V] {O Y : Finset V}
    (hYO : Disjoint Y O)
    (x p : ℕ) (h : O.card + Y.card + 2 * x + p ≤ Fintype.card V) :
    ∃ (u v : Fin x → V) (P F : Finset V), P.card = p ∧
      O.card + Y.card + 2 * x + p + F.card = Fintype.card V ∧
      Disjoint P O ∧ Disjoint F O ∧ Disjoint P F ∧ Disjoint Y P ∧ Disjoint Y F ∧
      (∀ i, u i ∉ O ∧ u i ∉ Y ∧ u i ∉ P ∧ u i ∉ F) ∧
      (∀ i, v i ∉ O ∧ v i ∉ Y ∧ v i ∉ P ∧ v i ∉ F) ∧ Function.Injective (Sum.elim u v) := by
  classical
  have h0 : (O ∪ Y).card = O.card + Y.card := card_union_of_disjoint hYO.symm
  have h0' := card_add_card_compl (O ∪ Y)
  obtain ⟨E, hEO, hEc⟩ := exists_subset_card_eq (s := (O ∪ Y)ᶜ) (n := 2 * x) (by omega)
  have hOE : (O ∪ Y ∪ E).card = O.card + Y.card + 2 * x := by
    rw [card_union_of_disjoint (disjoint_right.2 fun y hy => mem_compl.1 (hEO hy)), h0, hEc]
  have hOE' := card_add_card_compl (O ∪ Y ∪ E)
  obtain ⟨P, hPO, hPc⟩ := exists_subset_card_eq (s := (O ∪ Y ∪ E)ᶜ) (n := p) (by omega)
  have hP' : ∀ y ∈ P, y ∉ O ∧ y ∉ Y ∧ y ∉ E := fun y hy => by
    simpa only [mem_compl, mem_union, not_or, and_assoc] using hPO hy
  have hE' : ∀ y ∈ E, y ∉ O ∧ y ∉ Y := fun y hy => by
    simpa only [mem_compl, mem_union, not_or] using hEO hy
  have hF' : ∀ y ∈ (O ∪ Y ∪ E ∪ P)ᶜ, y ∉ O ∧ y ∉ Y ∧ y ∉ E ∧ y ∉ P := fun y hy => by
    simpa only [mem_compl, mem_union, not_or, and_assoc] using hy
  have hPE := card_add_card_compl (O ∪ Y ∪ E ∪ P)
  rw [card_union_of_disjoint (disjoint_right.2 fun y hy => mem_compl.1 (hPO hy)), hOE, hPc] at hPE
  let e : Fin x ⊕ Fin x ≃ E := Fintype.equivOfCardEq (by simp [hEc]; ring)
  have he : ∀ i, ((e i : E) : V) ∈ E := fun i => (e i).2
  refine ⟨fun i => e (Sum.inl i), fun i => e (Sum.inr i), P, (O ∪ Y ∪ E ∪ P)ᶜ, hPc, hPE,
    disjoint_left.2 fun y hy => (hP' y hy).1, disjoint_left.2 fun y hy => (hF' y hy).1,
    disjoint_right.2 fun y hy => (hF' y hy).2.2.2, disjoint_right.2 fun y hy => (hP' y hy).2.1,
    disjoint_right.2 fun y hy => (hF' y hy).2.1, fun i => ?_, fun i => ?_, ?_⟩
  · exact ⟨(hE' _ (he _)).1, (hE' _ (he _)).2, fun h => (hP' _ h).2.2 (he _),
      fun h => (hF' _ h).2.2.1 (he _)⟩
  · exact ⟨(hE' _ (he _)).1, (hE' _ (he _)).2, fun h => (hP' _ h).2.2 (he _),
      fun h => (hF' _ h).2.2.1 (he _)⟩
  · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij <;>
      exact e.injective (Subtype.ext hij)

private lemma cased_fail {n : ℕ} (hn : 0 < n) (p : I) (𝒜 ℬ 𝒞 : Set (SimpleGraph (Fin n)))
    (h1 : Fail p 𝒜 ≤ 1 / n) (h2 : Fail p ℬ ≤ 2 / (n : ℝ) ^ 2)
    (h3 : Fail p 𝒞 ≤ 2 / (n : ℝ) ^ 2) : Fail p (𝒜 ∩ (ℬ ∩ 𝒞)) ≤ 5 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h4 : 2 / (n : ℝ) ^ 2 ≤ 2 / n := by
    refine div_le_div_of_nonneg_left (by norm_num) hn' ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc Fail p (𝒜 ∩ (ℬ ∩ 𝒞)) ≤ Fail p 𝒜 + (Fail p ℬ + Fail p 𝒞) :=
        (fail_inter _ _ _).trans (add_le_add le_rfl (fail_inter _ _ _))
    _ ≤ 1 / (n : ℝ) + (2 / n + 2 / n) := by linarith
    _ = 5 / n := by ring

/-- Case D device: absorbers. -/
private theorem dev_absorb (_Δ b KR K : ℕ) (hb : 0 < b) (hK : 0 < K) : ∃ K₃₀ : ℕ, ∀ K₃
    : ℕ, K₃₀ ≤ K₃ →
    ∃ K₄ : ℕ, ∀ C : ℕ, K₄ ≤ C → ∀ᶠ n : ℕ in atTop, ∀ k qn : ℕ, k = kHi n →
    ∀ (R O : Finset (Fin n)) (Gb : SimpleGraph (Fin n)), R ⊆ O → 2 * O.card ≤ n →
      n / (K₃ * k) + 1 ≤ R.card → R.card ≤ KR * (n / (K₃ * k) + 1) →
      DevProv n b k (n / (K₃ * k) + 1) qn K (logEdgeProb C n) R O Gb := by
  classical
  obtain ⟨c, q, N₀, hc, hT⟩ := cased_template KR
  obtain ⟨D, hDdef⟩ : ∃ D, D = 4 ^ (176 * c) := ⟨_, rfl⟩
  have hD2 : 2 ≤ D := by
    have : 4 ^ 1 ≤ 4 ^ (176 * c) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨100 * (KR + 1) * (K + b + 1), fun K₃ hK₃ => ⟨160, fun C hC => ?_⟩⟩
  have hK₃0 : 0 < K₃ := lt_of_lt_of_le (by positivity) hK₃
  filter_upwards [eventually_ge_atTop 100, cased_ge_log 2, cased_ge_log (176 * c : ℕ),
    cased_ge_log (40 * (2 * q + 3) : ℕ),
    cased_log_sq_le (K₃ * (N₀ + 1)) (by positivity), cased_scale (200 * (D + 3)),
    cased_rf_joined C hC, cased_rf_expand C (D + 2) hC (by omega),
    cased_rf_expand C (2 * q + 2) hC (by omega)]
    with n hn hL2 hLs hLq hLn hsc hJ hX₁ hX₂
  intro k qn hk R O Gb hRO hO hR hR'
  set L := Real.log n with hLdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkL : (k : ℝ) ≤ L ^ 2 := hk ▸ Nat.floor_le (sq_nonneg _)
  have hkL' : L ^ 2 ≤ 2 * k := by
    have h1 : L ^ 2 < (kHi n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hk] at h1
    nlinarith
  have hLsq : 4 ≤ L ^ 2 := by nlinarith
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero] at hkL'
      linarith
    · exact h0
  have hr₀ : N₀ ≤ n / (K₃ * k) + 1 := by
    refine Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have h1 : (N₀ : ℝ) * (K₃ * k) ≤ n := by
      calc (N₀ : ℝ) * (K₃ * k) ≤ (N₀ + 1) * (K₃ * L ^ 2) := by gcongr; linarith
        _ ≤ n := by linarith
    exact_mod_cast h1
  have hK₃L : (K₃ : ℝ) * L ^ 2 ≤ n := by
    have : (0 : ℝ) ≤ K₃ * L ^ 2 * N₀ := by positivity
    linarith
  have hRn := cased_num_R hK₃ hK₃L hkL' hR'
  have hRn2 : 40 * ((2 * q + 3) * R.card) ≤ n := by
    have h1 : ((40 * (2 * q + 3) : ℕ) : ℝ) ≤ L ^ 2 := hLq.trans (by nlinarith)
    have h2 : (R.card : ℝ) * (40 * (2 * q + 3) : ℕ) ≤ R.card * L ^ 2 := by gcongr
    have h3 : (R.card : ℝ) * L ^ 2 ≤ R.card * L ^ 2 * (K + b + 1) := by
      refine le_mul_of_one_le_right (by positivity) ?_
      have : (0 : ℝ) ≤ K + b := by positivity
      linarith
    have h4 : ((40 * ((2 * q + 3) * R.card) : ℕ) : ℝ) ≤ n := by
      have h5 : (0 : ℝ) ≤ R.card * L ^ 2 * (K + b + 1) := by positivity
      push_cast at h2 ⊢
      linarith
    exact_mod_cast h4
  have hRn3 : 40 * (R.card * 3) ≤ n := by
    refine le_trans ?_ hRn2
    rw [mul_comm R.card]
    gcongr
    omega
  -- the sets
  have hOc : n ≤ 2 * Oᶜ.card := by
    have := card_add_card_compl O
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨Y, hYO, hYc⟩ := exists_subset_card_eq (s := Oᶜ) (n := R.card) (by omega)
  have hYO' : Disjoint Y O := disjoint_left.2 fun y hy => mem_compl.1 (hYO hy)
  obtain ⟨x, ρ, B, Y', nb, hBR, hY'Y, hBc, hx, hnb, hq, hρ₁, hρ₂, hρ, hT'⟩ :=
    hT _ hr₀ R Y (hYO'.mono_right hRO) hYc hR hR'
  obtain ⟨u, v, P, F, hPc, hFc, hPO, hFO, hPF, hYP, hYF, hu, hv, huv⟩ :=
    cased_regions hYO' x (n / 8) (by rw [Fintype.card_fin, hYc]; omega)
  rw [Fintype.card_fin, hYc] at hFc
  have hF4 : n ≤ 4 * F.card := by omega
  -- scales
  set m := ⌈n * Real.log (Real.log n) / Real.log n⌉₊ with hm
  have hmL := hsc.2
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := hL2.trans hmL
    exact_mod_cast this
  have hsc1 : 200 * (D * m) + 600 * m ≤ n := by
    have := hsc.1
    have h1 : 200 * (D + 3) * m = 200 * (D * m) + 600 * m := by ring
    omega
  have hmn : m ≤ n := by omega
  obtain ⟨h, hh, hh', hh1, hκ⟩ := cased_num_h hc hm2 hmn hLs
  rw [← hDdef] at hh hh'
  set κ₀ := c * (2 * h * h + 4 * h + 2) + 2 * h + 1 with hκ₀
  have hκ2 : 2 * κ₀ ≤ k := by
    have h1 : ((2 * κ₀ : ℕ) : ℝ) ≤ k := by push_cast at hκ ⊢; linarith
    exact_mod_cast h1
  have hxR : (x : ℝ) ≤ 2 * R.card := by exact_mod_cast hx
  have hxn : 16 * (x * (K + b + 1) * L ^ 2) ≤ (n : ℝ) := by
    have h1 : (x : ℝ) * (K + b + 1) * L ^ 2 ≤ 2 * R.card * (K + b + 1) * L ^ 2 := by gcongr
    linarith
  have hκ3 : (κ₀ : ℝ) + 2 ≤ L ^ 2 := by linarith
  have hxκ : 16 * (x * κ₀) ≤ n := by
    have h1 : ((16 * (x * κ₀) : ℕ) : ℝ) ≤ n := by
      push_cast
      have h2 : (x : ℝ) * 1 * κ₀ ≤ x * (K + b + 1) * L ^ 2 := by
        gcongr
        · have : (0 : ℝ) ≤ K + b := by positivity
          linarith
        · linarith
      linarith
    exact_mod_cast h1
  -- probability
  have hFail := cased_fail (by omega) (logEdgeProb C n) _ _ _
    (hJ m (by
      rw [← div_le_iff₀ (by linarith)]
      exact Nat.le_ceil _) hmL)
    (hX₁ F (by omega) (2 * m) (by
      have : 2 * (2 * m * (D + 2 + 1)) = 4 * (D * m) + 12 * m := by ring
      omega))
    (hX₂ P (by omega) (2 * R.card) (by
      have : 2 * (2 * R.card * (2 * q + 2 + 1)) = 4 * ((2 * q + 3) * R.card) := by ring
      omega))
  have hUR : ∀ U ⊆ Y' ∪ (R \ B), U.card ≤ 2 * R.card := by
    intro U hU
    refine (card_le_card hU).trans ((card_union_le _ _).trans ?_)
    have := card_le_card hY'Y
    have := card_le_card (sdiff_subset : R \ B ⊆ R)
    omega
  have hroom : x * (c * (2 * h + 2 * h * h) + (c + 1) * (2 * h)) + 12 * (2 * D + 2) * m ≤
      F.card := by
    have h1 : x * (c * (2 * h + 2 * h * h) + (c + 1) * (2 * h)) ≤ x * κ₀ := by
      refine Nat.mul_le_mul_left x ?_
      have : κ₀ = c * (2 * h + 2 * h * h) + (c + 1) * (2 * h) + 2 * c + 1 := by rw [hκ₀]; ring
      omega
    have h2 : 12 * (2 * D + 2) * m = 24 * (D * m) + 24 * m := by ring
    omega
  refine (fail_anti ?_).trans hFail
  rintro G ⟨hG₁, hG₂, hG₃⟩
  obtain ⟨Yr, hdev, hYrO, huYr, hvYr, hcard⟩ := cased_device hG₁ (by omega) hD2 hh hh' hh1
    (fun U hU => (hG₂ U hU).trans (card_le_card (nbIn_mono le_rfl le_rfl sdiff_subset)))
    (fun U hU => (Nat.mul_le_mul_right _ (Nat.le_add_right (2 * q) 2)).trans
      ((hG₃ U (hUR U hU)).trans (card_le_card (nbIn_mono le_rfl le_rfl sdiff_subset))))
    hRO (hYO'.mono_left hY'Y) hPO hFO hPF (hYP.mono_left hY'Y) (hYF.mono_left hY'Y)
    (fun i => ⟨fun h' => (hu i).2.1 (hY'Y h'), (hu i).2.2⟩)
    (fun i => ⟨fun h' => (hv i).2.1 (hY'Y h'), (hv i).2.2⟩) huv hnb hq hρ hT' hroom
  rw [← hκ₀] at hcard
  refine ⟨B, Yr, ∅, Fin x, inferInstance, inferInstance, u, v, fun _ => κ₀, ρ, ?_, hBR, hBc,
    disjoint_empty_right _, hYrO, disjoint_empty_left _, huv,
    fun i => ⟨(hu i).1, huYr i, notMem_empty _⟩, fun i => ⟨(hv i).1, hvYr i, notMem_empty _⟩,
    ?_, ?_, fun _ => hκ2, Or.inl rfl, ?_, hρ₁, hρ₂⟩
  · intro U hU hUc
    obtain ⟨mid, μ, h1, h2, h3, h4, h5⟩ := hdev U hU hUc
    exact ⟨mid, μ, h1.mono le_sup_right, h2, h3, h4, fun y hy => absurd hy (notMem_empty y)⟩
  · have h1 : Yr.card ≤ x * κ₀ := by omega
    have h2 : K * (Yr.card + (∅ : Finset (Fin n)).card + 2 * Fintype.card (Fin x)) ≤
        K * (x * (κ₀ + 2)) := by
      rw [card_empty, Fintype.card_fin]
      refine Nat.mul_le_mul_left K ?_
      rw [mul_add]
      omega
    refine h2.trans ?_
    have h3 : ((K * (x * (κ₀ + 2)) : ℕ) : ℝ) ≤ n := by
      push_cast
      have h4 : (x : ℝ) * K * (κ₀ + 2) ≤ x * (K + b + 1) * L ^ 2 := by
        gcongr
        have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        linarith
      have h5 : (0 : ℝ) ≤ x * (K + b + 1) * L ^ 2 := by positivity
      linarith
    exact_mod_cast h3
  · rw [Fintype.card_fin]
    have h3 : ((16 * b * k * x : ℕ) : ℝ) ≤ n := by
      push_cast
      have h4 : (x : ℝ) * b * k ≤ x * (K + b + 1) * L ^ 2 := by
        gcongr
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        linarith
      linarith
    exact_mod_cast h3
  · rw [hcard, card_empty, zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
end CaseDPart

/-! ### The upper bound -/

section FinalPart
open Finset Filter unitInterval Topology

private lemma isUpperSet_goodT (n Δ b k w qn : ℕ) : IsUpperSet (GoodT n Δ b k w qn) := by
  intro G G' h hG t par dep D3 β Q lf hS h1 h2 h3
  obtain ⟨ψ, hψ, hadj⟩ := hG t par dep D3 β Q lf hS h1 h2 h3
  exact ⟨ψ, hψ, fun x hx => h (hadj x hx)⟩

private lemma isUpperSet_goodA (n Δ b k : ℕ) : IsUpperSet (GoodA n Δ b k) := by
  intro G G' h hG t par dep D3 β Q lf hS h1 h2
  obtain ⟨ψ, hψ, hadj⟩ := hG t par dep D3 β Q lf hS h1 h2
  exact ⟨ψ, hψ, fun x hx => h (hadj x hx)⟩

private lemma contained_of_treeIn {n : ℕ} {T G : SimpleGraph (Fin n)} {t : Fin n}
    {par : Fin n → Fin n}
    (hc : Compat T t par) (h : TreeIn G t par) : T.IsContained G := by
  obtain ⟨ψ, hψ, hadj⟩ := h
  refine ⟨⟨⟨ψ, fun {x y} hxy => ?_⟩, hψ⟩⟩
  rcases hc x y hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact (hadj x hx).symm
  · exact hadj y hy

private lemma tendsto_logn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma lep_mono {n : ℕ} {c c' : ℝ} (h : c ≤ c') : logEdgeProb c n ≤ logEdgeProb c' n := by
  apply Set.monotone_projIcc
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg n))
    (Nat.cast_nonneg n)

/-- Probability bounds for all shapes at one constant. -/
private theorem all_cases (Δ b : ℕ) (hb : 0 < b) : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Fail (logEdgeProb C n) (GoodA n Δ b (kLo n)) ≤ 1 / Real.log n ∧
    (∀ k, kLo n ≤ k → k < kHi n → ∃ w, b * w ≤ n ∧
      Fail (logEdgeProb C n) (GoodT n Δ b k w (n / (b * k))) ≤ 20 / n) ∧
    Fail (logEdgeProb C n) (GoodT n Δ b (kHi n) 0 0) ≤ 20 / n := by
  obtain ⟨L₁, KR, hL₁, hKR, hred⟩ := cd_reduce
  obtain ⟨K, hK, hred⟩ := hred Δ b hb
  obtain ⟨Kl, hl⟩ := dev_leaves Δ b KR K hb hK
  obtain ⟨Ka, ha⟩ := dev_absorb Δ b KR K hb hK
  obtain ⟨K₄, hred⟩ := hred (max K (max Kl Ka)) (le_max_left _ _)
  obtain ⟨Kl', hl⟩ := hl (max K (max Kl Ka)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Ka', ha⟩ := ha (max K (max Kl Ka)) ((le_max_right _ _).trans (le_max_right _ _))
  set K₃ := max K (max Kl Ka)
  obtain ⟨KA, hA⟩ := case_A Δ b hb
  obtain ⟨KB, hB⟩ := case_B Δ b L₁ hb
  set C₀ := max K₄ (max Kl' (max Ka' (max KA (max KB 1)))) with hC₀
  have e1 : K₄ ≤ C₀ := le_max_left _ _
  have e2 : Kl' ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : Ka' ≤ C₀ := by simp [hC₀]
  have e4 : KA ≤ C₀ := by simp [hC₀]
  have e5 : KB ≤ C₀ := by simp [hC₀]
  have e6 : 1 ≤ C₀ := by simp [hC₀]
  have hkHi : ∀ᶠ n : ℕ in atTop, (L₁ : ℝ) * Real.log n ≤ kHi n ∧ Real.log n ≤ kHi n := by
    filter_upwards [tendsto_logn.eventually_ge_atTop ((L₁ : ℝ) + 2)] with n hn
    have h1 : Real.log n ^ 2 < kHi n + 1 := Nat.lt_floor_add_one _
    have h2 : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg _
    constructor <;> nlinarith
  refine ⟨2 * C₀, by omega, ?_⟩
  filter_upwards [hred C₀ e1, hl C₀ e2, ha C₀ e3, hA (2 * C₀) (by omega), hB (2 * C₀) (by omega),
    hkHi, tendsto_logn.eventually_ge_atTop 1]
    with n hr hl ha hA hB hk hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at hA hB ⊢
  refine ⟨hA, fun k hk0 hk1 => ?_, ?_⟩
  · rcases le_total (k : ℝ) (L₁ * Real.log n) with h | h
    · obtain ⟨w, hw, hf⟩ := hB k hk0 (by omega) h
      exact ⟨w, hw, hf.trans (div_le_div_of_nonneg_right (by norm_num) hn0)⟩
    · refine ⟨0, by simp, hr k _ h (by omega) fun R O Gb h1 h2 h3 h4 => ?_⟩
      refine hl k ?_ (by omega) R O Gb h1 h2 h3 h4
      have : (1 : ℝ) ≤ L₁ := by exact_mod_cast hL₁
      nlinarith
  · exact hr (kHi n) 0 hk.1 (by omega) fun R O Gb h1 h2 h3 h4 => ha (kHi n) 0 rfl R O Gb h1 h2 h3 h4

private theorem upper_bound (Δ : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    Tendsto (fun n : ℕ => Fail (logEdgeProb C n)
      {G : SimpleGraph (Fin n) | ∀ T : SimpleGraph (Fin n), T.IsTree →
        (∀ v, (T.neighborSet v).ncard ≤ Δ) → T.IsContained G}) atTop (𝓝 0) := by
  obtain ⟨b, hb, htree⟩ := tree_cases Δ
  obtain ⟨C, hC, hall⟩ := all_cases Δ b hb
  refine ⟨C, hC, ?_⟩
  have hlog := tendsto_logn
  have hlim : Tendsto (fun n : ℕ => 1 / Real.log n + 40 * (Real.log n ^ 2 / n) + 20 / (n : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
      exact hlog.inv_tendsto_atTop.congr fun n => by simp
    have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h3 : Tendsto (fun n : ℕ => 20 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 20
    simpa using (h1.add ((h2.comp tendsto_natCast_atTop_atTop).const_mul 40)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => fail_nonneg _ _) ?_
  have hsq : ∀ᶠ n : ℕ in atTop, (b : ℝ) * Real.log n ^ 2 ≤ n := by
    have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h3 := (h2.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (b : ℝ)
    rw [mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn h0
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    simp only [Function.comp_apply] at hn
    rw [← mul_div_assoc, div_lt_one h0'] at hn
    exact hn.le
  have hk : ∀ᶠ n : ℕ in atTop, b ≤ kLo n ∧ kLo n ≤ kHi n := by
    have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog
    have hq : Tendsto (fun n : ℕ => Real.log n / Real.log (Real.log n)) atTop atTop := by
      have h0 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
        have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h2 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨h1, ?_⟩
          filter_upwards [eventually_gt_atTop 1] with x hx
          have := Real.log_pos hx
          simp only [Set.mem_Ioi]
          positivity
        refine (h2.inv_tendsto_nhdsGT_zero).congr fun x => ?_
        simp [inv_div]
      exact h0.comp hlog
    filter_upwards [hq.eventually_ge_atTop (b : ℝ), hll.eventually_ge_atTop (1 : ℝ),
      hlog.eventually_ge_atTop (20000 : ℝ)] with n h1 h2 h3
    constructor
    · have : (b : ℝ) ≤ kLo n := by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [mul_div_assoc]
        have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        nlinarith
      exact_mod_cast this
    · apply Nat.le_floor
      have h4 : (kLo n : ℝ) < 10 ^ 4 * Real.log n / Real.log (Real.log n) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h5 : 10 ^ 4 * Real.log n / Real.log (Real.log n) ≤ 10 ^ 4 * Real.log n :=
        div_le_self (by positivity) h2
      nlinarith
  filter_upwards [hall, hsq, hk, eventually_gt_atTop 0] with n ⟨hA, hT, hD⟩ hsq ⟨hk1, hk2⟩ h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  choose! w hw hf using hT
  have hb1 : b * kHi n ≤ n := by
    have h1 : (kHi n : ℝ) ≤ Real.log n ^ 2 := Nat.floor_le (sq_nonneg _)
    have h2 : (b : ℝ) * kHi n ≤ b * Real.log n ^ 2 := by gcongr
    exact_mod_cast h2.trans hsq
  set p := logEdgeProb C n
  let 𝒮 : Set (SimpleGraph (Fin n)) := {G | ∀ k ∈ Finset.Ico (kLo n) (kHi n),
    G ∈ GoodT n Δ b k (w k) (n / (b * k))}
  have hsub : (GoodA n Δ b (kLo n) ∩ 𝒮) ∩ GoodT n Δ b (kHi n) 0 0 ⊆
      {G : SimpleGraph (Fin n) | ∀ T : SimpleGraph (Fin n),
      T.IsTree → (∀ v, (T.neighborSet v).ncard ≤ Δ) → T.IsContained G} := by
    rintro G ⟨⟨h1, h2⟩, h3⟩ T hT hΔ
    rcases htree n (kLo n) (kHi n) hk1 hk2 hb1 T hT hΔ with
      ⟨t, par, dep, D3, β, Q, lf, hS, hQ, hD, hc⟩ | ⟨k, hk, hk', h⟩ |
      ⟨t, par, dep, D3, β, Q, lf, hS, hD, hc⟩
    · exact contained_of_treeIn hc (h1 t par dep D3 β Q lf hS hQ hD)
    · obtain ⟨t, par, dep, D3, β, Q, lf, hS, hQ, hD, hD', hc⟩ := h (w k) (hw k hk hk')
      exact contained_of_treeIn hc
        (h2 k (Finset.mem_Ico.2 ⟨hk, hk'⟩) t par dep D3 β Q lf hS hQ hD hD')
    · exact contained_of_treeIn hc
        (h3 t par dep D3 β Q lf hS (Nat.zero_le _) (Nat.zero_le _) (by simp [hD]))
  refine (fail_anti hsub).trans ((fail_inter _ _ _).trans
    (add_le_add ((fail_inter _ _ _).trans (add_le_add hA ?_)) hD))
  refine (fail_biInter _ _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
    (b := ∑ _k ∈ Finset.Ico (kLo n) (kHi n), 20 / (n : ℝ)) ?_)
  · rw [Finset.mem_Ico] at hk
    exact hf k hk.1 hk.2
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have h1 : ((kHi n - kLo n : ℕ) : ℝ) ≤ Real.log n ^ 2 :=
      (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (sq_nonneg _))
    calc ((kHi n - kLo n : ℕ) : ℝ) * (20 / n) ≤ Real.log n ^ 2 * (20 / n) := by gcongr
      _ = 20 * (Real.log n ^ 2 / n) := by ring
      _ ≤ 40 * (Real.log n ^ 2 / n) := by gcongr; norm_num
end FinalPart

section Result

open Filter Topology unitInterval

private lemma main_measurable {V : Type*} [Finite V] (D : Set (SimpleGraph V)) : MeasurableSet D :=
  SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image.1 (Set.toFinite _).measurableSet

/--
Resolved true: Montgomery proved that for every `Δ` there is `C(Δ)` such that `G(n, C log n / n)`
almost surely contains a copy of every `n`-vertex tree of maximum degree at most `Δ`, confirming
Kahn's conjecture; below `log n / n` the random graph is disconnected with high probability. Source:
E. Lubetzky (with J. Kahn and N. Wormald), in Combinatorics, Oberwolfach Reports 11 (2014), no. 1,
pp. 42-43, DOI 10.4171/OWR/2014/01; resolution: R. Montgomery, Spanning trees in random graphs, Adv.
Math. 356 (2019), 106793, arXiv:1810.03299, abstract: for each Δ > 0 there is C = C(Δ) such that
G(n, C log n / n) almost surely contains a copy of every tree with n vertices and maximum degree at
most Δ, confirming a conjecture of Kahn, https://arxiv.org/abs/1810.03299.
-/
public theorem boundedDegreeTreeThreshold_holds : boundedDegreeTreeThreshold := by
  classical
  intro Δ
  obtain ⟨C, hC, hup⟩ := upper_bound Δ
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨1 / 2, C, by norm_num, by linarith, ?_, ?_⟩
  · refine squeeze_zero (fun n => MeasureTheory.measureReal_nonneg) (fun n => ?_) lower_bound
    exact MeasureTheory.measureReal_mono fun G ⟨T, hT, _, hG⟩ => ⟨T, hT, hG⟩
  · have h := hup.const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    unfold Fail
    rw [MeasureTheory.probReal_compl_eq_one_sub (main_measurable _), sub_sub_cancel]
    congr 1
    ext G
    refine forall_congr' fun T => imp_congr_right fun _ => ?_
    refine imp_congr_left (forall_congr' fun v => ?_)
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]

end Result

end MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted
