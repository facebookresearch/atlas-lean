/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
import Mathlib.Data.List.Permutation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Additive mergers in a uniform labeled tree

Reveal the edges of a uniform Cayley tree in an independent uniform order. Unlike a
root-isolation process, this keeps every component. We count completions of a given
forest by marking one oriented edge that links two of its blocks. Every completing
tree supplies $2(b-1)$ choices when $b$ blocks remain. For a link joining blocks
of sizes $a,c$, the product of the block sizes changes by the factor $1/a+1/c$.
These two recursions give the completion count and the transition probabilities.

For a specified reveal history the next pair of blocks has probability
$(a+c)/(n(b-1))$. Conditional on this pair the two attachment endpoints are uniform.
Counting all internal trees on each block gives the fixed-time partition law.

For two marked labels, count ordered simple paths with fixed endpoints. A path in a
completing tree survives precisely when all its edges are in the revealed prefix.
This gives the finite joint law of distance and connection. With $r/\sqrt n\to t$
unrevealed edges, the connection probability converges to the integral of
$x\exp(-x^2/2-tx)$ on the positive half-line. The finite sum is an integral of step
functions; a Gaussian bound controls its tail uniformly. No continuum-tree limit is used.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
authors' version of 1 September 2025, [§16.1](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified), for the uniform labeled-tree and Prüfer model only. The ordered process and
its laws are derived here.
-/

noncomputable section
open Finset SimpleGraph Function Filter Topology MeasureTheory
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
namespace MathlibExt.Probability.CayleyTreeAdditiveMergers

private abbrev V (n : ℕ) := Fin n

private abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

/-- **Uniform labeled tree outcomes.** Vertices retain their distinct labels and
trees are counted as undirected simple graphs, not modulo isomorphism.

Source: Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified) for the model. -/
public abbrev Tree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

private noncomputable instance instFintypeTree (n : ℕ) : Fintype (Tree n) := Fintype.ofFinite _

private lemma total {n} (hn : 2 ≤ n) : Fintype.card (Tree n) = n ^ (n - 2) := by
  classical
  have h := cayley_formula hn
  rw [numSpanningTrees_eq_card_trees] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun G ↦ by simp))

open scoped Classical in
/-- **Block of a vertex.** It consists of all labels reachable in the graph formed
by the edges seen so far.

Source: derived for the uniform tree model of Frieze–Karoński
(authors' version of 1 September 2025) [§16.1](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified). -/
public def block {V} [Fintype V] (G : SimpleGraph V) (x : V) := univ.filter (G.Reachable x)

/-- **Component partition.** The blocks are nonempty and each appears exactly once.

Source: derived here for Frieze–Karoński's (authors' version of 1 September 2025)
[§16.1 tree model](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public def blocks {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) := univ.image (block G)

private lemma mem_blk {V} [Fintype V] (G : SimpleGraph V) (x y) :
    y ∈ block G x ↔ G.Reachable x y := by
  classical
  simp [block]

private lemma part_mem {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x) :
    block G x ∈ blocks G := mem_image_of_mem _ (mem_univ x)

private lemma self_mem {V} [Fintype V] (G : SimpleGraph V) (x) : x ∈ block G x :=
    (mem_blk ..).mpr (.refl _)

private lemma same {V} [Fintype V] (G : SimpleGraph V) (x y) :
    block G x = block G y ↔ G.Reachable x y := by
  constructor
  · intro e
    exact (mem_blk ..).mp (e.symm ▸ self_mem G y)
  · intro h
    ext z
    rw [mem_blk, mem_blk]
    exact ⟨h.symm.trans, h.trans⟩

private lemma in_own {V} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A} (a : A ∈ blocks G)
    (x) : x ∈ A ↔ block G x = A := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp a
  rw [mem_blk, same]
  exact ⟨Reachable.symm, Reachable.symm⟩

private lemma nonempty_block {V} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A}
    (h : A ∈ blocks G) : A.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  exact ⟨_, self_mem G x⟩

private lemma disjoint_blk {V} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B}
    (a : A ∈ blocks G) (b : B ∈ blocks G) (diff : A ≠ B) : Disjoint A B :=
    Finset.disjoint_left.mpr (fun x ha hb ↦
    diff (((in_own a x).mp ha).symm.trans ((in_own b x).mp hb)))

private lemma group {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : V → ℝ) :
    (∑ x, f x) = ∑ A ∈ blocks G, ∑ x ∈ A, f x := by
  classical
  have row (A) (a : A ∈ blocks G) : univ.filter (fun x ↦ block G x = A) = A := by
    ext
    simp [in_own a]
  calc
    _ = ∑ A ∈ blocks G, ∑ x ∈ univ.filter (fun x ↦ block G x = A), f x := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [part_mem]
    _ = _ := sum_congr rfl (fun A a ↦ by rw [row A a])

private lemma bcard {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (blocks G).card = Nat.card G.ConnectedComponent := by
  classical
  let f (x : V) : ↥(blocks G) := ⟨block G x, part_mem ..⟩
  let q : G.ConnectedComponent→↥(blocks G) :=
      Quot.lift f (fun x y h ↦ Subtype.ext ((same G x y).mpr h))
  have e : G.ConnectedComponent≃↥(blocks G) :=
      Equiv.ofBijective q ⟨fun c d ↦ by induction c using Quot.inductionOn with | h x =>
      induction d using Quot.inductionOn with | h y =>
      intro v; exact ConnectedComponent.sound ((same G x y).mp (congrArg Subtype.val v)), fun A ↦
      by obtain ⟨x, _, h⟩ := mem_image.mp A.2; exact ⟨G.connectedComponentMk x, Subtype.ext h⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma num_edges {n} {G : Graph n} (h : G.IsAcyclic) :
    Nat.card G.edgeSet + (blocks G).card = n := by
  simpa [bcard, Set.ncard_def] using h.ncard_edgeSet_add_card_connectedComponent

private def W {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
    ∏ A ∈ blocks G, (A.card : ℝ)

private lemma Wpos {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : 0 < W G :=
    Finset.prod_pos (fun _ h ↦ Nat.cast_pos.mpr (card_pos.mpr (nonempty_block h)))

private abbrev addE {V} (G : SimpleGraph V) (x y) := G⊔edge x y

private lemma merged {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y) :
    blocks (addE G x y) = insert (block G x∪block G y) (((blocks G).erase (block G x)).erase
    (block G y)) := by
  classical
  let A := block G x
  let B := block G y
  have row (z) : block (addE G x y) z =
      (if G.Reachable z x ∨ G.Reachable z y then A∪B else block G z) := by
    by_cases h : G.Reachable z x ∨ G.Reachable z y
    · rw [ite_eq_left h]
      ext w
      rw [mem_blk, mem_union, mem_blk, mem_blk, StatMech.Lattice.reachable_sup_edge]
      rcases h with l | l <;> constructor
      · rintro (r|⟨_, r⟩|⟨_, r⟩)
        · exact Or.inl (l.symm.trans r)
        · exact Or.inr r
        · exact Or.inl r
      · rintro (r | r)
        · exact Or.inl (l.trans r)
        · exact Or.inr (Or.inl ⟨l, r⟩)
      · rintro (r|⟨_, r⟩|⟨_, r⟩)
        · exact Or.inr (l.symm.trans r)
        · exact Or.inr r
        · exact Or.inl r
      · rintro (r | r)
        · exact Or.inr (Or.inr ⟨l, r⟩)
        · exact Or.inl (l.trans r)
    · rw [ite_eq_right h]
      ext w
      rw [mem_blk, mem_blk, StatMech.Lattice.reachable_sup_edge]
      tauto
  ext S
  simp only [blocks, mem_image, mem_univ, true_and, mem_insert, mem_erase]
  constructor
  · rintro ⟨z, rfl⟩
    rw [row]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨fun e ↦ h (Or.inr ((same ..).mp e)), fun e ↦ h (Or.inl ((same ..).mp e)), z,
          rfl⟩
  · rintro (rfl|⟨b, a, z, rfl⟩)
    · exact ⟨x, by simp [row, A, B]⟩
    · exact ⟨z, by rw [row, ite_eq_right (fun h ↦ h.elim (fun l ↦ a ((same ..).mpr l)) (fun l ↦
          b ((same ..).mpr l)))]⟩

private lemma after_card {V} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y}
    (h : ¬ G.Reachable x y) : (blocks (addE G x y)).card + 1 = (blocks G).card := by
  rw [bcard, bcard]
  exact StatMech.Lattice.card_components_sup_edge_of_not_reachable G x y h

private lemma merge_alg {a b : ℝ} (u : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b) * u = a * (b * u) * (1 / a + 1 / b) := by
  field_simp
  ring

private lemma weight_merge {V} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y}
    (h : ¬ G.Reachable x y) : W (addE G x y) = W G * ((1 : ℝ) / (block G x).card + 1 /
    (block G y).card) := by
  classical
  let A := block G x
  let B := block G y
  let P := blocks G
  let Q := (P.erase A).erase B
  have a : A ∈ P := part_mem ..
  have b : B ∈ P := part_mem ..
  have ne : A ≠ B := mt (same ..).mp h
  have bj : B ∈ P.erase A := mem_erase.mpr ⟨Ne.symm ne, b⟩
  have no : A∪B ∉ Q := by
    intro v
    obtain ⟨nb, na, inP⟩ := (show A∪B ≠ B ∧ A∪B ≠ A ∧ A∪B ∈ P by simpa [Q] using v)
    exact Finset.disjoint_left.mp (disjoint_blk a inP (Ne.symm na)) (self_mem G x)
        (mem_union_left _ (self_mem G x))
  have fac := mul_prod_erase P (fun S ↦ (S.card : ℝ)) a
  have fac2 := mul_prod_erase (P.erase A) (fun S ↦ (S.card : ℝ)) bj
  change _ = W G at fac
  change _ * (∏ S ∈ Q, (S.card : ℝ)) = _ at fac2
  change (∏ S ∈ blocks (addE G x y), (S.card : ℝ)) = _
  rw [merged]
  change (∏ S ∈ insert (A∪B) Q, (S.card : ℝ)) = _
  rw [prod_insert no, card_union_of_disjoint (disjoint_blk a b ne), ← fac, ← fac2]
  push_cast
  exact merge_alg _ (Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty_block a)).ne')
      (Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty_block b)).ne')

private def count {n} (G : Graph n) : ℝ := (Nat.card {T : Tree n // G ≤ T.val} : ℝ)
open scoped Classical in
private lemma count_sum {n} (G : Graph n) : count G = ∑ T : Tree n, if G ≤ T.val then 1 else 0 := by
  classical
  unfold count
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma add_le {V} {G T : SimpleGraph V} {x y} (ne : x ≠ y) :
    addE G x y ≤ T ↔ G ≤ T ∧ T.Adj x y := by
  rw [sup_le_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact h (by simp [edge_adj, ne] : (edge x y).Adj x y)
  · intro h a b hg
    rw [edge_adj] at hg
    rcases hg.1 with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact h
    · exact h.symm

private lemma old_edge {V} {G T : SimpleGraph V} (inc : G ≤ T) (forest : T.IsAcyclic) {x y}
    (edge : T.Adj x y) : G.Reachable x y ↔ G.Adj x y := by
  classical
  refine ⟨fun r ↦ ?_, Adj.reachable⟩
  by_contra no
  have le : G ≤ T.deleteEdges {s(x, y)} := by
    intro a b h
    apply deleteEdges_adj.mpr
    refine ⟨inc h, ?_⟩
    intro e
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp e) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact no h
    · exact no h.symm
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp forest edge)) (r.mono le)
open scoped Classical in
private lemma dart_sum {V} [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then (1 : ℝ) else 0) = 2 * (Nat.card G.edgeSet : ℝ) := by
  classical
  have e : {p : V × V // G.Adj p.1 p.2} ≃ G.Dart :=
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.toProd, p.adj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have z := Fintype.card_congr e
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, G.dart_card_eq_twice_card_edges,
    ← card_edgeSet] at z
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast z
open scoped Classical in
private lemma double_count {n} {G : Graph n} (hf : G.IsAcyclic) :
    (∑ x, ∑ y, if G.Reachable x y then 0 else count (addE G x y)) = 2 * ((blocks G).card - 1 : ℝ) *
    count G := by
  classical
  have row (x y : V n) : (if G.Reachable x y then 0 else count (addE G x y)) = ∑ T :
      Tree n, if G ≤ T.val ∧ T.val.Adj x y ∧ ¬ G.Adj x y then 1 else 0 := by
    by_cases h : G.Reachable x y
    · rw [ite_eq_left h]
      symm
      apply sum_eq_zero
      intro T _
      apply ite_eq_right
      rintro ⟨inc, adj, no⟩
      exact no ((old_edge inc T.2.isAcyclic adj).mp h)
    · have ne : x ≠ y := fun e ↦ h (e ▸ .refl _)
      rw [ite_eq_right h, count_sum]
      apply sum_congr rfl
      intro T _
      rw [add_le ne]
      have no : ¬ G.Adj x y := fun a ↦ h a.reachable
      simp [no]
  simp_rw [row, sum_comm (s := univ (α := V n)) (t := univ (α := Tree n))]
  rw [count_sum, mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases inc : G ≤ T.val
  · simp only [inc, true_and, ite_true, mul_one]
    have eq (x y : V n) : (if T.val.Adj x y ∧ ¬ G.Adj x y then (1 : ℝ) else 0) =
        (if T.val.Adj x y then 1 else 0) - (if G.Adj x y then 1 else 0) := by
      by_cases a : G.Adj x y
      · simp [a, inc a]
      · simp [a]
    simp_rw [eq, sum_sub_distrib]
    rw [dart_sum, dart_sum]
    have a := num_edges hf
    have b : Nat.card T.val.edgeSet + 1 = n := by
      rw [Nat.card_eq_fintype_card, card_edgeSet]
      simpa using T.2.card_edgeFinset
    have c := congrArg (Nat.cast (R := ℝ)) a
    have d := congrArg (Nat.cast (R := ℝ)) b
    push_cast at c d
    linarith
  · simp [inc]
open scoped Classical in
private lemma degree_weight {n} (G : Graph n) (x : V n) :
    (∑ y, if G.Reachable x y then (0 : ℝ) else 1 / (block G y).card) = (blocks G).card - 1 := by
  classical
  rw [group G]
  have f (A : Finset (V n)) (a : A ∈ blocks G) :
      (∑ y ∈ A, if G.Reachable x y then (0 : ℝ) else 1 / (block G y).card) = (if A =
      block G x then 0 else 1) := by
    have h (y) (hy : y ∈ A) : block G y = A := (in_own a y).mp hy
    by_cases e : A = block G x
    · rw [ite_eq_left e]
      apply sum_eq_zero
      intro y hy
      exact ite_eq_left ((same ..).mp ((h y hy).trans e).symm)
    · rw [ite_eq_right e, sum_congr rfl (g := fun _ ↦ 1 / (A.card : ℝ)) (fun y hy ↦
          by rw [ite_eq_right (fun r ↦ e ((h y hy).symm.trans ((same ..).mpr r).symm)), h y hy]),
          sum_const, nsmul_eq_mul]
      field_simp [(Nat.cast_pos.mpr (card_pos.mpr (nonempty_block a)) : 0 < (A.card : ℝ)).ne']
  rw [sum_congr rfl f]
  have eq : (blocks G).filter (fun A ↦ ¬ A = block G x) = (blocks G).erase (block G x) := by
    ext
    simp [and_comm]
  simp [sum_ite, eq, card_erase_of_mem (part_mem G x), Nat.cast_sub (card_pos.mpr
    (show (blocks G).Nonempty from ⟨_, part_mem G x⟩))]
open scoped Classical in
private lemma growth_sum {n} (G : Graph n) :
    (∑ x, ∑ y, if G.Reachable x y then (0 : ℝ) else W (addE G x y)) = 2 * (n : ℝ) *
    ((blocks G).card - 1 : ℝ) * W G := by
  classical
  let k (x y : V n) := if G.Reachable x y then (0 : ℝ) else 1 / (block G y).card
  have e (x y : V n) : (if G.Reachable x y then (0 : ℝ) else W (addE G x y)) = W G * (k x y +
      k y x) := by
    by_cases h : G.Reachable x y
    · simp [k, h, h.symm]
    · rw [ite_eq_right h, weight_merge h]
      simp [k, h, show ¬ G.Reachable y x from fun e ↦ h e.symm, add_comm]
  simp_rw [e, ← mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ k y x)]
  simp_rw [show ∀ x, ∑ y, k x y = (blocks G).card - 1 from degree_weight G]
  simp
  ring

-- Count extensions and their first crossing edge in both orders. The base case
-- has one block and admits only the forest itself as a completing tree.
private lemma ext_law {n} (hn : 0 < n) {G : Graph n} (acy : G.IsAcyclic) :
    count G * (n : ℝ) = (n : ℝ) ^ ((blocks G).card - 1) * W G := by
  classical
  have non : (blocks G).Nonempty := ⟨_, part_mem G ⟨0, hn⟩⟩
  generalize eq : (blocks G).card = b
  induction b using Nat.strong_induction_on generalizing G with
  | ind b ih =>
    have pos : 0 < b := eq ▸ card_pos.mpr non
    by_cases h : b = 1
    · have all (x : V n) : block G x = univ := by
        apply eq_univ_of_forall
        intro y
        have p := card_eq_one.mp (eq.trans h)
        obtain ⟨A, a⟩ := p
        have z := part_mem G x
        have w := part_mem G y
        rw [a, mem_singleton] at z w
        exact (mem_blk ..).mpr ((same ..).mp (z.trans w.symm))
      have : Nonempty (V n) := ⟨⟨0, hn⟩⟩
      have tree : G.IsTree := ⟨⟨fun x y ↦ (mem_blk ..).mp (all x ▸ mem_univ y)⟩, acy⟩
      have lone (T : Tree n) : G ≤ T.val ↔ T.val = G := by
        refine ⟨fun le ↦ ?_, fun e ↦ e ▸ le_rfl⟩
        apply le_antisymm _ le
        intro x y adj
        exact (old_edge le T.2.isAcyclic adj).mp (tree.connected.preconnected ..)
      have unique : Unique {T : Tree n // G ≤ T.val} :=
          ⟨⟨⟨⟨G, tree⟩, le_rfl⟩⟩, fun T ↦ Subtype.ext (Subtype.ext ((lone _).mp T.2))⟩
      have pg : blocks G = {univ} := by
        ext A
        rw [blocks, mem_image, mem_singleton]
        simp [all, eq_comm]
      simp [count, W, pg, h]
    have ge : 2 ≤ b := by
      omega
    have row (x y : V n) : (if G.Reachable x y then 0 else count (addE G x y)) * (n : ℝ) =
        (n : ℝ) ^ (b - 2) * (if G.Reachable x y then 0 else W (addE G x y)) := by
      by_cases r : G.Reachable x y
      · simp [r]
      have step := after_card r
      have b' : (blocks (addE G x y)).card = b - 1 := by
        omega
      have sub := acy.sup_edge_of_not_reachable r
      have z := ih (b - 1) (by omega) sub (show (blocks (addE G x y)).Nonempty from ⟨_,
          part_mem _ x⟩) b'
      simpa [r, show b - 1 - 1 = b - 2 by omega] using z
    have z := congrArg (fun v : ℝ ↦ v * n) (double_count acy)
    simp only [sum_mul] at z
    rw [sum_congr rfl (fun x _ ↦ sum_congr rfl (fun y _ ↦ row x y))] at z
    simp_rw [← mul_sum] at z
    rw [growth_sum, eq] at z
    have nz : (0 : ℝ) < (b : ℝ) - 1 := by
      apply sub_pos.mpr
      exact_mod_cast (show 1 < b by omega)
    rw [show b - 1 = b - 2 + 1 by omega, pow_succ]
    apply (mul_right_inj' (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) nz))).mp
    linear_combination - z

/-- **Orders of a finite set.** Each injective list exhausting the set appears once.

Source: finite enumeration derived here. -/
public def orders {α : Type*} [DecidableEq α] (s : Finset α) := s.toList.permutations.toFinset

private lemma card_orders {α} [DecidableEq α] (s : Finset α) :
    (orders s).card = s.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]

private lemma mem_orders {α} [DecidableEq α] (s : Finset α) (l : List α) :
    l ∈ orders s ↔ l.Nodup ∧ l.toFinset = s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by ext x; simpa only [List.mem_toFinset,
        Finset.mem_toList] using (h.mem_iff (a := x))⟩
  · rintro ⟨a, b⟩
    exact List.perm_of_nodup_nodup_toFinset_eq a s.nodup_toList (by simpa using b)

private lemma parts_list {α} [DecidableEq α] {s : Finset α} {l : List α} (nodup : l.Nodup)
    (sub : l.toFinset ⊆ s) (q : List α) : l++q ∈ orders s ↔ q ∈ orders (s \ l.toFinset) := by
  rw [mem_orders, mem_orders, List.nodup_append, List.toFinset_append]
  constructor
  · rintro ⟨⟨_, n, d⟩, eq⟩
    refine ⟨n, ?_⟩
    rw [← eq]
    ext x
    simp only [List.mem_toFinset]
    have h : x ∈ l → x ∉ q := fun hl hq ↦ d _ hl _ hq rfl
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    tauto
  · rintro ⟨n, e⟩
    refine ⟨⟨nodup, n, (fun x hx y hy eq ↦ ?_)⟩, ?_⟩
    · subst y
      have w : x ∈ q.toFinset := List.mem_toFinset.mpr hy
      rw [e] at w
      exact (mem_sdiff.mp w).2 (List.mem_toFinset.mpr hx)
    · rw [e, union_sdiff_of_subset sub]

private lemma prefix_card {α} [DecidableEq α] (s : Finset α) (l : List α) (nd : l.Nodup) :
    ((orders s).filter (fun h ↦ l <+: h)).card = if l.toFinset ⊆ s then
    (s.card - l.length).factorial else 0 := by
  classical
  by_cases sub : l.toFinset ⊆ s
  · rw [ite_eq_left sub]
    have eq : (orders s).filter (fun h ↦ l <+: h) = (orders (s \ l.toFinset)).image (fun q ↦
        l++q) := by
      ext h
      constructor
      · intro p
        obtain ⟨a, q, rfl⟩ := mem_filter.mp p
        exact mem_image.mpr ⟨q, (parts_list nd sub q).mp a, rfl⟩
      · intro p
        obtain ⟨q, hq, rfl⟩ := mem_image.mp p
        exact mem_filter.mpr ⟨(parts_list nd sub _).mpr hq, ⟨q, rfl⟩⟩
    rw [eq, card_image_of_injective _ (fun _ _ e ↦ List.append_cancel_left e), card_orders,
      card_sdiff_of_subset sub, List.toFinset_card_of_nodup nd]
  · rw [ite_eq_right sub, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro h hh
    obtain ⟨a, q, rfl⟩ := mem_filter.mp hh
    obtain ⟨_, eq⟩ := (mem_orders ..).mp a
    apply sub
    rw [← eq, List.toFinset_append]
    exact subset_union_left

open scoped Classical in
/-- **Undirected edge set.** Read each edge once, independent of direction.

Source: the uniform labeled-tree model of Frieze–Karoński (authors' version of 1 September 2025),
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public def edges {V} [Fintype V] (G : SimpleGraph V) := G.edgeFinset

private lemma in_edges {V} [Fintype V] (G : SimpleGraph V) (x y) :
    s(x, y) ∈ edges G ↔ G.Adj x y := by
  classical
  simp [edges]

private lemma edges_mono {V} [Fintype V] {G T : SimpleGraph V} : edges G ⊆ edges T ↔ G ≤ T := by
  classical
  simp only [edges, ← Finset.coe_subset, coe_edgeFinset, edgeSet_subset_edgeSet]

private lemma edges_sz {V} [Fintype V] (G : SimpleGraph V) :
    (edges G).card = Nat.card G.edgeSet := by
  classical
  rw [edges, Nat.card_eq_fintype_card, card_edgeSet]

/-- **Uniform ordered tree.** An outcome consists of a labeled tree and a permutation
of its full edge set, represented as a list. Each tree admits the same number of orders.

Source: Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified) supplies the uniform
tree. The independent edge order and merger process are added here. -/
public abbrev History (n : ℕ) := (T : Tree n) × ↥(orders (edges T.val))

/-- **Edge reveal order.** Read the entire order of the sampled edges.

Source: derived here for the [§16.1 tree model](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified) of Frieze–Karoński (authors' version of 1 September 2025). -/
public def order {n} (h : History n) := h.2.val

/-- **Finished tree.** Forget the edge reveal order.

Source: Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public def tree {n} (h : History n) : Tree n := h.1

private lemma tree_edges {n} (T : Tree n) : (edges T.val).card = n - 1 := by
  classical
  have h := T.2.card_edgeFinset
  rw [Fintype.card_fin] at h
  change (edges T.val).card + 1 = n at h
  omega

private lemma count_orders {n} (T : Tree n) : (orders (edges T.val)).card = (n - 1).factorial := by
  rw [card_orders, tree_edges]

private lemma total_hist {n} (hn : 2 ≤ n) :
    Fintype.card (History n) = n ^ (n - 2) * (n - 1).factorial := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, count_orders, sum_const, card_univ, nsmul_eq_mul, total hn]
  rfl

private def pr {α} [Fintype α] (P : α → Prop) :=
    (Nat.card {v : α // P v} : ℝ) / (Fintype.card α : ℝ)

/-- **Probability for the ordered-tree experiment.** This is a finite average over
all labeled trees and their independent uniform edge orders.

Source: derived from Frieze–Karoński's (authors' version of 1 September 2025)
[§16.1 model](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public def probability {n} (P : History n → Prop) := pr P

private lemma pr_sum {α} [Fintype α] (P : α → Prop) [DecidablePred P] :
    pr P = (∑ x, if P x then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  classical
  unfold pr
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma eq_pr {α} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) : pr P = pr Q :=
    congrArg pr (funext (fun a ↦ propext (h a)))

private lemma union_eq {α ι} [Fintype α] (s : Finset ι) (P : ι → α → Prop) (d : ∀ a, ∀ i ∈ s,
    ∀ j ∈ s, P i a → P j a → i = j) : pr (fun a ↦ ∃ i ∈ s, P i a) = ∑ i ∈ s, pr (P i) := by
  classical
  simp_rw [pr_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · obtain ⟨i, hi, v⟩ := h
    symm
    exact (sum_eq_single_of_mem i hi (f := fun i ↦ if P i a then 1 else 0) (fun j hj ne ↦
        ite_eq_right (fun p ↦ ne (d a j hj i hi p v)))).trans (ite_eq_left v)
  · push Not at h
    exact (sum_eq_zero (fun j hj ↦ ite_eq_right (h j hj))).symm
open scoped Classical in
private lemma history_sum {n} (P : Tree n → List (Sym2 (V n)) → Prop) [∀ T, DecidablePred (P T)] :
    pr (fun h : History n ↦ P h.1 h.2.val) = (∑ T : Tree n, (((orders (edges T.val)).filter
    (P T)).card : ℝ)) / (Fintype.card (History n) : ℝ) := by
  classical
  rw [pr_sum, Fintype.sum_sigma]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [card_filter, Nat.cast_sum]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp_all

private lemma prefix_law {n} {G : Graph n} (l : List (Sym2 (V n))) (nd : l.Nodup) (eq : l.toFinset =
    edges G) : probability (fun h : History n ↦ l <+: order h) = count G *
    ((n - 1 - l.length).factorial : ℝ) / (Fintype.card (History n) : ℝ) := by
  classical
  change pr (fun h : History n ↦ l <+: h.2.val) = _
  rw [history_sum (fun _ w ↦ l <+: w), count_sum, sum_mul]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [prefix_card _ _ nd, eq, tree_edges]
  by_cases h : G ≤ T.val
  · rw [ite_eq_left (edges_mono.mpr h), ite_eq_left h, one_mul]
  · rw [ite_eq_right (mt edges_mono.mp h), ite_eq_right h, zero_mul, Nat.cast_zero]

private def pref {n} (l : List (Sym2 (V n))) := probability (fun h : History n ↦ l <+: order h)

private lemma pref_pos {n} (hn : 2 ≤ n) {G : Graph n} (hf : G.IsAcyclic) {l}
    (ord : l ∈ orders (edges G)) : 0 < pref l := by
  obtain ⟨nd, eq⟩ := (mem_orders ..).mp ord
  rw [pref, prefix_law l nd eq, total_hist hn]
  have law := ext_law (by omega : 0 < n) hf
  have w := Wpos G
  have pn : 0 < (n : ℝ) ^ ((blocks G).card - 1) := by
    positivity
  have z := mul_pos pn w
  rw [← law] at z
  have pc : 0 < count G := pos_of_mul_pos_left z (Nat.cast_nonneg _)
  positivity

private lemma edges_add {n} {G : Graph n} {x y} (ne : x ≠ y) :
    edges (addE G x y) = insert s(x, y) (edges G) := by
  classical
  ext p
  induction p using Sym2.inductionOn with
  | _ a b =>
    rw [in_edges, mem_insert, in_edges, sup_adj, edge_adj, Sym2.eq_iff]
    aesop

private lemma extend_order {n} {G : Graph n} {x y} (h : ¬ G.Reachable x y) {l}
    (hl : l ∈ orders (edges G)) : l++[s(x, y)] ∈ orders (edges (addE G x y)) := by
  obtain ⟨nd, eq⟩ := (mem_orders ..).mp hl
  have ne : x ≠ y := fun e ↦ h (e ▸ .refl _)
  rw [mem_orders, edges_add ne, List.nodup_append, List.toFinset_append, eq]
  have out : s(x, y) ∉ l := fun v ↦ h (((in_edges ..).mp (eq ▸ List.mem_toFinset.mpr v)).reachable)
  have no : ∀ a ∈ l, a ≠ s(x, y) := fun _ ha e ↦ out (e ▸ ha)
  simpa [nd, union_comm] using no

private lemma endpoint {n} (hn : 2 ≤ n) {G : Graph n} (acy : G.IsAcyclic) {l}
    (hl : l ∈ orders (edges G)) {x y} (h : ¬ G.Reachable x y) :
    pref (l++[s(x, y)]) / pref l = (1 / (block G x).card + 1 / (block G y).card) / ((n : ℝ) *
    ((blocks G).card - 1 : ℝ)) := by
  have add := extend_order h hl
  obtain ⟨nd, eq⟩ := (mem_orders ..).mp hl
  obtain ⟨nd', eq'⟩ := (mem_orders ..).mp add
  unfold pref
  rw [prefix_law _ nd eq, prefix_law _ nd' eq']
  let b := (blocks G).card
  have step := after_card h
  have pn := num_edges acy
  have len := List.toFinset_card_of_nodup nd
  rw [eq, edges_sz] at len
  have bv : 2 ≤ b := by
    have ne := nonempty_block (part_mem (addE G x y) x)
    have p := card_pos.mpr (show (blocks (addE G x y)).Nonempty from ⟨_, part_mem _ x⟩)
    dsimp [b]
    omega
  have f := ext_law (by omega : 0 < n) acy
  have g := ext_law (by omega : 0 < n) (acy.sup_edge_of_not_reachable h)
  rw [weight_merge h] at g
  have ns : n - 1 - l.length = b - 1 := by
    dsimp [b]
    omega
  have ns' : n - 1 - (l++[s(x, y)]).length = b - 2 := by
    simp
    dsimp [b]
    omega
  have b' : (blocks (addE G x y)).card - 1 = b - 2 := by
    dsimp [b]
    omega
  rw [ns, ns']
  rw [b'] at g
  have pp := Wpos G
  have nz : (count G) ≠ 0 := by
    intro z
    rw [z, zero_mul] at f
    exact (mul_ne_zero (pow_ne_zero _ (by positivity)) pp.ne') f.symm
  have fact : (b - 1).factorial = (b - 1) * (b - 2).factorial := by
    conv_lhs => rw [show b - 1 = b - 2 + 1 by omega, Nat.factorial_succ]
    rw [show b - 2 + 1 = b - 1 by omega]
  have exp : (n : ℝ) ^ ((blocks G).card - 1) = (n : ℝ) ^ (b - 2) * (n : ℝ) := by
    rw [show (blocks G).card - 1 = b - 2 + 1 by dsimp [b]; omega, pow_succ]
  rw [exp] at f
  have tw : (0 : ℝ) < Fintype.card (History n) := by
    rw [total_hist hn]
    positivity
  let Q : ℝ := 1 / (block G x).card + 1 / (block G y).card
  have ratio : count (addE G x y) * n = count G * Q := by
    apply (mul_right_inj' (show (n : ℝ) ≠ 0 by positivity)).mp
    dsimp only [Q]
    linear_combination (norm := ring_nf) (n : ℝ) * g - (1 / (block G x).card + 1 /
        (block G y).card : ℝ) * f
  have aeq : count (addE G x y) = count G * Q / n := (eq_div_iff (by positivity)).mpr ratio
  rw [aeq, fact, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  change _ = Q / ((n : ℝ) * ((b : ℝ) - 1))
  field_simp

private lemma exact_take {α} [DecidableEq α] (S A : Finset α) (sub : A ⊆ S) :
    ((orders S).filter (fun w ↦ (w.take A.card).toFinset = A)).card = A.card.factorial *
    (S.card - A.card).factorial := by
  classical
  have eq : (orders S).filter (fun w ↦ (w.take A.card).toFinset = A) = (orders A).biUnion (fun l ↦
      (orders S).filter (fun w ↦ l <+: w)) := by
    ext w
    constructor
    · intro h
      obtain ⟨hw, e⟩ := mem_filter.mp h
      have nd := (mem_orders ..).mp hw
      exact mem_biUnion.mpr ⟨w.take A.card, (mem_orders ..).mpr ⟨nd.1.take, e⟩, mem_filter.mpr ⟨hw,
          List.take_prefix ..⟩⟩
    · intro h
      obtain ⟨v, hv, hh⟩ := mem_biUnion.mp h
      obtain ⟨w0, q, rfl⟩ := mem_filter.mp hh
      obtain ⟨nd, e⟩ := (mem_orders ..).mp hv
      have len := List.toFinset_card_of_nodup nd
      rw [e] at len
      exact mem_filter.mpr ⟨w0, by rw [len, List.take_left, e]⟩
  have row (l : List α) (h : l ∈ orders A) :
      ((orders S).filter (fun w ↦ l <+: w)).card = (S.card - A.card).factorial := by
    obtain ⟨nd, e⟩ := (mem_orders ..).mp h
    rw [prefix_card _ _ nd, e, ite_eq_left sub, ← List.toFinset_card_of_nodup nd, e]
  rw [eq, card_biUnion]
  · rw [sum_congr rfl row, sum_const, nsmul_eq_mul, card_orders]
    rfl
  · intro l hl v hv ne
    apply Finset.disjoint_left.mpr
    intro w a b
    apply ne
    have same (u : List α) (h : u ∈ orders A) (p : u <+: w) : u = w.take A.card := by
      obtain ⟨q, rfl⟩ := p
      obtain ⟨nd, e⟩ := (mem_orders ..).mp h
      rw [← e, List.toFinset_card_of_nodup nd, List.take_left]
    exact (same l hl (mem_filter.mp a).2).trans (same v hv (mem_filter.mp b).2).symm

private lemma contains_take {α} [DecidableEq α] (S A : Finset α) {k} (fit : k ≤ S.card) :
    ((orders S).filter (fun w ↦ A ⊆ (w.take k).toFinset)).card = if A ⊆ S ∧ A.card ≤
    k then ((S.card - A.card).choose (k - A.card)) * k.factorial *
    (S.card - k).factorial else 0 := by
  classical
  let D := (orders S).filter (fun w ↦ A ⊆ (w.take k).toFinset)
  let P := (S \ A).powersetCard (k - A.card)
  have facts (w : List α) (h : w ∈ orders S) :
      (w.take k).toFinset ⊆ S ∧ (w.take k).toFinset.card = k := by
    obtain ⟨nd, e⟩ := (mem_orders ..).mp h
    have len := List.toFinset_card_of_nodup nd
    rw [e] at len
    refine ⟨fun x hx ↦ ?_, by rw [List.toFinset_card_of_nodup nd.take, List.length_take,
        min_eq_left (len ▸ fit)]⟩
    rw [← e]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  by_cases ok : A ⊆ S ∧ A.card ≤ k
  · rw [ite_eq_left ok]
    have prop (U) (h : U ∈ P) : (A∪U).card = k ∧ A∪U ⊆ S := by
      obtain ⟨sub, c⟩ := mem_powersetCard.mp h
      have dis : Disjoint A U := Finset.disjoint_left.mpr (fun x hx hv ↦
          (mem_sdiff.mp (sub hv)).2 hx)
      exact ⟨by rw [card_union_of_disjoint dis, c]; omega,
          union_subset ok.1 (sub.trans sdiff_subset)⟩
    have eq (w : List α) (h : w ∈ orders S) :
        A ⊆ (w.take k).toFinset ↔ ∃ U ∈ P, (w.take k).toFinset = A∪U := by
      constructor
      · intro a
        refine ⟨(w.take k).toFinset \ A, mem_powersetCard.mpr ⟨fun x hx ↦
            mem_sdiff.mpr ⟨(facts w h).1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩, ?_⟩,
            (union_sdiff_of_subset a).symm⟩
        rw [card_sdiff_of_subset a, (facts w h).2]
      · rintro ⟨_, _, e⟩
        rw [e]
        exact subset_union_left
    have sum : (∑ U ∈ P, ((orders S).filter (fun w ↦ (w.take k).toFinset = A∪U)).card) =
        D.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      unfold D
      rw [card_filter]
      apply sum_congr rfl
      intro w hw
      by_cases a : A ⊆ (w.take k).toFinset
      · obtain ⟨U, hu, e⟩ := (eq w hw).mp a
        rw [ite_eq_left a, sum_eq_single_of_mem U hu]
        · simp [e]
        · intro V hv ne
          apply ite_eq_right
          rw [e]
          intro ee
          apply ne
          ext x
          by_cases xa : x ∈ A
          · have v : x ∉ V := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hv).1 h)).2 xa
            have u : x ∉ U := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hu).1 h)).2 xa
            simp [v, u]
          · have z := congrArg (fun s : Finset α ↦ x ∈ s) ee
            simpa [xa, eq_iff_iff, iff_comm] using z
      · have no := mt (eq w hw).mpr a
        rw [ite_eq_right a]
        apply sum_eq_zero
        intro U hu
        exact ite_eq_right (fun e ↦ no ⟨U, hu, e⟩)
    have row (U) (hu : U ∈ P) : ((orders S).filter (fun w ↦ (w.take k).toFinset = A∪U)).card =
        k.factorial * (S.card - k).factorial := by
      have e := exact_take S (A∪U) (prop U hu).2
      simpa only [(prop U hu).1] using e
    rw [← sum, sum_congr rfl row, sum_const, nsmul_eq_mul]
    dsimp only [P]
    rw [card_powersetCard, card_sdiff_of_subset ok.1]
    simp only [Nat.cast_id]
    ring
  · rw [ite_eq_right ok, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    obtain ⟨hw, a⟩ := mem_filter.mp h
    have f := facts w hw
    exact ok ⟨a.trans f.1, (card_le_card a).trans_eq f.2⟩

/-- **Revealed forest.** The first $k$ edges of the random order are present. All
labels remain as vertices, including isolated singleton components.

Source: derived for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public def forest {n} (h : History n) (k : ℕ) : SimpleGraph (Fin n) :=
    fromEdgeSet (↑((order h).take k).toFinset)

private lemma ford {n} (h : History n) :
    (order h).Nodup ∧ (order h).toFinset = edges (tree h).val := (mem_orders ..).mp h.2.2

private lemma forest_edges {n} (h : History n) (k) :
    edges (forest h k) = ((order h).take k).toFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [in_edges]
    change (fromEdgeSet _).Adj _ _ ↔ _
    rw [fromEdgeSet_adj]
    apply and_iff_left_of_imp
    intro e
    have m := List.mem_of_mem_take (List.mem_toFinset.mp e)
    have p := List.mem_toFinset.mpr m
    rw [(ford h).2] at p
    exact ((in_edges ..).mp p).ne

private lemma forest_le {n} (h : History n) (k) : forest h k ≤ (tree h).val := by
  apply edges_mono.mp
  rw [forest_edges, ←(ford h).2]
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

private lemma forest_sz {n} (h : History n) {k} (fit : k ≤ n - 1) :
    (edges (forest h k)).card = k := by
  rw [forest_edges, List.toFinset_card_of_nodup (ford h).1.take, List.length_take,
    show (order h).length = n - 1 by rw [← List.toFinset_card_of_nodup (ford h).1, (ford h).2,
    tree_edges], min_eq_left fit]

private lemma forest_eq {n} {G : Graph n} (hn : 2 ≤ n) (acy : G.IsAcyclic) :
    probability (fun h : History n ↦ forest h (edges G).card = G) = count G / Fintype.card
    (Tree n) / ((n - 1).choose (edges G).card : ℝ) := by
  classical
  let k := (edges G).card
  have le : k ≤ n - 1 := by
    have e := num_edges acy
    rw [← edges_sz] at e
    have v := card_pos.mpr (show (blocks G).Nonempty from ⟨_, part_mem _ ⟨0, by omega⟩⟩)
    dsimp [k]
    omega
  have eq (h : History n) : (forest h k = G) ↔ ((order h).take k).toFinset = edges G := by
    rw [← forest_edges]
    exact ⟨congrArg edges, fun h ↦ le_antisymm (edges_mono.mp h.le) (edges_mono.mp h.ge)⟩
  change pr _ = _
  rw [eq_pr eq]
  unfold order
  rw [history_sum (fun _ l ↦ (l.take k).toFinset = edges G), count_sum]
  have row (T : Tree n) : (((orders (edges T.val)).filter (fun l ↦ (l.take k).toFinset =
      edges G)).card : ℝ) = (if G ≤ T.val then (1 : ℝ) else 0) * (k.factorial : ℝ) *
      (n - 1 - k).factorial := by
    by_cases inc : G ≤ T.val
    · rw [ite_eq_left inc, one_mul]
      have z := exact_take (edges T.val) (edges G) (edges_mono.mpr inc)
      rw [tree_edges] at z
      exact_mod_cast z
    · rw [ite_eq_right inc, zero_mul, zero_mul]
      norm_cast
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨mem, e⟩ := mem_filter.mp hl
      apply inc
      apply edges_mono.mp
      rw [← e, ←((mem_orders ..).mp mem).2]
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  erw [sum_congr (s₁ := univ) rfl (fun T _ ↦ row T)]
  simp_rw [← sum_mul]
  rw [total_hist hn, total hn]
  have z := Nat.choose_mul_factorial_mul_factorial le
  have eq : ((n - 1).choose k : ℝ) * k.factorial * (n - 1 - k).factorial = (n - 1).factorial := by
    exact_mod_cast z
  push_cast
  rw [← eq]
  field_simp
  rfl

private lemma forest_contains {n} (hn : 2 ≤ n) (G : Graph n) {k} (fit : k ≤ n - 1) :
    probability (fun h : History n ↦ G ≤ forest h k) = count G / Fintype.card (Tree n) *
    ((k.descFactorial (edges G).card : ℝ) / (n - 1).descFactorial (edges G).card) := by
  classical
  let d := (edges G).card
  change pr _ = _
  rw [eq_pr (Q := fun h : History n ↦ edges G ⊆ ((order h).take k).toFinset) (fun h ↦
    by rw [← edges_mono, forest_edges])]
  unfold order
  rw [history_sum (fun _ w ↦ edges G ⊆ (w.take k).toFinset), count_sum]
  let m := n - 1
  let F : ℝ := if d ≤ k then ((m - d).choose (k - d) : ℝ) * k.factorial * (m - k).factorial else 0
  have row (T : Tree n) : (((orders (edges T.val)).filter (fun w ↦
      edges G ⊆ (w.take k).toFinset)).card : ℝ) = (if G ≤ T.val then 1 else 0) * F := by
    have e := contains_take (k := k) (edges T.val) (edges G) (by rw [tree_edges]; exact fit)
    rw [tree_edges] at e
    by_cases h : G ≤ T.val
    · have u := edges_mono.mpr h
      rw [ite_eq_left h, one_mul]
      by_cases q : d ≤ k
      · rw [ite_eq_left ⟨u, q⟩] at e
        dsimp only [F]
        rw [ite_eq_left q]
        exact_mod_cast e
      · rw [ite_eq_right (fun v ↦ q v.2)] at e
        dsimp only [F]
        rw [ite_eq_right q]
        exact_mod_cast e
    · rw [ite_eq_right (fun v ↦ h (edges_mono.mp v.1))] at e
      rw [ite_eq_right h, zero_mul]
      exact_mod_cast e
  erw [sum_congr (s₁ := univ) rfl (fun T _ ↦ row T), ← sum_mul, total_hist hn, total hn]
  push_cast
  by_cases q : d ≤ k
  · have dm : d ≤ m := q.trans fit
    have cf := Nat.choose_mul_factorial_mul_factorial (show k - d ≤ m - d by omega)
    rw [show m - d - (k - d) = m - k by omega] at cf
    have z := Nat.factorial_mul_descFactorial q
    have w := Nat.factorial_mul_descFactorial dm
    have a : ((m - d).choose (k - d) : ℝ) * (k - d).factorial * (m - k).factorial =
        (m - d).factorial := by
      exact_mod_cast cf
    have c : ((k - d).factorial : ℝ) * k.descFactorial d = k.factorial := by
      exact_mod_cast z
    have e : ((m - d).factorial : ℝ) * m.descFactorial d = m.factorial := by
      exact_mod_cast w
    have df : (0 : ℝ) < m.descFactorial d := by
      exact_mod_cast Nat.descFactorial_pos.mpr dm
    dsimp only [F]
    rw [ite_eq_left q]
    change _ / (_ * (m.factorial : ℝ)) = _ / _ * ((k.descFactorial d : ℝ) / m.descFactorial d)
    rw [← c, ← e, ← a]
    have nz : (0 : ℝ) < (m - d).choose (k - d) := by
      exact_mod_cast Nat.choose_pos (by omega : k - d ≤ m - d)
    field_simp
  · have ze := Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge q)
    change _ = _ / _ * ((k.descFactorial d : ℝ) / _)
    simp [F, q, ze]

private abbrev Fib {V I : Type*} (c : V → I) (i : I) := {x : V // c x = i}

private abbrev AT (V : Type*) := {T : SimpleGraph V // T.IsTree}

private lemma tree_card {V : Type*} [Fintype V] [Nonempty V] :
    Nat.card (AT V) = (Fintype.card V) ^ (Fintype.card V - 2) := by
  classical
  let k := Fintype.card V
  by_cases hk : 2 ≤ k
  · let e := Fintype.equivFin V
    let rel : SimpleGraph V ≃ SimpleGraph (Fin k) :=
        ⟨fun G ↦ G.comap e.symm, fun G ↦ G.comap e, fun G ↦ by ext; simp, fun G ↦ by ext; simp⟩
    have good (G : SimpleGraph V) : G.IsTree ↔ (rel G).IsTree := by
      let f : G ≃g rel G :=
        { toEquiv := e
          map_rel_iff' := by
            intro x y
            change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ _
            simp }
      exact f.isTree_iff
    rw [Nat.card_congr (rel.subtypeEquiv good), Nat.card_eq_fintype_card]
    exact total hk
  · have h : Fintype.card V = 1 := by
      have := Fintype.card_pos (α := V)
      omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h.le
    let t : AT V := ⟨⊥, ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ .refl _⟩, isAcyclic_bot⟩⟩
    have : Unique (AT V) := ⟨⟨t⟩, fun u ↦ Subtype.ext (Subsingleton.elim ..)⟩
    simp [h]

private def Compatible {V I} (c : V → I) (H : SimpleGraph V) := ∀ x y, H.Reachable x y ↔ c x = c y

private def localG {V I} (c : V → I) (i : I) (G : SimpleGraph V) : SimpleGraph (Fib c i) :=
    G.comap Subtype.val

private def glue {V I} (c : V → I) (g : ∀ i, AT (Fib c i)) : SimpleGraph V where
  Adj x y := ∃ (i : I) (p : c x = i) (q : c y = i), (g i).val.Adj ⟨x, p⟩ ⟨y, q⟩
  symm := ⟨fun _ _ ⟨i, p, q, h⟩ ↦ ⟨i, q, p, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, h⟩ ↦ h.ne rfl⟩

private lemma local_glue {V I} (c : V → I) (g : ∀ i, AT (Fib c i)) (i) :
    localG c i (glue c g) = (g i).val := by
  ext u v
  constructor
  · rintro ⟨j, a, b, h⟩
    obtain rfl : i = j := u.2.symm.trans a
    exact h
  · intro h
    exact ⟨i, u.2, v.2, h⟩

private lemma within {V I} (c : V → I) (g : ∀ i, AT (Fib c i)) {u v}
    (h : (glue c g).Reachable u v) : c u = c v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil =>
    rfl
  | cons e _ ih =>
    obtain ⟨_, a, b, _⟩ := e
    exact (a.trans b.symm).trans ih

private lemma glue_compat {V I} (c : V → I) (g : ∀ i, AT (Fib c i)) : Compatible c (glue c g) := by
  intro x y
  refine ⟨within c g, fun e ↦ ?_⟩
  let go : (g (c x)).val →g glue c g := ⟨Subtype.val, fun {x y} h ↦ ⟨_, x.2, y.2, h⟩⟩
  exact ((g (c x)).2.connected.preconnected ⟨x, rfl⟩ ⟨y, e.symm⟩).map go

private lemma liftReach {V I} {G : SimpleGraph V} (c : V → I) (closed : ∀ {x y}, G.Adj x y → c x =
    c y) {i} (x y : Fib c i) (r : G.Reachable x.val y.val) : (localG c i G).Reachable x y := by
  obtain ⟨w⟩ := r
  have lift {a b} (w : G.Walk a b) (ha : c a = i) (hb : c b = i) :
      (localG c i G).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction w with
            | nil =>
              exact .refl _
            | cons e _ ih =>
              have h := (closed e).symm.trans ha
              exact (show (localG c i G).Adj ⟨_, ha⟩ ⟨_, h⟩ from e).reachable.trans (ih h hb)
  exact lift w x.2 y.2

private lemma glue_forest {V I} (c : V → I) (g : ∀ i, AT (Fib c i)) : (glue c g).IsAcyclic := by
  let K := glue c g
  obtain ⟨F, le, ac, reach⟩ := K.exists_isAcyclic_reachable_eq_le
  have eq : F = K := by
    apply le_antisymm le
    intro x y adj
    obtain ⟨i, px, py, e⟩ := adj
    have loc : localG c i F ≤ (g i).val := by
      rw [← local_glue c g i]
      exact fun {_ _} a ↦ le a
    apply (old_edge loc (g i).2.isAcyclic e).mp
    apply liftReach c (fun a ↦ within c g (le a).reachable)
    rw [reach]
    exact (show K.Adj x y from ⟨i, px, py, e⟩).reachable
  change K.IsAcyclic
  rw [← eq]
  exact ac

private abbrev Forests {V I} (c : V → I) := {G : SimpleGraph V // G.IsAcyclic ∧ Compatible c G}

private def splitForest {V I} (c : V → I) (onto : Surjective c) :
    Forests c ≃ ((i : I) → AT (Fib c i)) where
  toFun G i := ⟨localG c i G.val, by
    have : Nonempty (Fib c i) := ⟨⟨_, (onto i).choose_spec⟩⟩
    refine ⟨⟨fun x y ↦ liftReach c (fun e ↦ (G.2.2 ..).mp e.reachable) x y
      ((G.2.2 ..).mpr (x.2.trans y.2.symm))⟩, ?_⟩
    exact G.2.1.embedding (show localG c i G.val ↪g G.val from
      ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩)⟩
  invFun g := ⟨glue c g, glue_forest c g, glue_compat c g⟩
  left_inv G := by
    apply Subtype.ext
    ext x y
    constructor
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      exact ⟨c x, rfl, ((G.2.2 ..).mp h.reachable).symm, h⟩
  right_inv g := funext (fun i ↦ Subtype.ext (local_glue c g i))

private def fiber {V I} [Fintype V] [DecidableEq I] (c : V → I) (i : I) :=
    univ.filter (fun x ↦ c x = i)

private lemma fib_card {V I} [Fintype V] [DecidableEq I] (c : V → I) (i) :
    Fintype.card (Fib c i) = (fiber c i).card := by
  rw [Fintype.card_subtype]
  rfl

private lemma blk_labels {V I} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {c : V → I} (onto : Surjective c) (h : Compatible c G) :
    blocks G = univ.image (fiber c) := by
  have eq (x) : block G x = fiber c (c x) := by
    ext y
    rw [mem_blk]
    simp only [fiber, mem_filter, mem_univ, true_and]
    exact (h x y).trans eq_comm
  ext A
  simp only [blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨c v, (eq v).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨v, rfl⟩ := onto i
    exact ⟨v, eq v⟩

private lemma fib_inj {V I} [Fintype V] [DecidableEq I] (c : V → I) (onto : Surjective c) :
    Injective (fiber c) := by
  intro a b eq
  obtain ⟨x, h⟩ := onto a
  have mem : x ∈ fiber c a := by
    simp [fiber, h]
  rw [eq] at mem
  exact h.symm.trans (mem_filter.mp mem).2

-- A forest with this partition is precisely one independent choice of a tree on
-- each fiber. Its completion weight is constant over these choices.
private lemma pi_mass {n I} [Fintype I] [DecidableEq I] (hn : 2 ≤ n) (c : V n →
    I) (onto : Surjective c) : let b := Fintype.card I
probability (fun h : History n ↦ Compatible c (forest h (n - b))) = (∏ i,
    (Fintype.card (Fib c i) : ℝ) ^ (Fintype.card (Fib c i) - 1)) / (((n - 1).choose (b - 1) : ℝ) *
    (n : ℝ) ^ (n - b)) := by
  classical
  let b := Fintype.card I
  have bpos : 0 < b := Fintype.card_pos_iff.mpr ⟨c ⟨0, by omega⟩⟩
  have bn : b ≤ n := by
    simpa using Fintype.card_le_of_surjective c onto
  let k := n - b
  let P (G : Forests c) (h : History n) := forest h k = G.val
  let _ : Fintype (Forests c) := Fintype.ofFinite _
  have iff (h : History n) : Compatible c (forest h k) ↔ ∃ G ∈ univ, P G h :=
      ⟨fun a ↦ ⟨⟨_, (tree h).2.isAcyclic.anti (forest_le h k), a⟩, mem_univ _, rfl⟩, fun ⟨G, _, a⟩ ↦
      a.symm ▸ G.2.2⟩
  have size (G : Forests c) : (blocks G.val).card = b := by
    rw [blk_labels onto G.2.2, card_image_of_injective _ (fib_inj c onto), card_univ]
  let w : ℝ := ∏ i, (Fintype.card (Fib c i) : ℝ)
  have wt (G : Forests c) : W G.val = w := by
    unfold W
    rw [blk_labels onto G.2.2, prod_image (fib_inj c onto).injOn]
    simp only [w, fib_card]
  have row (G : Forests c) : pr (P G) = ((n : ℝ) ^ (b - 1) * w / n) / Fintype.card (Tree n) /
      ((n - 1).choose k : ℝ) := by
    have el := num_edges G.2.1
    rw [size] at el
    have ed : (edges G.val).card = k := by
      rw [edges_sz]
      dsimp only [k]
      omega
    have z := forest_eq hn G.2.1
    rw [ed] at z
    change probability _ = _
    rw [z]
    have ex := ext_law (by omega : 0 < n) G.2.1
    rw [size, wt] at ex
    rw [(eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr ex]
  change pr _ = _
  rw [eq_pr iff, union_eq univ P (fun _ _ _ _ _ a b ↦ Subtype.ext (a.symm.trans b)),
    sum_congr rfl (fun G _ ↦ row G), sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_congr (splitForest c onto), Nat.card_pi, total hn]
  push_cast
  have cnt (i : I) : Nat.card (AT (Fib c i)) = Fintype.card (Fib c i) ^
      (Fintype.card (Fib c i) - 2) := by
    have : Nonempty (Fib c i) := ⟨_, (onto i).choose_spec⟩
    exact tree_card
  have product : (∏ i : I, (Nat.card (AT (Fib c i)) : ℝ)) * w = ∏ i, (Fintype.card (Fib c i) : ℝ) ^
      (Fintype.card (Fib c i) - 1) := by
    unfold w
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [cnt, Nat.cast_pow]
    let m := Fintype.card (Fib c i)
    by_cases one : m = 1
    · simp [show Fintype.card (Fib c i) = 1 from one]
    · have pos := Fintype.card_pos_iff.mpr (show Nonempty (Fib c i) from ⟨_, (onto i).choose_spec⟩)
      change (m : ℝ) ^ (m - 2) * m = (m : ℝ) ^ (m - 1)
      rw [← pow_succ]
      congr 1
      omega
  rw [← product]
  have ch : (n - 1).choose k = (n - 1).choose (b - 1) := by
    rw [← Nat.choose_symm (show k ≤ n - 1 by dsimp [k]; omega)]
    congr 1
    dsimp [k]
    omega
  rw [ch]
  change _ = _ / (_ * (n : ℝ) ^ k)
  have power : (n : ℝ) ^ (b - 1) * (n : ℝ) ^ k = (n : ℝ) ^ (n - 2) * n := by
    rw [← pow_add, ← pow_succ]
    congr 1
    dsimp [k]
    omega
  have ne : (0 : ℝ) < (n - 1).choose (b - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : b - 1 ≤ n - 1)
  change _ = (_ * w) / (((n - 1).choose (b - 1) : ℝ) * (n : ℝ) ^ k)
  field_simp
  linear_combination (norm := ring_nf) (∏ i : I, (Nat.card (AT (Fib c i)) : ℝ)) * w * power

private lemma rank_forest {n} {G : Graph n} (eq : (edges G).card + (blocks G).card = n) :
    G.IsAcyclic := by
  obtain ⟨F, le, ac, r⟩ := G.exists_isAcyclic_reachable_eq_le
  have p (x : V n) : block F x = block G x := by
    ext y
    rw [mem_blk, mem_blk, r]
  have parts : blocks F = blocks G := by
    unfold blocks
    rw [funext p]
  have z := num_edges ac
  rw [← edges_sz, parts] at z
  have h := eq_of_subset_of_card_le (edges_mono.mpr le) (by omega : (edges G).card ≤ (edges F).card)
  exact (le_antisymm le (edges_mono.mp h.ge)) ▸ ac

private def spine {n x y} (p : (⊤ : Graph n).Walk x y) := p.toSubgraph.spanningCoe

private lemma spine_edges {n x y} (p : (⊤ : Graph n).Walk x y) :
    edges (spine p) = p.edges.toFinset := by
  classical
  ext e
  change e ∈ (spine p).edgeFinset ↔ _
  rw [mem_edgeFinset, spine, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  simp

private lemma spine_struct {n x y} (p : (⊤ : Graph n).Walk x y) (simple : p.IsPath) :
    (spine p).IsAcyclic ∧ W (spine p) = p.length + 1 ∧ (blocks (spine p)).card = n - p.length ∧
    (edges (spine p)).card = p.length := by
  classical
  let A := p.support.toFinset
  let G := spine p
  have cardA : A.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup simple.support_nodup, p.length_support]
  have conn {a b} (ha : a ∈ A) (hb : b ∈ A) : G.Reachable a b := by
    let u : p.toSubgraph.verts := ⟨a, (p.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp ha)⟩
    let v : p.toSubgraph.verts := ⟨b, (p.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp hb)⟩
    let inc : p.toSubgraph.coe →g p.toSubgraph.spanningCoe := ⟨Subtype.val, fun {i j} h ↦ h⟩
    have hh : p.toSubgraph.coe.Reachable u v := p.toSubgraph_connected.preconnected u v
    exact hh.map inc
  have inside {a b} (h : G.Adj a b) : a ∈ A ∧ b ∈ A :=
      ⟨List.mem_toFinset.mpr (p.mem_support_of_adj_toSubgraph h),
      List.mem_toFinset.mpr (p.mem_support_of_adj_toSubgraph h.symm)⟩
  have path {a b} (r : G.Reachable a b) : a = b ∨ a ∈ A ∧ b ∈ A := by
    obtain ⟨w⟩ := r
    induction w with
    | nil =>
      exact Or.inl rfl
    | cons e _ ih =>
      have h := inside e
      rcases ih with rfl | v
      · exact Or.inr h
      · exact Or.inr ⟨h.1, v.2⟩
  have eq (a) : block G a = if a ∈ A then A else {a} := by
    ext b
    rw [mem_blk]
    by_cases h : a ∈ A
    · rw [ite_eq_left h]
      exact ⟨fun r ↦ (path r).elim (fun e ↦ e ▸ h) And.right, conn h⟩
    · rw [ite_eq_right h, mem_singleton]
      exact ⟨fun r ↦ ((path r).resolve_right (fun p ↦ h p.1)).symm, fun e ↦ e ▸ .refl _⟩
  let sing : V n ↪ Finset (V n) := ⟨Singleton.singleton, fun _ _ h ↦ singleton_injective h⟩
  have hx : x ∈ A := List.mem_toFinset.mpr p.start_mem_support
  have parts : blocks G = insert A (Aᶜ.map sing) := by
    ext B
    rw [blocks, mem_image, mem_insert, Finset.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      rw [eq]
      by_cases h : a ∈ A
      · simp [h]
      · exact Or.inr ⟨a, mem_compl.mpr h, by rw [ite_eq_right h]; rfl⟩
    · rintro (rfl|⟨a, ha, rfl⟩)
      · exact ⟨x, mem_univ _, by rw [eq, ite_eq_left hx]⟩
      · exact ⟨a, mem_univ _, by rw [eq, ite_eq_right (mem_compl.mp ha)]; rfl⟩
  have no : A ∉ Aᶜ.map sing := by
    intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_map.mp h
    exact (mem_compl.mp ha) (e ▸ mem_singleton_self a)
  have b : (blocks G).card = n - p.length := by
    rw [parts, card_insert_of_notMem no, card_map, card_compl, Fintype.card_fin, cardA]
    have le := card_le_univ A
    rw [cardA, Fintype.card_fin] at le
    omega
  have edge : (edges G).card = p.length := by
    rw [spine_edges, List.toFinset_card_of_nodup simple.isTrail.edges_nodup, p.length_edges]
  have ac : G.IsAcyclic := by
    apply rank_forest; rw [edge, b]
    have hi := card_le_univ A; rw [cardA, Fintype.card_fin] at hi; omega
  refine ⟨ac, ?_, b, edge⟩
  change (∏ B ∈ blocks G, (B.card : ℝ)) = _
  rw [parts, prod_insert no, prod_map]
  simp only [show ∀ a, (sing a).card = 1 from fun a ↦ card_singleton a, prod_const_one, mul_one,
    cardA, Nat.cast_succ, Nat.cast_zero, zero_add]

private abbrev Mid {n} (x y : V n) := {a : V n // a ≠ x ∧ a ≠ y}

private abbrev Code {n} (x y : V n) (j : ℕ) := Fin j ↪ Mid x y

private def names {n j} {x y : V n} (e : Code x y j) := List.ofFn (fun i : Fin j ↦ (e i).val)

private def via {n j} {x y : V n} (e : Code x y j) := x::(names e++[y])

private lemma via_nodup {n j} {x y : V n} (ne : x ≠ y) (e : Code x y j) : (via e).Nodup := by
  have mid := List.nodup_ofFn.mpr (show Injective (fun i ↦ (e i).val) from
      Subtype.val_injective.comp e.injective)
  simp only [via, List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
  refine ⟨?_, mid, by simp, ?_⟩
  · simp [names, ne, show ∀ i, (e i).val ≠ x from fun i ↦ (e i).2.1]
  · intro a h b hb
    subst b
    simp only [names, List.mem_ofFn] at h
    obtain ⟨i, rfl⟩ := h
    exact (e i).2.2

private def walk {n j} {x y : V n} (ne : x ≠ y) (e : Code x y j) : (⊤ : Graph n).Walk x y := by
  let l := via e
  have h : l≠[] := by
    simp [l, via]
  have adj : l.IsChain (⊤ : Graph n).Adj :=
      (via_nodup ne e).isChain.imp (fun {a b} ne ↦ (top_adj ..).mpr ne)
  exact (Walk.ofSupport l h adj).copy (by simp [l, via]) (by simp [l, via])

private lemma support_walk {n j} {x y : V n} (ne : x ≠ y) (e : Code x y j) :
    (walk ne e).support = via e := by
  simp [walk, Walk.support_ofSupport]

private lemma simple_walk {n j} {x y : V n} (ne : x ≠ y) (e : Code x y j) : (walk ne e).IsPath := by
  rw [Walk.isPath_def, support_walk]
  exact via_nodup ne e

private lemma len_walk {n j} {x y : V n} (ne : x ≠ y) (e : Code x y j) :
    (walk ne e).length = j + 1 := by
  have h := (walk ne e).length_support
  rw [support_walk] at h
  simp [via, names] at h
  omega

private lemma walk_inj {n j} {x y : V n} (ne : x ≠ y) {e f : Code x y j} (eq : walk ne e =
    walk ne f) : e = f := by
  have s := congrArg Walk.support eq
  rw [support_walk, support_walk] at s
  change x::(names e++[y]) = x::(names f++[y]) at s
  have h := List.append_cancel_right (List.cons.inj s).2
  apply Embedding.ext
  intro i
  apply Subtype.ext
  have eh := List.ofFn_inj.mp h
  exact congrFun eh i

private lemma walk_onto {n j} {x y : V n} (ne : x ≠ y) {p : (⊤ : Graph n).Walk x y}
    (simple : p.IsPath) (len : p.length = j + 1) : ∃ e : Code x y j, walk ne e = p := by
  have length := p.length_support
  rw [len] at length
  have heads : p.support.head?=some x := by
    rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  have lasts : p.support.getLast?=some y := by
    rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  generalize eq : p.support = l at length heads lasts
  have nd := simple.support_nodup
  rw [eq] at nd
  cases l with
  | nil =>
    simp at length
  | cons a l =>
    have ha : a = x := by
      simpa using heads
    subst a
    cases l using List.reverseRecOn with
    | nil =>
      simp at length
    | append_singleton l b =>
      have hb : b = y := by
        rw [← List.cons_append, List.getLast?_append] at lasts
        simpa using lasts
      subst b
      have lsz : l.length = j := by
        simp at length
        omega
      have uniq := List.nodup_cons.mp nd
      have tail := List.nodup_append.mp uniq.2
      let f (i : Fin j) : Mid x y := by
        refine ⟨l[i.val]'(by rw [lsz]; exact i.isLt), ?_⟩
        constructor
        · intro h
          apply uniq.1
          apply List.mem_append_left
          rw [← h]
          exact List.getElem_mem _
        · intro h
          have z := tail.2.2 _ (List.getElem_mem (l := l) (n :=
              i.val) (by rw [lsz]; exact i.isLt)) y (by simp)
          exact z h
      have inj : Injective f := by
        intro i k same
        apply Fin.ext
        exact (List.Nodup.getElem_inj_iff tail.1).mp (congrArg Subtype.val same)
      let e : Code x y j := ⟨f, inj⟩
      refine ⟨e, Walk.ext_support ?_⟩
      rw [support_walk, eq]
      change x::(List.ofFn (fun i : Fin j ↦ (f i).val)++[y]) = x::(l++[y])
      congr 2
      apply List.ext_getElem
      · simpa using lsz.symm
      · intro i hi hi'
        simp [f]

private lemma code_card {n j} {x y : V n} (ne : x ≠ y) :
    Fintype.card (Code x y j) = (n - 2).descFactorial j := by
  let e : Mid x y≃↥(({x, y} : Finset (V n))ᶜ) := Equiv.subtypeEquivRight (fun _ ↦ by simp)
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_congr e, Fintype.card_coe,
    card_compl, Fintype.card_fin, card_pair ne]

private lemma transfer_ne {n x y} {p : (⊤ : Graph n).Walk x y} {G : Graph n} (le : spine p ≤ G) :
    ∀ e, e ∈ p.edges → e ∈ G.edgeSet := by
  intro e he
  apply edgeSet_mono le
  rw [spine, Subgraph.edgeSet_spanningCoe, p.edgeSet_toSubgraph]
  exact he

private lemma sp_le_map {n} {G : Graph n} {x y} (p : G.Walk x y) : spine (p.mapLe le_top) ≤ G := by
  classical
  apply edges_mono.mp
  rw [spine_edges, p.edges_mapLe_eq_edges]
  intro e h
  change e ∈ G.edgeFinset
  rw [mem_edgeFinset]
  exact p.edges_subset_edgeSet (List.mem_toFinset.mp h)

private lemma unique_len {n} {T : Graph n} (tr : T.IsTree) {x y} (p : T.Walk x y) (h : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨w, hw⟩ := tr.connected.exists_walk_length_eq_dist x y
  have e := (isAcyclic_iff_subsingleton_path.mp tr.isAcyclic x y).elim (⟨p, h⟩ : T.Path x y) ⟨w,
      w.isPath_of_length_eq_dist hw⟩
  exact (congrArg (fun q : T.Path x y ↦ q.val.length) e).trans hw

private lemma unique_w {n} {G : Graph n} (ac : G.IsAcyclic) {x y} {p q : (⊤ : Graph n).Walk x y}
    (a : p.IsPath) (b : q.IsPath) (pin : spine p ≤ G) (qin : spine q ≤ G) : p = q := by
  let u := p.transfer G (transfer_ne pin)
  let v := q.transfer G (transfer_ne qin)
  have s : u.IsPath := by
    simpa only [u, Walk.isPath_def, Walk.support_transfer] using a.support_nodup
  have t : v.IsPath := by
    simpa only [v, Walk.isPath_def, Walk.support_transfer] using b.support_nodup
  have e := (isAcyclic_iff_subsingleton_path.mp ac x y).elim (⟨u, s⟩ : G.Path x y) ⟨v, t⟩
  apply Walk.ext_support
  simpa [u, v] using congrArg (fun w : G.Path x y ↦ w.val.support) e

private def joint {n} (a b : V n) (k d : ℕ) :=
    probability (fun h : History n ↦ (tree h).val.dist a b = d ∧ (forest h k).Reachable a b)

-- Paths with the specified endpoints are disjoint events in a tree. Count a path
-- in the revealed prefix by sampling its edges without replacement.
private lemma joint_law {n} (hn : 2 ≤ n) {x y : V n} (ne : x ≠ y) {k} (fit : k ≤ n - 1) (j : ℕ) :
    joint x y k (j + 1) = (j + 2 : ℝ) / (n - 1 : ℝ) * (k.descFactorial (j + 1) : ℝ) / (n : ℝ) ^ (j +
    1) := by
  classical
  let P (e : Code x y j) (h : History n) := spine (walk ne e) ≤ forest h k
  have iff (h : History n) : ((tree h).val.dist x y = j + 1 ∧ (forest h k).Reachable x y) ↔
      ∃ e ∈ univ, P e h := by
    constructor
    · rintro ⟨d, r⟩
      obtain ⟨w, l⟩ := r.exists_walk_length_eq_dist
      have sp := w.isPath_of_length_eq_dist l
      have q := unique_len (tree h).2 (w.mapLe (forest_le h k)) (by simpa only [Walk.isPath_def,
          Walk.support_mapLe_eq_support] using sp.support_nodup)
      simp only [Walk.length_mapLe] at q
      obtain ⟨e, t⟩ := walk_onto (j := j) ne (p := w.mapLe le_top) (by simpa only [Walk.isPath_def,
          Walk.support_mapLe_eq_support] using sp.support_nodup) (by simp [q, d])
      exact ⟨e, mem_univ _, by unfold P; rw [t]; exact sp_le_map _⟩
    · rintro ⟨e, _, p⟩
      let w := walk ne e
      let u := w.transfer (forest h k) (transfer_ne p)
      let t := w.transfer (tree h).val (transfer_ne (p.trans (forest_le h k)))
      have st : t.IsPath := by
        simpa [t, w, Walk.isPath_def, Walk.support_transfer] using (simple_walk ne e).support_nodup
      exact ⟨(unique_len (tree h).2 t st).symm.trans (by simpa [t, w] using len_walk ne e), ⟨u⟩⟩
  let d := j + 1
  let m := n - 1
  let w : ℝ := (d + 1 : ℝ) / (n : ℝ) ^ d * ((k.descFactorial d : ℝ) / m.descFactorial d)
  have row (e : Code x y j) : pr (P e) = w := by
    let p := walk ne e
    let G := spine p
    have len : p.length = d := len_walk ne e
    have st := spine_struct p (simple_walk ne e)
    obtain ⟨ac, W, b, ed⟩ := st
    rw [len] at W b ed
    have le : d + 1 ≤ n := by
      have l := List.toFinset_card_of_nodup (simple_walk ne e).support_nodup
      have v := card_le_univ p.support.toFinset
      rw [l, p.length_support, len, Fintype.card_fin] at v
      exact v
    change probability _ = _
    rw [forest_contains hn G fit, ed, total hn, Nat.cast_pow]
    have val := ext_law (by omega : 0 < n) ac
    rw [b, W] at val
    dsimp only [w]
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have eq : (n : ℝ) ^ (n - d - 1) * (n : ℝ) ^ d = (n : ℝ) ^ (n - 2) * n := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    apply (mul_left_inj' (show (n : ℝ) ≠ 0 by positivity)).mp
    dsimp only [G]
    linear_combination (norm := ring_nf) (n : ℝ) ^ d * val + (d + 1 : ℝ) * eq
  change pr _ = _
  rw [eq_pr iff, union_eq _ _ (fun h _ _ _ _ a b ↦
    walk_inj ne (unique_w ((tree h).2.isAcyclic.anti (forest_le h k)) (simple_walk ..)
    (simple_walk ..) a b)), sum_congr rfl (fun e _ ↦ row e), sum_const, card_univ, nsmul_eq_mul,
    code_card ne]
  by_cases ok : j ≤ n - 2
  · have h : m = (n - 2) + 1 := by
      dsimp [m]
      omega
    have fac : m.descFactorial d = m * (n - 2).descFactorial j := by
      rw [h]
      exact Nat.succ_descFactorial_succ ..
    have nz : (0 : ℝ) < (n - 2).descFactorial j := by
      exact_mod_cast Nat.descFactorial_pos.mpr ok
    unfold w
    rw [fac, Nat.cast_mul]
    dsimp only [d, m]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_succ]
    have np : (1 : ℝ) < n := by
      exact_mod_cast hn
    field_simp
    ring
  · have ze := Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge ok)
    have zk : k.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [ze, zk]
    simp

private lemma pair_pref {n} (hn : 2 ≤ n) {G : Graph n} (ac : G.IsAcyclic) {l}
    (hl : l ∈ orders (edges G)) {A B} (a : A ∈ blocks G) (b : B ∈ blocks G) (ne : A ≠ B) :
    probability (fun h : History n ↦ ∃ x ∈ A, ∃ y ∈ B, l++[s(x, y)] <+: order h) / pref l =
    ((A.card : ℝ) + B.card) / ((n : ℝ) * ((blocks G).card - 1 : ℝ)) := by
  classical
  let X := A ×ˢ B
  let ev (p : V n × V n) (h : History n) := l++[s(p.1, p.2)] <+: order h
  have iff (h : History n) : (∃ x ∈ A, ∃ y ∈ B, l++[s(x, y)] <+: order h) ↔ ∃ p ∈ X, ev p h := by
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, e⟩
    · rintro ⟨⟨x, y⟩, h, e⟩
      exact ⟨x, (mem_product.mp h).1, y, (mem_product.mp h).2, e⟩
  have dis (h : History n) (p) (hp : p ∈ X) (q) (hq : q ∈ X) (u : ev p h) (v : ev q h) : p = q := by
    have key (z) (hz : ev z h) : (order h).take (l.length + 1) = l++[s(z.1, z.2)] := by
      obtain ⟨w, e⟩ := hz
      rw [← e, ← show (l++[s(z.1, z.2)]).length = l.length + 1 by simp, List.take_left]
    have edge := List.append_cancel_left ((key p u).symm.trans (key q v))
    have eq := (List.cons.inj edge).1
    rcases Sym2.eq_iff.mp eq with ⟨x, y⟩|⟨x, y⟩
    · exact Prod.ext x y
    · exact (Finset.disjoint_left.mp (disjoint_blk a b ne) (mem_product.mp hp).1 (x.symm ▸
          (mem_product.mp hq).2)).elim
  change pr _ / _ = _
  rw [eq_pr iff, union_eq X ev dis, sum_div]
  let rate : ℝ := (1 / (A.card : ℝ) + 1 / (B.card : ℝ)) / ((n : ℝ) * ((blocks G).card - 1 : ℝ))
  have row (p) (hp : p ∈ X) : pr (ev p) / pref l = rate := by
    obtain ⟨a', b'⟩ := mem_product.mp hp
    have ax := (in_own a _).mp a'
    have by' := (in_own b _).mp b'
    have no : ¬ G.Reachable p.1 p.2 := fun r ↦ ne (ax.symm.trans (((same ..).mpr r).trans by'))
    simpa only [ev, pref, probability, rate, ax, by'] using endpoint hn ac hl no
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  unfold X rate
  rw [card_product, Nat.cast_mul]
  have az : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty_block a)).ne'
  have bz : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty_block b)).ne'
  ring_nf
  field_simp
  ring

private def q (n r d : ℕ) := ((n - 1 - r).descFactorial d : ℝ) / (n : ℝ) ^ d

private def kernel (n r j : ℕ) := (j + 2 : ℝ) / (n - 1 : ℝ) * q n r (j + 1)

private def survive {n} (x y : V n) (r : ℕ) :=
    probability (fun h : History n ↦ (forest h (n - 1 - r)).Reachable x y)

private lemma survival_eq {n} (hn : 2 ≤ n) (r : ℕ) {x y : V n} (ne : x ≠ y) :
    survive x y r = ∑ j ∈ range n, kernel n r j := by
  let k := n - 1 - r
  let P (j : ℕ) (h : History n) := (tree h).val.dist x y = j + 1 ∧ (forest h k).Reachable x y
  have iff (h : History n) : (forest h k).Reachable x y ↔ ∃ j ∈ range n, P j h := by
    constructor
    · intro rr
      obtain ⟨p, eq⟩ := (tree h).2.connected.exists_walk_length_eq_dist x y
      have sp := p.isPath_of_length_eq_dist eq
      have z := card_le_univ p.support.toFinset
      rw [List.toFinset_card_of_nodup sp.support_nodup, p.length_support, Fintype.card_fin] at z
      have pos : p.length ≠ 0 := fun h ↦ ne (Walk.Nil.eq (Walk.length_eq_zero_iff.mp h))
      exact ⟨p.length - 1, mem_range.mpr (by omega), by omega, rr⟩
    · rintro ⟨_, _, _, e⟩
      exact e
  change pr _ = _
  rw [eq_pr iff, union_eq _ _ (fun h i _ j _ a b ↦ by have e := a.1.symm.trans b.1; omega)]
  apply sum_congr rfl
  intro j _
  exact (joint_law hn ne (by omega : k ≤ n - 1) j).trans (by unfold kernel q; ring)

private def HZ (n r d : ℕ) : ℝ := ((d : ℝ) * (r + 1) + (d : ℝ) * (d - 1) / 2) / n

private def rate (n r j : ℕ) : ℝ := (r + 1 + j : ℝ) / n

private lemma haz_sum (n r d : ℕ) : (∑ j ∈ range d, rate n r j) = HZ n r d := by
  have h (d : ℕ) : 2 * (∑ j ∈ range d, (r + 1 + j : ℝ)) = 2 * (d : ℝ) * (r + 1) + (d : ℝ) *
      (d - 1) := by
    induction d with
    | zero =>
      simp
    | succ d ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  unfold HZ rate
  rw [← sum_div]
  congr 1
  linarith only [h d]

private lemma qprod {n r d} (fit : r + d + 1 ≤ n) : q n r d = ∏ j ∈ range d, (1 - rate n r j) := by
  induction d with
  | zero =>
    simp [q]
  | succ d ih =>
    rw [prod_range_succ, ← ih (by omega)]
    unfold q rate
    rw [Nat.descFactorial_succ, pow_succ, show n - 1 - r - d = n - (r + 1 + d) by omega,
      Nat.cast_mul, Nat.cast_sub (by omega : r + 1 + d ≤ n)]
    push_cast
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

private lemma log_error {n r d} (fit : r + d + 1 ≤ n) (small : rate n r d ≤ 1 / 2) :
    |Real.log (q n r d) + HZ n r d| ≤ 2 * rate n r d * HZ n r d := by
  let v := rate n r d
  have frac (j : ℕ) (h : j ∈ range d) : 0 ≤ rate n r j ∧ rate n r j ≤ v := by
    refine ⟨by unfold rate; positivity, ?_⟩
    unfold v rate
    gcongr
    exact_mod_cast (mem_range.mp h).le
  have pos (j : ℕ) (h : j ∈ range d) : 0 < 1 - rate n r j := by
    have b := (frac j h).2
    change v ≤ 1 / 2 at small
    linarith
  rw [qprod fit, Real.log_prod (fun j hj ↦ (pos j hj).ne'), ← haz_sum, ← sum_add_distrib, mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j hj
  let u := rate n r j
  obtain ⟨lo, up⟩ := frac j hj
  change u ≤ v at up
  change 0 ≤ u at lo
  change v ≤ 1 / 2 at small
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg lo]; linarith) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_of_nonneg lo] at h
  change |Real.log (1 - u) + u| ≤ 2 * v * u
  rw [add_comm]
  apply h.trans
  apply (div_le_iff₀ (pos j hj)).mpr
  change u ^ 2 ≤ 2 * v * u * (1 - u)
  nlinarith only [mul_nonneg (sub_nonneg.mpr up) lo, mul_nonneg lo (mul_nonneg (lo.trans up)
      (show 0 ≤ 1 - 2 * u by linarith))]

private lemma exp_bound {n r d} (d0 : 0 < d) :
    q n r d ≤ Real.exp (-((d : ℝ) * (d - 1) / (2 * n))) := by
  by_cases fit : r + d + 1 ≤ n
  · rw [qprod fit]
    apply le_trans _ (Real.exp_le_exp.mpr (show - HZ n r d ≤ -((d : ℝ) * (d - 1) / (2 * n)) by
        unfold HZ
        have h := Nat.cast_nonneg d (α := ℝ)
        have np : (0 : ℝ) < n := by
          exact_mod_cast (show 0 < n by omega)
        field_simp
        nlinarith [mul_nonneg h (Nat.cast_nonneg r (α := ℝ))])); rw [← haz_sum, ← sum_neg_distrib,
            Real.exp_sum]; apply Finset.prod_le_prod₀
    · intro i hi
      have j := mem_range.mp hi
      unfold rate
      apply sub_nonneg.mpr
      apply (div_le_one (Nat.cast_pos.mpr (show 0 < n by omega))).mpr
      exact_mod_cast (show r + 1 + i ≤ n by omega)
    · intro i _
      linarith only [Real.add_one_le_exp (-(rate n r i))]
  · have zero := Nat.descFactorial_eq_zero_iff_lt.mpr (show n - 1 - r < d by omega)
    simp [q, zero, (Real.exp_pos _).le]

private def root (n : ℕ) := Real.sqrt n

private lemma root_sq (n : ℕ) : root n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

private lemma window {M R D : ℕ → ℕ} {t x : ℝ} (inf : Tendsto M atTop atTop) (hr : Tendsto (fun n ↦
    (R n : ℝ) / root (M n)) atTop (𝓝 t)) (hd : Tendsto (fun n ↦ (D n : ℝ) /
    root (M n)) atTop (𝓝 x)) : Tendsto (fun n ↦ q (M n) (R n) (D n)) atTop (𝓝 (Real.exp (-(t * x +
    x ^ 2 / 2)))) := by
  have inv : Tendsto (fun n ↦ (root (M n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp inf))
  have dr := hd.sub inv
  have rr := hr.add inv
  rw [sub_zero] at dr
  rw [add_zero] at rr
  have hz : Tendsto (fun n ↦ HZ (M n) (R n) (D n)) atTop (𝓝 (t * x + x ^ 2 / 2)) := by
    have z := (rr.mul hd).add ((hd.mul dr).div_const 2)
    rw [← sq] at z
    apply z.congr'
    filter_upwards [inf.eventually_gt_atTop 0] with n hn
    unfold HZ
    rw [← root_sq (M n)]
    ring
  have sm : Tendsto (fun n ↦ rate (M n) (R n) (D n)) atTop (𝓝 0) := by
    have z := (rr.add hd).mul inv
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards with n
    unfold rate
    rw [← root_sq (M n)]
    ring
  have ok : ∀ᶠ n in atTop, R n + D n + 1 ≤ M n ∧ rate (M n) (R n) (D n) ≤ 1 / 2 := by
    filter_upwards [sm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
        inf.eventually_gt_atTop 0] with n h hn
    have hi := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp h
    refine ⟨?_, h.le⟩
    have l : (R n : ℝ) + D n + 1 ≤ M n := by
      linarith [hi]
    exact_mod_cast l
  have err : Tendsto (fun n ↦ Real.log (q (M n) (R n) (D n)) +
      HZ (M n) (R n) (D n)) atTop (𝓝 0) := by
    have z := (sm.const_mul 2).mul hz
    rw [mul_zero, zero_mul] at z
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
    filter_upwards [ok] with n h
    exact log_error h.1 h.2
  have z := err.sub hz
  rw [zero_sub] at z
  apply ((Real.continuous_exp.tendsto _).comp z).congr'
  filter_upwards [ok, inf.eventually_gt_atTop 0] with n ⟨fit, _⟩ hn
  change Real.exp ((Real.log _ + _) - _) = _
  rw [add_sub_cancel_right, Real.exp_log]
  unfold q
  apply div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))) (pow_pos
      (Nat.cast_pos.mpr hn) _)

private def grid (s x : ℝ) := ⌊s * x⌋₊

private lemma integral_step (s : ℝ) (pos : 0 < s) (M : ℕ) (f : ℕ → ℝ) (cut : ∀ j, M ≤ j → f j = 0) :
    (∫ y in Set.Ici (0 : ℝ), f (grid s y)) = (∑ j ∈ range M, f j) / s := by
  let I (j : ℕ) := Set.Ico ((j : ℝ) / s) ((j + 1 : ℝ) / s)
  let F (j : ℕ) := (I j).indicator (fun _ : ℝ ↦ f j)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have char (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y ∈ I j ↔ grid s y = j := by
    rw [grid, Nat.floor_eq_iff (mul_nonneg pos.le hy)]
    dsimp [I]
    rw [Set.mem_Ico, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm s y]
  have eq : (fun y : ℝ ↦ f (grid s y)) =ᵐ[μ] (fun y ↦ ∑ j ∈ range M, F j y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    have row (j : ℕ) : F j y = if j = grid s y then f j else 0 := by
      simp [F, Set.indicator_apply, char y hy, eq_comm]
    simp_rw [row]
    by_cases h : grid s y < M
    · simp [mem_range, h]
    · simp [mem_range, h, cut _ (Nat.le_of_not_gt h)]
  have subset (j : ℕ) : I j ⊆ Set.Ici (0 : ℝ) :=
      fun _ h ↦ (div_nonneg (Nat.cast_nonneg _) pos.le).trans h.1
  have int (j : ℕ) : Integrable (F j) μ := by
    apply Integrable.integrableOn
    apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
    exact measure_Ico_lt_top.ne
  have val (j : ℕ) : (∫ y, F j y ∂μ) = f j / s := by
    have le : (j : ℝ) / s ≤ (j + 1 : ℝ) / s := by
      gcongr
      linarith
    dsimp only [F, μ]
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (subset j), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr le), smul_eq_mul]
    ring
  rw [integral_congr_ae eq, integral_finsetSum _ (fun j _ ↦ int j), sum_congr rfl (fun j _ ↦ val j),
    sum_div]

private def curve (n r : ℕ) (u : ℝ) := root n * kernel n r (grid (root n) u)

private lemma area {n} (hn : 2 ≤ n) (r : ℕ) {x y : V n} (ne : x ≠ y) :
    survive x y r=∫ u in Set.Ici (0 : ℝ), curve n r u := by
  have h : 0 < root n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [survival_eq hn r ne]
  unfold curve
  rw [integral_step (root n) h n (fun j ↦ root n * kernel n r j) (by intro j ge; simp [kernel, q,
    Nat.sub_eq_zero_of_le (show n - 1 - r ≤ j by omega)]), ← mul_sum, mul_div_cancel_left₀ _ h.ne']

private lemma grid_lim {M : ℕ → ℕ} (large : Tendsto M atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i ↦ (grid (root (M i)) x : ℝ) / root (M i)) atTop (𝓝 x) := by
  have inf : Tendsto (fun i ↦ root (M i)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have inv := tendsto_inv_atTop_zero.comp inf
  have lo := (tendsto_const_nhds (x := x)).sub inv
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _ <;>
      filter_upwards [inf.eventually_gt_atTop 0] with i pos
  · apply (le_div_iff₀ pos).mpr
    change (x - (root (M i))⁻¹) * root (M i) ≤ _
    rw [sub_mul, inv_mul_cancel₀ pos.ne']
    have h := Nat.lt_floor_add_one (root (M i) * x)
    unfold grid
    linarith only [h]
  · apply (div_le_iff₀ pos).mpr
    simpa [grid, mul_comm] using Nat.floor_le (mul_nonneg pos.le hx)

private lemma curve_lim {M R : ℕ → ℕ} {t : ℝ} (large : Tendsto M atTop atTop) (hr : Tendsto (fun i ↦
    (R i : ℝ) / root (M i)) atTop (𝓝 t)) {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun i ↦
    curve (M i) (R i) u) atTop (𝓝 (u * Real.exp (-(t * u + u ^ 2 / 2)))) := by
  let j (i) := grid (root (M i)) u
  let s (i) := root (M i)
  have inf : Tendsto (fun i ↦ (M i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp large
  have si := Real.tendsto_sqrt_atTop.comp inf
  have iv := tendsto_inv_atTop_zero.comp si
  have sh (a : ℝ) : Tendsto (fun i ↦ ((j i : ℝ) + a) / s i) atTop (𝓝 u) := by
    have z := (grid_lim large hu).add (iv.const_mul a)
    rw [mul_zero, add_zero] at z
    apply z.congr'
    filter_upwards with i
    change _ / s i + a * (s i)⁻¹ = _
    ring
  have one := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp inf)
  rw [sub_zero] at one
  have pre := (sh 2).div one one_ne_zero
  rw [div_one] at pre
  have d : Tendsto (fun i ↦ ((j i + 1 : ℕ) : ℝ) / s i) atTop (𝓝 u) := by
    simpa only [Nat.cast_succ] using sh 1
  have z := pre.mul (window large hr d)
  apply z.congr'
  filter_upwards [large.eventually_ge_atTop 2] with i hi
  have pos : 0 < s i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have sq : s i ^ 2 = (M i : ℝ) := root_sq _
  have n2 : (2 : ℝ) ≤ M i := by
    exact_mod_cast hi
  change (((j i : ℝ) + 2) / s i / (1 - (M i : ℝ)⁻¹)) * q _ _ _ = s i * (((j i : ℝ) + 2) /
      ((M i : ℝ) - 1) * q (M i) (R i) (j i + 1))
  rw [← mul_assoc]
  congr 1
  have nz : (M i : ℝ) - 1 ≠ 0 := by
    linarith
  field_simp [nz]
  ring_nf
  rw [sq]

-- A Gaussian-integrable bound on the whole half-line controls the Riemann-sum tail.
private lemma curve_bd {n} (hn : 2 ≤ n) (r : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖curve n r u‖≤(2 * u + 4) * (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
  let s := root n
  let j := grid s u
  have sq : s ^ 2 = (n : ℝ) := root_sq n
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have sp : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have s1 : 1 ≤ s := by
    nlinarith [sq_nonneg (s - 1)]
  have fl : (j : ℝ) ≤ s * u := Nat.floor_le (mul_nonneg sp.le hu)
  have hi : s * u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have a : s * ((j : ℝ) + 2) / ((n : ℝ) - 1) ≤ 2 * u + 4 := by
    apply (div_le_iff₀ (by linarith)).mpr
    have m := mul_le_mul_of_nonneg_left fl sp.le
    have b := mul_nonneg (sub_nonneg.mpr s1) sp.le
    have c := mul_nonneg (show (0 : ℝ) ≤ n - 2 by linarith) hu
    nlinarith only [sq, m, b, c, np, congrArg (fun x : ℝ ↦ x * u) sq]
  have b := exp_bound (n := n) (r := r) (d := j + 1) (by omega)
  have hsq : u ^ 2 * s ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq₀ (mul_nonneg hu sp.le) (by positivity) |>.mpr (by linarith)
  have e : q n r (j + 1) ≤ Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    rw [← Real.exp_add]
    apply b.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    rw [add_sub_cancel_right]
    have hz : 0 < (2 * (n : ℝ)) := by
      positivity
    rw [← neg_div, div_le_iff₀ hz]
    have v := sq_nonneg (j : ℝ)
    rw [sq] at hsq
    nlinarith only [hsq, v, np]
  have qp : 0 ≤ q n r (j + 1) := by
    unfold q
    positivity
  change ‖s * (((j : ℝ) + 2) / ((n : ℝ) - 1) * q n r (j + 1))‖≤_
  have np1 : 0 ≤ (n : ℝ) - 1 := by
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg sp.le (mul_nonneg (div_nonneg
    (by positivity) np1) qp)), ← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul a e qp (by positivity)

private lemma window_law {M R : ℕ → ℕ} {t : ℝ} (large : Tendsto M atTop atTop) (hr : Tendsto
    (fun i ↦ (R i : ℝ) / root (M i)) atTop (𝓝 t)) (x y : (i : ℕ) → V (M i)) (ne :
    ∀ i, x i ≠ y i) : Tendsto (fun i ↦ survive (x i) (y i) (R i)) atTop (𝓝 (∫ u in Set.Ici (0 : ℝ),
    u * Real.exp (-(t * u + u ^ 2 / 2)))) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let g (u : ℝ) := Real.exp (-(1 / 4 : ℝ) * u ^ 2)
  have bound : Integrable (fun u : ℝ ↦ (2 * u + 4) * (Real.exp 1 * g u)) μ := by
    have h := ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 *
        Real.exp 1)).add ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 *
        Real.exp 1))
    apply h.integrableOn.congr (Eventually.of_forall (fun u ↦ ?_))
    unfold g
    dsimp
    ring
  have lim : Tendsto (fun i ↦ ∫ u, curve (M i) (R i) u ∂μ) atTop (𝓝 (∫ u in Set.Ici (0 : ℝ), u *
      Real.exp (-(t * u + u ^ 2 / 2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun u ↦ (2 * u + 4) *
        (Real.exp 1 * g u)) _ _ bound _
    · apply Eventually.of_forall
      intro i
      apply Measurable.aestronglyMeasurable
      apply (measurable_of_countable (fun j : ℕ ↦ root (M i) * kernel (M i) (R i) j)).comp
      exact Nat.measurable_floor.comp (measurable_const.mul measurable_id)
    · filter_upwards [large.eventually_ge_atTop 2] with i hi
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with u hu
      exact curve_bd hi _ hu
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with u hu
      exact curve_lim large hr hu
  apply lim.congr'
  filter_upwards [large.eventually_ge_atTop 2] with i hi
  exact (area hi (R i) (ne i)).symm

/-- **Forest completion count.** If the specified unrooted forest has $b$ components,
then $n$ times its number of Cayley tree completions is $n^{b-1}$ times the product
of its component sizes. This form includes a completed tree without negative powers.

Source: derived for the Frieze–Karoński (authors' version of 1 September 2025)
[§16.1 model](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem completion_count {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic) :
    (Nat.card {T : Tree n // G ≤ T.val} : ℝ) * n =
      (n : ℝ) ^ ((blocks G).card - 1) * ∏ A ∈ blocks G, (A.card : ℝ) := ext_law hn acy

/-- **A specified partition after a fixed number of reveals.** The surjection $c$
labels the nonempty blocks. After $n-b$ edges have appeared, the probability of that
partition is the product of the rooted Cayley counts divided by the normalization.

Source: derived here from the [§16.1 uniform tree model](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified) of Frieze–Karoński (authors' version of 1 September 2025). -/
public theorem partition_law {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (hn : 2 ≤ n)
    (c : Fin n → I) (onto : Surjective c) :
    let b := Fintype.card I
    probability (fun h : History n ↦ ∀ x y, (forest h (n - b)).Reachable x y ↔ c x = c y) =
      (∏ i : I, let a := Fintype.card {x : Fin n // c x = i}; (a : ℝ) ^ (a - 1)) /
        (((n - 1).choose (b - 1) : ℝ) * (n : ℝ) ^ (n - b)) := pi_mass hn c onto

/-- **Endpoint mass conditional on the full reveal history.** For two labels in
distinct blocks, the chance that their edge comes next is proportional to the sum
of the reciprocal block sizes. This conditions on the specified order, not just its length.

Source: derived here for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem next_edge {n} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic)
    {l : List (Sym2 (Fin n))} (hl : l ∈ orders (edges G)) {x y} (sep : ¬ G.Reachable x y) :
    probability (fun h : History n ↦ l ++ [s(x, y)] <+: order h) /
        probability (fun h : History n ↦ l <+: order h) =
      (1 / (block G x).card + 1 / (block G y).card) / ((n : ℝ) * ((blocks G).card - 1 : ℝ)) :=
  endpoint hn acy hl sep

/-- **Additive merger kernel.** Conditional on any particular revealed forest history,
two specified distinct components merge next with probability $(a+c)/(n(b-1))$.
Here $a,c$ are their sizes and $b$ is the number of current components. Consequently
the partition transition does not depend on the internal edges or their order.

Source: derived here for the Frieze–Karoński (authors' version of 1 September 2025)
[§16.1 model](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem next_merger {n} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic)
    {l : List (Sym2 (Fin n))} (hl : l ∈ orders (edges G)) {A B : Finset (Fin n)}
    (a : A ∈ blocks G) (b : B ∈ blocks G) (diff : A ≠ B) :
    probability (fun h : History n ↦ ∃ x ∈ A, ∃ y ∈ B, l ++ [s(x, y)] <+: order h) /
        probability (fun h : History n ↦ l <+: order h) =
      ((A.card : ℝ) + B.card) / ((n : ℝ) * ((blocks G).card - 1 : ℝ)) :=
  pair_pref hn acy hl a b diff

/-- **Uniform endpoints given the merger.** Once the next pair of blocks is fixed,
all choices of one attachment label in each block are equally likely.

Source: derived here for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem merger_endpoints {n} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic)
    {l : List (Sym2 (Fin n))} (hl : l ∈ orders (edges G)) {A B : Finset (Fin n)}
    (a : A ∈ blocks G) (b : B ∈ blocks G) (diff : A ≠ B) {x y} (hx : x ∈ A) (hy : y ∈ B) :
    probability (fun h : History n ↦ l ++ [s(x, y)] <+: order h) /
        probability (fun h : History n ↦ ∃ i ∈ A, ∃ j ∈ B, l ++ [s(i, j)] <+: order h) =
      1 / ((A.card : ℝ) * B.card) := by
  have ax := (in_own a x).mp hx
  have by' := (in_own b y).mp hy
  have no : ¬ G.Reachable x y := fun r ↦ diff (ax.symm.trans (((same ..).mpr r).trans by'))
  have z := next_edge hn acy hl no
  rw [ax, by'] at z
  have w := next_merger hn acy hl a b diff
  have pos := pref_pos hn acy hl
  change 0 < probability (fun h : History n ↦ l <+: order h) at pos
  have bp : (1 : ℝ) < (blocks G).card := by
    have h := card_le_card (insert_subset a (singleton_subset_iff.mpr b) : {A, B} ⊆ blocks G)
    rw [card_pair diff] at h
    exact_mod_cast (show 1 < (blocks G).card by omega)
  have ap : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_block a))
  have cp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_block b))
  rw [← div_div_div_cancel_right₀ pos.ne', z, w]
  field_simp
  ring

/-- **Joint distance and nonseparation law.** With $k$ edges revealed and $d>0$, the
joint mass of tree distance $d$ and connection by that time is
$(d+1)(k)_d/((n-1)n^d)$. Set $k=n-1-r$ to read the same event after $r$ deletions.

Source: derived here from the [§16.1 labeled-tree model](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified) of Frieze–Karoński (authors' version of 1 September 2025). -/
public theorem distance_and_connection {n} (hn : 2 ≤ n) {x y : Fin n} (ne : x ≠ y)
    {k} (fit : k ≤ n - 1) {d : ℕ} (pos : 0 < d) :
    probability (fun h : History n ↦ (tree h).val.dist x y = d ∧ (forest h k).Reachable x y) =
      (d + 1 : ℝ) / (n - 1 : ℝ) * k.descFactorial d / (n : ℝ) ^ d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simpa only [joint, Nat.cast_succ, add_assoc, one_add_one_eq_two] using joint_law hn ne fit j

/-- **First separating cut window.** For two distinct marked labels, delete the
last $r$ edges in reverse reveal order. If $r/\sqrt n$ tends to $t$, the chance the
labels are still connected tends to the Rayleigh Laplace transform at $t$. No
continuum-tree convergence is assumed.

Source: the window is derived here for the Frieze–Karoński (authors' version of 1 September 2025)
[§16.1 uniform tree](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem separation_window {M R : ℕ → ℕ} {t : ℝ} (large : Tendsto M atTop atTop)
    (hr : Tendsto (fun i ↦ (R i : ℝ) / Real.sqrt (M i)) atTop (𝓝 t))
    (x y : (i : ℕ) → Fin (M i)) (ne : ∀ i, x i ≠ y i) :
    Tendsto (fun i ↦ probability (fun h : History (M i) ↦
      (forest h (M i - 1 - R i)).Reachable (x i) (y i))) atTop
      (𝓝 (∫ u in Set.Ici (0 : ℝ), u * Real.exp (-(t * u + u ^ 2 / 2)))) :=
  window_law large hr x y ne

/-- **Positive probability of the conditioning history.** Any ordering of the edges
of a forest on these labels can actually occur as the initial segment of a uniform
ordered tree. Thus the conditional merger probabilities do not divide by zero.

Source: derived here for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem prefix_positive {n} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic)
    {l : List (Sym2 (Fin n))} (hl : l ∈ orders (edges G)) :
    0 < probability (fun h : History n ↦ l <+: order h) := pref_pos hn acy hl

/-- **What the prefix reveals.** On a history starting with this list, the actual
prefix forest is precisely the graph with these edges.

Source: derived here from the [§16.1 model](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified) of Frieze–Karoński (authors' version of 1 September 2025). -/
public theorem prefix_forest {n} {G : SimpleGraph (Fin n)} {l : List (Sym2 (Fin n))}
    (hl : l ∈ orders (edges G)) (h : History n) (hp : l <+: order h) : forest h l.length = G := by
  have eq : edges (forest h l.length) = edges G := by
    rw [forest_edges]
    obtain ⟨q, hq⟩ := hp
    rw [← hq, List.take_left]
    exact ((mem_orders ..).mp hl).2
  exact le_antisymm (edges_mono.mp eq.le) (edges_mono.mp eq.ge)

/-- **The actual next partition.** After the specified crossing edge is revealed,
the two endpoint blocks are replaced by their union and every other block is unchanged.

Source: derived here for the [§16.1 tree](https://www.math.cmu.edu/~af1p/Book.pdf)
(not read; unverified) of Frieze–Karoński (authors' version of 1 September 2025). -/
public theorem reveal_merges {n} {G : SimpleGraph (Fin n)} {l : List (Sym2 (Fin n))}
    (hl : l ∈ orders (edges G)) {x y} (sep : ¬ G.Reachable x y) (h : History n)
    (hp : l ++ [s(x, y)] <+: order h) :
    blocks (forest h (l.length + 1)) = insert (block G x ∪ block G y)
      (((blocks G).erase (block G x)).erase (block G y)) := by
  have z := prefix_forest (extend_order sep hl) h hp
  rw [List.length_append, List.length_singleton] at z
  rw [z]; exact merged G x y

/-- **A given forest at its reveal time.** The chance is its completion fraction
among all labeled trees divided by the number of edge subsets of that size in each tree.

Source: derived here for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem specified_forest {n} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (acy : G.IsAcyclic) :
    probability (fun h : History n ↦ forest h (edges G).card = G) =
      (Nat.card {T : Tree n // G ≤ T.val} : ℝ) / (n : ℝ) ^ (n - 2) /
        ((n - 1).choose (edges G).card : ℝ) := by
  simpa only [count, total hn, Nat.cast_pow] using forest_eq hn acy

/-- **Finite survival after deletions.** Sum the joint distance masses to get the
chance of no separating cut among the last $r$ revealed edges. If $r=n-1$ the sum is zero.

Source: derived here for Frieze–Karoński (authors' version of 1 September 2025)
[§16.1](https://www.math.cmu.edu/~af1p/Book.pdf) (not read; unverified). -/
public theorem unseparated {n} (hn : 2 ≤ n) (r : ℕ) {x y : Fin n} (ne : x ≠ y) :
    probability (fun h : History n ↦ (forest h (n - 1 - r)).Reachable x y) =
      ∑ j ∈ range n, (j + 2 : ℝ) / (n - 1 : ℝ) *
        ((n - 1 - r).descFactorial (j + 1) / (n : ℝ) ^ (j + 1)) := survival_eq hn r ne

end MathlibExt.Probability.CayleyTreeAdditiveMergers
