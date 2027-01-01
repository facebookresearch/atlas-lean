/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last positive-degree twin transpositions

Two vertices can be interchanged while all other labels stay fixed exactly when their
adjacencies agree outside the pair. We count unordered pairs of **positive-degree**
vertices with this property. Two isolated vertices do not qualify. No conclusion about
the full automorphism group is intended.

For two fixed labels, each exterior bit pair agrees with probability
$s=(1-p)^2+p^2$. Subtract the event that all edges meeting either label are absent.
This gives the exact mean of the swap count. In the upper window
$2np-\log n-2\log\log n\to c$, the surviving swaps are between two pendant leaves
of the same center. No center then has three leaves, with probability tending to one.

To prove the Poisson law we mark $k$ distinct centers. Assign two leaves to each:
the leaves must be distinct and cannot themselves be marked centers. An extra leaf at
one center bounds the overcount. These counts bound the binomial moments without any
independence assumption on overlapping pairs. At the window the extra-leaf term
vanishes, and the moments tend to those of a Poisson law of mean $e^{-c}/8$.
A finite alternating sieve gives its atoms. Comparing the expected swap and center
counts transfers the law to the actual transpositions.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §1.1, p. 10, for
the independent-edge model, and §3.1, proof of Theorem 3.1(ii), p. 59, for the
binomial-moment method only. The twin characterization, finite enumerations, window
and limiting law are derived here.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology unitInterval SimpleGraph
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Combinatorics.NonisolatedTwinTranspositions
variable {n : ℕ}

private abbrev Ω (n : ℕ) := Pair n → Bool

private abbrev μ (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private abbrev Q (p : I) := 1 - (p : ℝ)

private def edge (x y : Fin n) (h : x ≠ y) : Pair n := ⟨{x, y}, card_pair h⟩

private lemma adj (w : Ω n) {x y : Fin n} (h : x ≠ y) :
    (pairGraph w).Adj x y ↔ w (edge x y h) = true := ⟨fun ⟨_, on⟩ ↦ on, fun on ↦ ⟨h, on⟩⟩

private def agrees (G : SimpleGraph (Fin n)) (x y : Fin n) :=
    ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)

/-- **Swapping two labels preserves adjacency exactly when their external rows agree.**
The edge between the swapped vertices may be present or absent.

Source: derived here for the graph model of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem swap_iff (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (∀ u v, G.Adj ((Equiv.swap x y) u) ((Equiv.swap x y) v) ↔ G.Adj u v) ↔
    ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z) := by
  constructor
  · intro f z zx zy
    simpa [Equiv.swap_apply_of_ne_of_ne zx zy] using (f x z).symm
  · intro f u v
    by_cases a : u = x <;> by_cases b : u = y <;> by_cases c : v = x <;> by_cases d :
        v = y <;> simp_all [Equiv.swap_apply_def, G.adj_comm]

/-- **Positive-degree swappable pairs.** Both labels must have a neighbor.
Pairs of isolated vertices are not counted. The definition concerns individual
transpositions fixing every other label, not arbitrary graph automorphisms.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def swaps (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Pair n) :=
  univ.filter fun e ↦
    (∀ x ∈ e.val, ∃ z, G.Adj x z) ∧
    (∀ x ∈ e.val, ∀ y ∈ e.val, ∀ z ∉ e.val, G.Adj x z ↔ G.Adj y z)

private lemma mem_swap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {x y : Fin n} (h : x ≠ y) :
    edge x y h ∈ swaps G ↔ ((∃ z, G.Adj x z) ∧ (∃ z, G.Adj y z)) ∧ agrees G x y := by
  simp only [swaps, edge, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, agrees]
  constructor
  · rintro ⟨p, a⟩
    exact ⟨⟨p _ (Or.inl rfl), p _ (Or.inr rfl)⟩, fun z zx zy ↦
        a _ (Or.inl rfl) _ (Or.inr rfl) z (not_or.mpr ⟨zx, zy⟩)⟩
  · rintro ⟨⟨l, r⟩, a⟩
    constructor
    · intro v hv
      rcases hv with rfl | rfl
      · exact l
      · exact r
    · intro u hu v hv z hz
      have ⟨zx, zy⟩ := not_or.mp hz
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact Iff.rfl | exact a z zx zy | exact (a z zx zy).symm

/-- **Eligibility as a genuine graph automorphism.** The specific swap of these
two labels, fixing every other label, must underlie a graph isomorphism from
$G$ to itself. Both labels must have positive degree.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem swaps_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) (h : x ≠ y) :
    (⟨{x, y}, card_pair h⟩ : Pair n) ∈ swaps G ↔ ((∃ z, G.Adj x z) ∧ (∃ z, G.Adj y z)) ∧
      ∃ f : G ≃g G, f.toEquiv = Equiv.swap x y := by
  rw [show (⟨{x, y}, card_pair h⟩ : Pair n) = edge x y h from rfl, mem_swap, and_congr_right_iff]
  intro _
  constructor
  · intro t
    exact ⟨{toEquiv := Equiv.swap x y, map_rel_iff':=(swap_iff G x y).mpr t _ _}, rfl⟩
  · rintro ⟨f, eq⟩
    apply (swap_iff G x y).mp
    intro u v
    rw [← eq]
    exact f.map_rel_iff

private def Leaf (G : SimpleGraph (Fin n)) (v x : Fin n) := G.Adj x v ∧ ∀ y, G.Adj x y → y = v

/-- **Leaves of a named center.** A counted vertex is adjacent to the center
and has no other neighbor.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def leaves (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :=
  univ.filter fun x ↦ G.Adj x v ∧ ∀ y, G.Adj x y → y = v

private lemma mem_leaf (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x v : Fin n) :
    x ∈ leaves G v ↔ Leaf G v x := by
  simp [leaves, Leaf]

private lemma leaf_unique {G : SimpleGraph (Fin n)} {a b x} (u : Leaf G a x) (v : Leaf G b x) :
    a = b := (u.2 b v.1).symm

/-- **Centers supporting a leaf swap.** A center is counted once even if it has
three or more pendant neighbors.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def centers (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  univ.filter (fun v ↦ 2 ≤ (leaves G v).card)

/-- **Number of pendant pairs.** At each center choose two leaves without
ordering them. Pairs from different centers cannot coincide.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def cherries (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  ∑ v, (leaves G v).card.choose 2

private lemma leaf_pair_swap {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a b v} (ne : a ≠ b)
    (l : Leaf G v a) (r : Leaf G v b) : edge a b ne ∈ swaps G := by
  apply (mem_swap G ne).mpr
  exact ⟨⟨⟨v, l.1⟩, ⟨v, r.1⟩⟩, fun z _ _ ↦ ⟨fun h ↦ l.2 z h ▸ r.1, fun h ↦ r.2 z h ▸ l.1⟩⟩

/-- **Unordered pairs of pendant siblings.** Take the union of the two-leaf
choices at each center; the same pair cannot have two different centers.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def pendantPairs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  univ.biUnion (fun v ↦ pairsIn (leaves G v))

/-- **Pendant pairs give positive-degree transpositions.** Their centers are
unique, so summing the pair counts over centers counts each exactly once.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem pendant_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (pendantPairs G).card = cherries G ∧ pendantPairs G ⊆ swaps G := by
  classical
  let L (v : Fin n) := pairsIn (leaves G v)
  have sub (v) : L v ⊆ swaps G := by
    intro e he
    have s := (mem_filter.mp he).2
    obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp e.2
    have leaf (x) (h : x ∈ e.val) := (mem_leaf G x v).mp (s h)
    have on := leaf_pair_swap ne (leaf a (eq ▸ (by simp : a ∈ ({a, b} : Finset _)))) (leaf b (eq ▸
        (by simp : b ∈ ({a, b} : Finset _))))
    exact (show edge a b ne = e from Subtype.ext eq.symm) ▸ on
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint L := by
    intro a _ b _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro i ha hb
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < i.val.card by rw [i.2]; omega)
    exact ne (leaf_unique ((mem_leaf G x a).mp ((mem_filter.mp ha).2 hx)) ((mem_leaf G x b).mp
        ((mem_filter.mp hb).2 hx)))
  have num : (univ.biUnion L).card = cherries G := by
    rw [card_biUnion dis]
    simp [L, cherries, card_pairsIn]
  exact ⟨num, fun _ hi ↦ by obtain ⟨v, _, h⟩ := mem_biUnion.mp hi; exact sub v h⟩

private lemma chain_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (centers G).card ≤ cherries G ∧ cherries G ≤ (swaps G).card := by
  constructor
  · unfold centers cherries
    rw [card_filter]
    apply sum_le_sum
    intro v _
    split_ifs with h
    · exact Nat.choose_pos h
    · exact Nat.zero_le _
  · rw [←(pendant_spec G).1]
    exact card_le_card (pendant_spec G).2

private lemma rect (p : I) (A B : Finset (Pair n)) (d : Disjoint A B) :
    (μ n p).real (containsEvent A ∩ avoidEvent B) = (p : ℝ) ^ A.card * Q p ^ B.card := by
  let cell (i : Pair n) : Set Bool := if i ∈ A then {true} else if i ∈ B then {false} else Set.univ
  have eq : containsEvent A ∩ avoidEvent B = Set.univ.pi cell := by
    ext w
    change ((∀ i ∈ A, w i = true) ∧ (∀ i ∈ B, w i = false)) ↔ _
    rw [Set.mem_univ_pi]
    constructor
    · rintro ⟨a, b⟩ i
      dsimp [cell]
      split_ifs with h j
      · exact a i h
      · exact b i j
      · exact Set.mem_univ _
    · intro h
      constructor
      · intro i hi
        simpa [cell, hi] using h i
      · intro i hi
        simpa [cell, hi, show i ∉ A from fun h ↦ Finset.disjoint_left.mp d h hi] using h i
  unfold μ
  rw [eq, measureReal_def, randomSubsetLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have one (i : Pair n) : (bernoulliMeasure true false p (cell i)).toReal =
      (if i ∈ A then (p : ℝ) else 1) * (if i ∈ B then Q p else 1) := by
    change (bernoulliMeasure true false p).real _ = _
    by_cases a : i ∈ A
    · have b : i ∉ B := Finset.disjoint_left.mp d a
      dsimp only [cell]
      rw [ite_eq_left a, bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton _) rfl (by simp)]
      simp [a, b]
    · by_cases b : i ∈ B
      · dsimp only [cell]
        rw [ite_eq_right a, ite_eq_left b,
          bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
        simp [a, b]
      · simp [cell, a, b]
  simp only [one, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

private def touch (S : Finset (Fin n)) := (pairsIn Sᶜ)ᶜ

private lemma touched {S : Finset (Fin n)} {i : Pair n} : i ∈ touch S ↔ ∃ x ∈ S, x ∈ i.val := by
  simp [touch, pairsIn, Finset.subset_iff, not_forall]
  aesop

private lemma touch_card (S : Finset (Fin n)) :
    (touch S).card = n.choose 2 - (n - S.card).choose 2 := by
  simp [touch, card_compl, card_pairsIn, Fintype.card_finset_len]

private def cost (n m : ℕ) := n.choose 2 - (n - m).choose 2 - m

private def W (n m : ℕ) (p : I) := (p : ℝ) ^ m * Q p ^ (cost n m)

private lemma forced {J : Type*} [Fintype J] (g : J ↪ Fin n) (c : J → Fin n) (apart : ∀ i j,
    g i ≠ c j) (p : I) :
    (μ n p).real {w | ∀ j, Leaf (pairGraph w) (c j) (g j)} = W n (Fintype.card J) p := by
  let S := univ.image g
  let e (j : J) := edge (g j) (c j) (apart j j)
  let A := univ.image e
  let B := touch S \ A
  have hit (j : J) : g j ∈ S := mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have seen (j : J) : e j ∈ A := mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have ei {j k : J} {y : Fin n} {ne : g j ≠ y} (eq : edge (g j) y ne = e k) : j = k ∧ y = c k := by
    have a : g j ∈ (e k).val := eq ▸ mem_insert_self ..
    change g j ∈ ({g k, c k} : Finset _) at a
    obtain a | b := mem_insert.mp a
    · have jk := g.injective a
      subst k
      have b : y ∈ (e j).val := eq ▸ (by simp [edge] : y ∈ (edge (g j) y ne).val)
      rcases mem_insert.mp b with v | v
      · exact (ne v.symm).elim
      · exact ⟨rfl, mem_singleton.mp v⟩
    · exact (apart j k (mem_singleton.mp b)).elim
  have inj : Function.Injective e := fun j k eq ↦ (ei (j := j) (k := k) (y := c j) eq).1
  have sub : A ⊆ touch S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact touched.mpr ⟨g j, hit j, mem_insert_self ..⟩
  have event : {w : Ω n | ∀ j, Leaf (pairGraph w) (c j) (g j)} =
      containsEvent A ∩ avoidEvent B := by
    ext w
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨j, _, rfl⟩ := mem_image.mp hi
        exact (adj _ _).mp (h j).1
      · intro i hi
        obtain ⟨t, no⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨x, hx, xi⟩ := touched.mp t
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp i.2
        rw [eq, mem_insert, mem_singleton] at xi
        have absent (y : Fin n) (ne : g j ≠ y) (v : edge (g j) y ne = i) : w i = false := by
          by_contra b
          have on := (adj w ne).mpr (show w (edge (g j) y ne) = true from
              by rw [v]; exact Bool.eq_true_of_not_eq_false b)
          have ey := (h j).2 y on
          subst y
          exact no (v ▸ seen j)
        rcases xi with e | e
        · subst a
          exact absent b ne (Subtype.ext eq.symm)
        · subst b
          exact absent a ne.symm (Subtype.ext (by rw [eq]; exact pair_comm ..))
    · rintro ⟨on, off⟩ j
      refine ⟨(adj w _).mpr (on _ (seen j)), ?_⟩
      intro y hy
      let i := edge (g j) y hy.ne
      have m : i ∈ A := by
        by_contra no
        have t : i ∈ touch S := touched.mpr ⟨g j, hit j, mem_insert_self ..⟩
        have z := off i (Finset.mem_sdiff.mpr ⟨t, no⟩)
        exact Bool.noConfusion (z.symm.trans ((adj w hy.ne).mp hy))
      obtain ⟨k, _, eq⟩ := mem_image.mp m
      have d := ei eq.symm
      exact d.2.trans (congrArg c d.1.symm)
  have ca : A.card = Fintype.card J := by
    simp [A, card_image_of_injective _ inj]
  have cs : S.card = Fintype.card J := by
    simp [S, card_image_of_injective _ g.injective]
  rw [event, rect p A B (by rw [Finset.disjoint_left]; exact fun _ ha hb ↦
    (Finset.mem_sdiff.mp hb).2 ha), show B.card = (touch S).card - A.card from
    card_sdiff_of_subset sub, touch_card, cs, ca]
  rfl

private abbrev Slots {S : Finset (Fin n)} (d : S → ℕ) := (i : S) × Fin (d i)

open scoped Classical in
private def codes (S : Finset (Fin n)) (d : S → ℕ) (G : SimpleGraph (Fin n)) :=
  (univ : Finset (Slots d ↪ ↥(Sᶜ))).filter fun g ↦ ∀ j, Leaf G j.1.val (g j).val

open scoped Classical in
private lemma codes_count (S : Finset (Fin n)) (d : S → ℕ) (hd : ∀ i, 2 ≤
    d i) (G : SimpleGraph (Fin n)) :
    (codes S d G).card = ∏ i : S, (leaves G i.val).card.descFactorial (d i) := by
  let F := (i : S) → Fin (d i) ↪ ↥(leaves G i.val)
  -- Restrict the global assignment to each fiber. In the reverse direction, a
  -- vertex cannot serve two centers, and a center with two leaves is not itself a leaf.
  let map (g : ↥(codes S d G)) : F := fun i ↦
    ⟨fun a ↦ ⟨(g.val ⟨i, a⟩).val, (mem_leaf ..).mpr ((mem_filter.mp g.property).2 ⟨i, a⟩)⟩,
      fun a b h ↦ by
        have eq : g.val ⟨i, a⟩ = g.val ⟨i, b⟩ :=
          Subtype.ext (congrArg (fun z : ↥(leaves G i.val) ↦ z.val) h)
        simpa using g.val.injective eq⟩
  have inj : Function.Injective map := by
    intro a b eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    apply Subtype.ext
    obtain ⟨i, k⟩ := j
    exact congrArg (fun z : ↥(leaves G i.val) ↦ z.val) (congrArg (fun f : F ↦ f i k) eq)
  have surj : Function.Surjective map := by
    intro f
    let x (j : Slots d) : Fin n := (f j.1 j.2).val
    have leaf (j : Slots d) : Leaf G j.1.val (x j) := (mem_leaf ..).mp (f j.1 j.2).property
    have out (j : Slots d) : x j ∉ S := by
      intro h
      let i : S := ⟨x j, h⟩
      let a : Fin (d i) := ⟨0, by have := hd i; omega⟩
      let b : Fin (d i) := ⟨1, by have := hd i; omega⟩
      have p (r : Fin (d i)) : (f i r).val = j.1.val := (leaf j).2 _ (leaf ⟨i, r⟩).1.symm
      have e := (f i).injective (Subtype.ext ((p a).trans (p b).symm))
      exact (show a ≠ b from fun v ↦ Nat.zero_ne_one (congrArg Fin.val v)) e
    let g : Slots d ↪ ↥(Sᶜ) := ⟨fun j ↦ ⟨x j, mem_compl.mpr (out j)⟩, by
      rintro ⟨i, a⟩ ⟨k, b⟩ h
      have e : x ⟨i, a⟩ = x ⟨k, b⟩ := congrArg Subtype.val h
      have h1 := leaf ⟨i, a⟩
      rw [e] at h1
      have ik : i = k := Subtype.ext (leaf_unique h1 (leaf ⟨k, b⟩))
      subst k
      have ab : a = b := (f i).injective (Subtype.ext e)
      subst b
      rfl⟩
    refine ⟨⟨g, mem_filter.mpr ⟨mem_univ _, leaf⟩⟩, ?_⟩
    rfl
  have e := Fintype.card_congr (Equiv.ofBijective map ⟨inj, surj⟩)
  rw [Fintype.card_coe] at e
  rw [e]
  unfold F
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  simp [Fintype.card_embedding_eq]

private def mass (n k m : ℕ) (p : I) := ((n - k).descFactorial m : ℝ) * W n m p

open scoped Classical in
private lemma average_codes (p : I) (S : Finset (Fin n)) (d : S → ℕ) (hd : ∀ i, 2 ≤ d i) :
    (∫ w, ∏ i : S, ((leaves (pairGraph w) i.val).card.descFactorial (d i) : ℝ) ∂μ n p) =
        mass n S.card (∑ i, d i) p := by
  let X := Slots d ↪ ↥(Sᶜ)
  let good (g : X) := {w : Ω n | ∀ j, Leaf (pairGraph w) j.1.val (g j).val}
  have c (w : Ω n) : (∏ i : S, ((leaves (pairGraph w) i.val).card.descFactorial (d i) : ℝ)) = ∑ g :
      X, (good g).indicator 1 w := by
    rw [← Nat.cast_prod, ← codes_count _ _ hd]
    simp only [good, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, sum_boole]
    rfl
  simp_rw [c, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_indicator_one (Set.toFinite _).measurableSet]
  have slots : Fintype.card (Slots d) = ∑ i, d i := by
    simp [Slots, Fintype.card_sigma]
  have val (g : X) : (μ n p).real (good g) = W n (∑ i, d i) p := by
    let v : Slots d ↪ Fin n := g.trans (Function.Embedding.subtype _)
    have apart (i j : Slots d) : v i ≠ j.1.val :=
        fun e ↦ (mem_compl.mp (g i).property) (show v i ∈ S from e.symm ▸ j.1.property)
    exact (forced v (fun j ↦ j.1.val) apart p).trans (by rw [slots])
  simp only [val, sum_const, card_univ, nsmul_eq_mul]
  simp [mass, X, Fintype.card_embedding_eq, slots]

open scoped Classical in
private def degreeAt (S : Finset (Fin n)) (w : Ω n) (i : S) := (leaves (pairGraph w) i.val).card

private def marked (S : Finset (Fin n)) (i j : S) := if i = j then 3 else 2

private lemma factor (x : ℕ) : x.descFactorial 2 = 2 * x.choose 2 ∧ x.descFactorial 3 = 6 *
    x.choose 3 := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]; exact ⟨rfl, rfl⟩

private lemma pairs_le (x : ℕ) : x.choose 2 ≤ (if 2 ≤ x then 1 else 0) + 2 * x.choose 3 := by
  obtain _ | _ | _ | x := x <;> simp [Nat.choose_succ_succ]; omega

-- Charge each excess choice of a pair of leaves to a triple at one center.
private lemma mult_error {α : Type*} [DecidableEq α] (T : Finset α) (x : α → ℕ) :
    (∏ i ∈ T, (x i).choose 2) ≤ (if ∀ i ∈ T, 2 ≤ x i then 1 else 0) + ∑ i ∈ T, (2 * (x i).choose 3 *
        ∏ j ∈ T.erase i, (x j).choose 2) := by
  classical
  by_cases all : ∀ i ∈ T, 2 ≤ x i
  · rw [ite_eq_left all]
    induction T using Finset.induction_on with
    | empty =>
      simp
    | @insert a T ha ih =>
      have a2 := all a (mem_insert_self ..)
      have t2 := fun i (h : i ∈ T) ↦ all i (mem_insert_of_mem h)
      have z := ih t2
      let A := (x a).choose 2
      let P := ∏ j ∈ T, (x j).choose 2
      let E := ∑ i ∈ T, 2 * (x i).choose 3 * ∏ j ∈ T.erase i, (x j).choose 2
      have a1 := Nat.choose_pos a2
      have t1 : 1 ≤ P := Finset.one_le_prod (fun i hi ↦ Nat.choose_pos (t2 i hi))
      have a3 := pairs_le (x a)
      rw [ite_eq_left a2] at a3
      have re (i : α) (hi : i ∈ T) : 2 * (x i).choose 3 * (∏ j ∈ (insert a T).erase i,
          (x j).choose 2) = A * (2 * (x i).choose 3 * ∏ j ∈ T.erase i, (x j).choose 2) := by
        have ne : i ≠ a := fun eq ↦ ha (eq ▸ hi)
        rw [erase_insert_of_ne ne.symm, prod_insert (fun m ↦ ha (mem_erase.mp m).2)]
        ring
      rw [prod_insert ha, sum_insert ha, erase_insert ha, sum_congr rfl re, ← mul_sum]
      change A * P ≤ 1 + (2 * (x a).choose 3 * P + A * E)
      change P ≤ 1 + E at z
      have e1 : (A - 1) * P ≤ 2 * (x a).choose 3 * P := Nat.mul_le_mul_right _ (by dsimp [A]; omega)
      have e2 : E ≤ A * E := Nat.le_mul_of_pos_left _ a1
      calc
        A * P = (A - 1) * P + P := by
          rw [← Nat.succ_mul]
          congr 1
          omega
           _ ≤ _ := by
             omega
  · push Not at all
    obtain ⟨i, hi, no⟩ := all
    rw [Finset.prod_eq_zero hi (Nat.choose_eq_zero_of_lt no)]
    exact Nat.zero_le _

private def mainM (n k : ℕ) (p : I) := (n.choose k : ℝ) * mass n k (2 * k) p / (2 : ℝ) ^ k

private def extraM (n k : ℕ) (p : I) := (n.choose k : ℝ) * k * mass n k (2 * k + 1) p / (2 : ℝ) ^ k

open scoped Classical in
private def moment (n k : ℕ) (p : I) := ∫ w, ((centers (pairGraph w)).card.choose k : ℝ) ∂μ n p

open scoped Classical in
private lemma local_bounds (S : Finset (Fin n)) (p : I) :
    let k := S.card
    let Pr := (μ n p).real {w | S ⊆ centers (pairGraph w)}
    mass n k (2 * k) p - k * mass n k (2 * k + 1) p ≤ 2 ^ k * Pr ∧ 2 ^ k * Pr ≤ mass n k (2 *
        k) p := by
  classical
  let k := S.card
  let P (w : Ω n) := ∏ i : S, (degreeAt S w i).choose 2
  let T (w : Ω n) (i : S) := ∏ j : S, (degreeAt S w j).descFactorial (marked S i j)
  let D2 (w : Ω n) := ∏ i : S, (degreeAt S w i).descFactorial 2
  let ok (w : Ω n) : ℕ := if S ⊆ centers (pairGraph w) then 1 else 0
  have e2 (w) : D2 w = 2 ^ k * P w := by
    unfold D2 P
    simp_rw [(factor _).1]
    rw [prod_mul_distrib]
    simp [k]
  have cond (w) : S ⊆ centers (pairGraph w) ↔ ∀ i : S, 2 ≤ degreeAt S w i := by
    simp [Finset.subset_iff, centers, degreeAt]
  have upper (w) : ok w ≤ P w := by
    unfold ok
    split_ifs with h
    · exact one_le_prod (fun i _ ↦ Nat.choose_pos ((cond w).mp h i))
    · exact Nat.zero_le _
  have extra (w) (i : S) : 2 ^ k * (2 * (degreeAt S w i).choose 3 * ∏ j ∈ univ.erase i,
      (degreeAt S w j).choose 2) ≤ T w i := by
    unfold T
    rw [← prod_erase_mul _ _ (mem_univ i)]
    have e (j : S) (hj : j ∈ univ.erase i) : marked S i j = 2 :=
        ite_eq_right (Ne.symm (ne_of_mem_erase hj))
    rw [prod_congr rfl (fun j hj ↦ congrArg (degreeAt S w j).descFactorial (e j hj))]
    simp_rw [(factor _).1]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe,
      show marked S i i = 3 by simp [marked], (factor _).2]
    have pos : 1 ≤ k := card_pos.mpr ⟨i.val, i.property⟩
    change 2 ^ k * _ ≤ (2 ^ (k - 1) * _) * _
    nth_rw 1 [← Nat.sub_add_cancel pos, pow_succ]
    ring_nf
    omega
  have bd (w) : D2 w ≤ 2 ^ k * ok w + ∑ i : S, T w i := by
    have h := mult_error (univ : Finset S) (degreeAt S w)
    simp only [mem_univ, true_implies] at h
    simp only [← cond w] at h
    change P w ≤ ok w + _ at h
    have a := Nat.mul_le_mul_left (2 ^ k) h
    rw [Nat.mul_add, mul_sum] at a
    rw [e2]
    exact a.trans (Nat.add_le_add_left (sum_le_sum (fun i _ ↦ extra w i)) _)
  have d2 : (∫ w, (D2 w : ℝ) ∂μ n p) = mass n k (2 * k) p := by
    simp only [D2, Nat.cast_prod]
    have h := average_codes p S (fun _ ↦ 2) (fun _ ↦ le_rfl)
    simpa [degreeAt, k, mul_comm] using h
  have t (i : S) : (∫ w, (T w i : ℝ) ∂μ n p) = mass n k (2 * k + 1) p := by
    simp only [T, Nat.cast_prod]
    have h := average_codes p S (marked S i) (fun j ↦ by unfold marked; split_ifs <;> omega)
    have eq (j : S) : marked S i j = 2 + (if j = i then 1 else 0) := by
      by_cases v : j = i <;> simp [marked, v, Ne.symm]
    simp_rw [eq] at h ⊢
    simpa [degreeAt, k, sum_add_distrib, mul_comm] using h
  have io : (∫ w, (ok w : ℝ) ∂μ n p) = (μ n p).real {w | S ⊆ centers (pairGraph w)} := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    congr 1
    funext w
    simp [ok, Set.indicator_apply]
  have u := integral_mono (μ := μ n p) (f := fun w ↦ (2 : ℝ) ^ k * (ok w : ℝ)) (g := fun w ↦
      (D2 w : ℝ)) Integrable.of_finite Integrable.of_finite (fun w ↦
      by dsimp only; rw [e2]; exact_mod_cast Nat.mul_le_mul_left (2 ^ k) (upper w))
  rw [integral_const_mul, io, d2] at u
  have l := integral_mono (μ := μ n p) (f := fun w ↦ (D2 w : ℝ)) (g := fun w ↦ (2 : ℝ) ^ k *
      (ok w : ℝ) + ∑ i : S, (T w i : ℝ)) Integrable.of_finite Integrable.of_finite (fun w ↦
      by dsimp only; exact_mod_cast bd w)
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, io,
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), d2] at l
  simp only [t, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at l
  exact ⟨by change _ - (k : ℝ) * _ ≤ _; linarith only [l], u⟩

open scoped Classical in
private lemma moment_bounds (n k : ℕ) (p : I) :
    mainM n k p - extraM n k p ≤ moment n k p ∧ moment n k p ≤ mainM n k p := by
  classical
  let K := (univ : Finset (Fin n)).powersetCard k
  let Pr (S : Finset (Fin n)) := (μ n p).real {w | S ⊆ centers (pairGraph w)}
  have m : moment n k p = ∑ S ∈ K, Pr S := by
    have eq (w : Ω n) : ((centers (pairGraph w)).card.choose k : ℝ) = ∑ S ∈ K,
        ({w : Ω n | S ⊆ centers (pairGraph w)} : Set _).indicator 1 w := by
      have filt : K.filter (· ⊆ centers (pairGraph w)) =
          (centers (pairGraph w)).powersetCard k := by
        ext
        simp [K, and_comm]
      simp [Set.indicator_apply, filt]
    unfold moment
    simp_rw [eq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_indicator_one (Set.toFinite _).measurableSet]
    rfl
  have h (S) (hs : S ∈ K) : mass n k (2 * k) p - k * mass n k (2 * k + 1) p ≤ 2 ^ k * Pr S ∧ 2 ^ k *
      Pr S ≤ mass n k (2 * k) p := by
    have a := local_bounds S p
    dsimp only at a
    rw [(mem_powersetCard.mp hs).2] at a
    exact a
  have lo := sum_le_sum (s := K) (fun S hs ↦ (h S hs).1)
  have hi := sum_le_sum (s := K) (fun S hs ↦ (h S hs).2)
  simp only [← mul_sum, sum_const, nsmul_eq_mul, ← m] at lo hi
  have card : K.card = n.choose k := by
    simp [K]
  rw [card] at lo hi
  unfold mainM extraM
  constructor
  · rw [← sub_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [lo]
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hi]

open scoped Classical in
/-- **Binomial moments for centers supporting a leaf swap.** The main term marks
an ordered pair of leaves per center and divides by $2^k$. For the lower bound,
charge overcounting to three designated leaves at one of the marked centers.
Each designated leaf must be adjacent only to its assigned center.

Source: Frieze–Karoński, [§3.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=69),
for summing over prescribed labels; these finite bounds are derived here. -/
public theorem center_moment_bounds (n k : ℕ) (p : I) :
    let A (m : ℕ) := ((n - k).descFactorial m : ℝ) * (p : ℝ) ^ m *
      (1 - (p : ℝ)) ^ (n.choose 2 - (n - m).choose 2 - m)
    let B := (n.choose k : ℝ) / (2 : ℝ) ^ k
    let M := ∫ w, ((centers (pairGraph w)).card.choose k : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)
    B * A (2 * k) - B * k * A (2 * k + 1) ≤ M ∧ M ≤ B * A (2 * k) := by
  have z := moment_bounds n k p
  unfold mainM extraM mass W cost at z
  dsimp only
  change _ ≤ moment n k p ∧ moment n k p ≤ _
  constructor
  · apply le_trans _ z.1
    apply le_of_eq
    ring
  · apply le_trans z.2
    apply le_of_eq
    ring

private def localOn (A : Finset (Pair n)) (E : Set (Ω n)) := ∀ x y :
    Ω n, (∀ i ∈ A, x i = y i) → (x ∈ E ↔ y ∈ E)

private lemma independent {A B : Finset (Pair n)} (d : Disjoint A B) {E F : Set (Ω n)}
    (he : localOn A E) (hf : localOn B F) (p : I) :
    (μ n p).real (E ∩ F) = (μ n p).real E * (μ n p).real F := by
  let restrict (A : Finset (Pair n)) (w : Ω n) (i : A) := w i.val
  let fill (A : Finset (Pair n)) (v : A → Bool) (i : Pair n) := if h :
      i ∈ A then v ⟨i, h⟩ else false
  have pre (A : Finset (Pair n)) (E : Set (Ω n)) (h : localOn A E) :
      E = restrict A ⁻¹' (fill A ⁻¹' E) := by
    ext w
    apply h
    intro i hi
    simp [fill, restrict, hi]
  have ii := iIndepFun_randomSubsetLaw (fun _ : Pair n ↦ p)
  have h := ii.indepFun_finset A B d (fun _ ↦ Measurable.of_discrete)
  have mul := h.measure_inter_preimage_eq_mul (fill A ⁻¹' E) (fill B ⁻¹' F)
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  change μ n p ((restrict A ⁻¹' _) ∩ (restrict B ⁻¹' _)) = μ n p (restrict A ⁻¹' _) *
      μ n p (restrict B ⁻¹' _) at mul
  rw [← pre A E he, ← pre B F hf] at mul
  exact (congrArg ENNReal.toReal mul).trans ENNReal.toReal_mul

private abbrev outside (x y : Fin n) := ↥(({x, y} : Finset (Fin n))ᶜ)

private lemma diff (x y : Fin n) (z : outside x y) : z.val ≠ x ∧ z.val ≠ y := by
  simpa [outside] using z.property

private def col (x y : Fin n) (z : outside x y) : Finset (Pair n) :=
    {edge z.val x (diff x y z).1, edge z.val y (diff x y z).2}

private def same (x y : Fin n) (z : outside x y) := containsEvent (col x y z)∪avoidEvent (col x y z)

private def rows (x y : Fin n) (T : Finset (outside x y)) := {w : Ω n | ∀ z ∈ T, w ∈ same x y z}

private lemma col_right {x y z : Fin n} (h : x ≠ y) (hy : x ≠ z) (ne : y ≠ z) :
    edge x y h ≠ edge x z hy := by
  intro e
  have m : y ∈ (edge x z hy).val := e ▸ (by simp [edge] : y ∈ (edge x y h).val)
  rcases mem_insert.mp m with a | a
  · exact h a.symm
  · exact ne (mem_singleton.mp a)

private lemma row_prob {x y : Fin n} (ne : x ≠ y) (p : I) (T : Finset (outside x y)) :
    (μ n p).real (rows x y T) = (Q p ^ 2 + (p : ℝ) ^ 2) ^ T.card := by
  let K := col x y
  have loc (z) : localOn (K z) (same x y z) := by
    intro w u h
    have g (b : Bool) : (∀ i ∈ K z, w i = b) ↔ (∀ i ∈ K z, u i = b) := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [h i hi]
    exact or_congr (g true) (g false)
  have locs (T : Finset (outside x y)) : localOn (T.biUnion K) (rows x y T) := by
    intro w u h
    apply forall_congr'
    intro z
    apply forall_congr'
    intro hz
    apply loc
    intro i hi
    exact h i (mem_biUnion.mpr ⟨z, hz, hi⟩)
  induction T using Finset.induction_on with
  | empty =>
    simp [rows]
  | @insert a T no ih =>
    have d : Disjoint (K a) (T.biUnion K) := by
      rw [Finset.disjoint_left]
      intro i ha hT
      obtain ⟨z, hz, hi⟩ := mem_biUnion.mp hT
      have az : a.val ≠ z.val := fun e ↦ no ((Subtype.ext e : a = z) ▸ hz)
      have v : a.val ∈ i.val := by
        rcases mem_insert.mp ha with e | e
        · rw [e]
          exact mem_insert_self ..
        · rw [mem_singleton.mp e]
          exact mem_insert_self ..
      rcases mem_insert.mp hi with e | e
      · rw [e] at v
        exact (not_or.mpr ⟨az, (diff x y a).1⟩) (by simpa [edge] using v)
      · rw [mem_singleton.mp e] at v
        exact (not_or.mpr ⟨az, (diff x y a).2⟩) (by simpa [edge] using v)
    have size : (K a).card = 2 := card_pair (col_right _ _ ne)
    have separate : Disjoint (containsEvent (K a)) (avoidEvent (K a)) := by
      rw [Set.disjoint_left]
      intro w l r
      obtain ⟨i, hi⟩ := card_pos.mp (size ▸ (by norm_num : 0 < 2))
      exact Bool.noConfusion ((l i hi).symm.trans (r i hi))
    have one : (μ n p).real (same x y a) = Q p ^ 2 + (p : ℝ) ^ 2 := by
      unfold same
      rw [measureReal_union separate (Set.toFinite _).measurableSet,
        randomSubsetLaw_real_containsEvent, randomSubsetLaw_real_avoidEvent, prod_const, prod_const]
      rw [size, add_comm]
    have e : rows x y (insert a T) = same x y a ∩ rows x y T := by
      ext
      simp [rows]
    rw [e, independent d (loc a) (locs T), ih, one, card_insert_of_notMem no, pow_succ' _ T.card]

private lemma row_event {x y : Fin n} : rows x y univ = {w : Ω n | agrees (pairGraph w) x y} := by
  have h (w : Ω n) (z : outside x y) :
      w ∈ same x y z ↔ ((pairGraph w).Adj x z ↔ (pairGraph w).Adj y z) := by
    rw [(pairGraph w).adj_comm x z, (pairGraph w).adj_comm y z, adj _ (diff x y z).1,
      adj _ (diff x y z).2]
    simp only [same, containsEvent, avoidEvent, col, Set.mem_union, Set.mem_ofPred_eq, mem_insert,
      mem_singleton, forall_eq_or_imp, forall_eq]
    cases w (edge z x (diff x y z).1) <;> cases w (edge z y (diff x y z).2) <;> simp
  ext w
  simp only [rows, Set.mem_ofPred_eq, mem_univ, true_implies, h, agrees, Subtype.forall, mem_compl,
    mem_insert, mem_singleton, not_or, and_imp]

private def swapP (n : ℕ) (p : I) := (Q p ^ 2 + (p : ℝ) ^ 2) ^ (n - 2) - Q p ^ (2 * n - 3)

open scoped Classical in
private lemma pair_prob (p : I) {x y : Fin n} (h : x ≠ y) :
    (μ n p).real {w | edge x y h ∈ swaps (pairGraph w)} = swapP n p := by
  let S : Finset (Fin n) := {x, y}
  let Z := avoidEvent (touch S)
  have no (w : Ω n) : w ∈ Z ↔ (∀ v, ¬(pairGraph w).Adj x v) ∧ (∀ v, ¬(pairGraph w).Adj y v) := by
    constructor
    · intro hz
      have b (a : Fin n) (ha : a ∈ S) (v) (on : (pairGraph w).Adj a v) : False := by
        have e := hz (edge a v on.ne) (touched.mpr ⟨a, ha, mem_insert_self ..⟩)
        exact Bool.noConfusion (e.symm.trans ((adj _ on.ne).mp on))
      exact ⟨b x (by simp [S]), b y (by simp [S])⟩
    · intro ⟨hx, hy⟩ i hi
      obtain ⟨v, hv, m⟩ := touched.mp hi
      have hv' : ∀ z, ¬(pairGraph w).Adj v z := by
        rcases mem_insert.mp hv with rfl | e
        · exact hx
        · exact mem_singleton.mp e ▸ hy
      obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp i.2
      rw [eq, mem_insert, mem_singleton] at m
      by_contra t
      have on := Bool.eq_true_of_not_eq_false t
      rcases m with rfl | rfl
      · exact hv' b ⟨ne, by change w (edge v b ne) = true; rw [show edge v b ne = i from
            Subtype.ext eq.symm]; exact on⟩
      · exact hv' a ⟨ne.symm, by change w (edge v a ne.symm) = true; rw [show edge v a ne.symm =
            i from Subtype.ext (by rw [eq]; exact pair_comm ..)]; exact on⟩
  have sub : Z ⊆ rows x y univ := by
    rw [row_event]
    intro w hw z _ _
    exact iff_of_false ((no w).mp hw|>.1 z) ((no w).mp hw|>.2 z)
  have eq : {w : Ω n | edge x y h ∈ swaps (pairGraph w)} = rows x y univ \ Z := by
    rw [row_event]
    ext w
    simp only [Set.mem_ofPred_eq, mem_swap, Set.mem_sdiff, no]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, _⟩, a⟩
      exact ⟨a, fun z ↦ z.1 u hu⟩
    · rintro ⟨a, nz⟩
      refine ⟨?_, a⟩
      by_cases xy : (pairGraph w).Adj x y
      · exact ⟨⟨y, xy⟩, ⟨x, xy.symm⟩⟩
      · have all (v) : (pairGraph w).Adj x v ↔ (pairGraph w).Adj y v := by
          by_cases e : v = x <;> by_cases f :
              v = y <;> first | exact a v e f | simp_all [(pairGraph w).adj_comm]
        have l : ∃ v, (pairGraph w).Adj x v := by
          by_contra none
          apply nz
          push Not at none
          exact ⟨none, fun v h ↦ none v ((all v).mpr h)⟩
        obtain ⟨v, hv⟩ := l
        exact ⟨⟨v, hv⟩, ⟨v, (all v).mp hv⟩⟩
  have size : S.card = 2 := card_pair h
  have hn : 2 ≤ n := by
    have e := card_le_card (subset_univ S)
    simpa [size] using e
  have cnt : (touch S).card = 2 * n - 3 := by
    rw [touch_card, size]
    have e := Nat.choose_succ_succ (n - 2) 1
    have e' := Nat.choose_succ_succ (n - 2 + 1) 1
    simp only [Nat.succ_eq_add_one] at e e'
    rw [show n - 2 + 1 + 1 = n by omega] at e'
    simp only [show 1 + 1 = 2 by decide, Nat.choose_one_right] at e e'
    omega
  have absent : (μ n p).real Z = Q p ^ (touch S).card := by
    simpa [Z] using randomSubsetLaw_real_avoidEvent (fun _ : Pair n ↦ p) (touch S)
  rw [eq, measureReal_sdiff sub (Set.toFinite _).measurableSet, row_prob h, absent, cnt]
  simp only [swapP, outside, card_univ, Fintype.card_coe, card_compl, card_pair h, Fintype.card_fin]

open scoped Classical in
/-- **Exact expectation of positive-degree twin transpositions.** Equal external
rows include the case of two isolated vertices, which is subtracted.

Source: derived here under the independent-edge law of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem swap_mean (n : ℕ) (p : I) :
    (∫ w, ((swaps (pairGraph w)).card : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      (n.choose 2 : ℝ) * (((1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2) ^ (n - 2) -
        (1 - (p : ℝ)) ^ (2 * n - 3)) := by
  have eq (w : Ω n) : ((swaps (pairGraph w)).card : ℝ) = ∑ i :
      Pair n, ({w : Ω n | i ∈ swaps (pairGraph w)} : Set _).indicator 1 w := by
    simp [Set.indicator_apply]
  simp_rw [eq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_indicator_one (Set.toFinite _).measurableSet]
  have h (i : Pair n) : (μ n p).real {w | i ∈ swaps (pairGraph w)} = swapP n p := by
    obtain ⟨x, y, ne, hi⟩ := card_eq_two.mp i.2
    rw [← show edge x y ne = i from Subtype.ext hi.symm]
    exact pair_prob p ne
  change (∑ i : Pair n, (μ n p).real {w | i ∈ swaps (pairGraph w)}) = _
  simp only [h, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset_len, Fintype.card_fin]
  rfl

private def centerScale (n : ℕ) (p : I) : ℝ := 2 * n * p - Real.log n - 2 * Real.log (Real.log n)

private def twig (n : ℕ) (p : I) : ℝ := n * p * Q p ^ n

-- In this window n times the squared weight of a marked leaf has a finite limit.
private lemma scales {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ n * (p n : ℝ) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ n * twig n (p n) ^ 2) atTop (𝓝 (Real.exp (-c) / 4)) := by
  have logtop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logtop
  have logN : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have log2 : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have z := (((h.mul logtop.inv_tendsto_atTop).add (ll.const_mul 2)).add (tendsto_const_nhds (x :=
        (1 : ℝ)))).div_const 2
    norm_num at z ⊢
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have lg : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only [Pi.inv_apply, centerScale]
    field_simp
    ring
  have p0 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have z := ratio.mul logN
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have lg : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    field_simp [show (n : ℝ) ≠ 0 by positivity, lg.ne']
  have np2 : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have z := (ratio.pow 2).mul log2
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have lg : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    field_simp [show (n : ℝ) ≠ 0 by positivity, lg.ne']
  refine ⟨ratio, p0, np2, ?_⟩
  have q1 : Tendsto (fun n ↦ Q (p n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub p0
  have rem : Tendsto (fun n : ℕ ↦ n * (Real.log (Q (p n)) + (p n : ℝ))) atTop (𝓝 0) := by
    have l := (np2.div q1 one_ne_zero).neg
    norm_num at l
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds _ _
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n pos
      have d := Real.one_sub_inv_le_log_of_pos pos
      have b : -(p n : ℝ) ^ 2 / Q (p n) ≤ Real.log (Q (p n)) + (p n : ℝ) := by
        apply (div_le_iff₀ pos).mpr
        have a := mul_le_mul_of_nonneg_right d pos.le
        rw [sub_mul, one_mul, inv_mul_cancel₀ pos.ne'] at a
        dsimp only [Q] at a ⊢
        nlinarith only [a]
      change - ((n : ℝ) * (p n : ℝ) ^ 2 / Q (p n)) ≤ _
      convert mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n : (0 : ℝ) ≤ n) using 1
      ring
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n pos
      have l := Real.log_le_sub_one_of_pos pos
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by dsimp only [Q] at l ⊢; linarith)
  have exponent := h.neg.add (rem.const_mul 2)
  simp only [mul_zero, add_zero] at exponent
  have base : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 2 * (Q (p n)) ^ (2 *
      n)) atTop (𝓝 (Real.exp (-c))) := by
    apply ((Real.continuous_exp.tendsto _).comp exponent).congr'
    filter_upwards [q1.eventually_const_lt zero_lt_one, eventually_ge_atTop 2] with n qp hn
    have pos : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    change Real.exp _ = _
    have eq : -centerScale n (p n) + 2 * ((n : ℝ) * (Real.log (Q (p n)) + (p n : ℝ))) = Real.log n +
        2 * Real.log (Real.log n) + ((2 * n : ℕ) : ℝ) * Real.log (Q (p n)) := by
      unfold centerScale
      push_cast
      ring
    dsimp only
    rw [eq, Real.exp_add, Real.exp_add, Real.exp_log (zero_lt_one.trans pos), Real.exp_nat_mul,
      Real.exp_log qp, show (2 : ℝ) * Real.log (Real.log n) = ((2 : ℕ) : ℝ) *
      Real.log (Real.log n) by norm_num, Real.exp_nat_mul, Real.exp_log (Real.log_pos pos)]
  have out := base.mul (ratio.pow 2)
  norm_num at out
  rw [show Real.exp (-c) / 4 = Real.exp (-c) * (1 / 4) by ring]
  apply out.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have lg := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
  dsimp only [twig]
  rw [mul_comm 2 n, pow_mul]
  field_simp

private lemma twig_zero {p : ℕ → I} {c} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ twig n (p n)) atTop (𝓝 0) := by
  have z := (scales h).2.2.2.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at z
  have sq : Tendsto (fun n ↦ twig n (p n) ^ 2) atTop (𝓝 0) :=
      z.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; field_simp)
  have t (n) : 0 ≤ twig n (p n) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p n).2.1) (pow_nonneg
      (sub_nonneg.mpr (p n).2.2) _)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (t _)] using
      (Real.continuous_sqrt.tendsto 0).comp sq

private lemma factorial_ratio (k m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k).descFactorial m : ℝ) / (n : ℝ) ^ m) atTop (𝓝 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have z := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k + m : ℝ)
    have r := (tendsto_const_nhds (x := (1 : ℝ))).sub z
    rw [mul_zero, sub_zero] at r
    have h := r.mul ih
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (k + m + 1)] with n hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n - k),
      Nat.cast_sub (by omega : k ≤ n), pow_succ]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
    ring

private lemma choose_ratio (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have h := (factorial_ratio 0 k).div_const (k.factorial : ℝ)
  simp only [Nat.sub_zero] at h
  apply h.congr
  intro n
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

private def comb (n k m : ℕ) (p : I) :=
    ((n.choose k : ℝ) / (n : ℝ) ^ k) * (((n - k).descFactorial m : ℝ) / (n : ℝ) ^ m) /
    Q p ^ (m.choose 2 + 2 * m)

private lemma cost_eq {n m : ℕ} (hn : m + 1 ≤ n) : cost n m + (m.choose 2 + 2 * m) = n * m := by
  have id : (n - m).choose 2 + m * (n - m) + m.choose 2 = n.choose 2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two, Nat.cast_sub (by omega : m ≤ n)]
    ring
  have b : m ≤ m * (n - m) := Nat.le_mul_of_pos_right _ (by omega)
  unfold cost
  rw [← id]
  have v : m * (n - m) + m * m = n * m := by
    rw [← mul_add, Nat.sub_add_cancel (by omega : m ≤ n), mul_comm]
  have w : 2 * m.choose 2 + m = m * m := by
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two]
    ring
  omega

private lemma combine {n k m : ℕ} (hn : m + 1 ≤ n) (p : I) (q : Q p ≠ 0) :
    (n.choose k : ℝ) * mass n k m p = comb n k m p * ((n : ℝ) ^ k * (twig n p) ^ m) := by
  unfold mass W comb twig
  rw [mul_pow, mul_pow, ← pow_mul, ← cost_eq hn, pow_add]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
  ring

private lemma bounds_limit {p : ℕ → I} {c} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n ↦ mainM n k (p n)) atTop (𝓝 ((Real.exp (-c) / 8) ^ k / k.factorial)) ∧
    Tendsto (fun n ↦ extraM n k (p n)) atTop (𝓝 0) := by
  have q1 : Tendsto (fun n ↦ Q (p n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (scales h).2.1
  have C (m : ℕ) : Tendsto (fun n ↦ comb n k m (p n)) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
    have z := ((choose_ratio k).mul (factorial_ratio k m)).div (q1.pow (m.choose 2 + 2 *
        m)) (by simp)
    simp only [one_pow, mul_one, div_one] at z
    exact z.congr fun _ ↦ rfl
  have core := (scales h).2.2.2.pow k
  constructor
  · have z := ((C (2 * k)).mul core).div_const ((2 : ℝ) ^ k)
    rw [show (1 / (k.factorial : ℝ) * (Real.exp (-c) / 4) ^ k) / 2 ^ k = (Real.exp (-c) / 8) ^ k /
      k.factorial by rw [div_pow, div_pow]; field_simp; ring_nf; rw [← mul_pow]; norm_num] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (2 * k + 1), q1.eventually_ne one_ne_zero] with n hn ne
    unfold mainM
    rw [combine hn _ ne, mul_pow, pow_mul]
  · have z := ((((C (2 * k + 1)).mul core).mul (twig_zero h)).const_mul (k : ℝ)).div_const
        ((2 : ℝ) ^ k)
    rw [mul_zero, mul_zero, zero_div] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (2 * k + 2), q1.eventually_ne one_ne_zero] with n hn ne
    unfold extraM
    rw [mul_right_comm _ (k : ℝ), combine hn _ ne, mul_pow, pow_succ (twig n (p n)) (2 * k),
      pow_mul]
    ring

private lemma moment_limit {p : ℕ → I} {c} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n ↦ moment n k (p n)) atTop (𝓝 ((Real.exp (-c) / 8) ^ k /
    k.factorial)) := by
  obtain ⟨a, b⟩ := bounds_limit h k
  have lo := a.sub b
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo a (fun n ↦ (moment_bounds n k _).1) (fun n ↦
      (moment_bounds n k _).2)

open scoped Classical in
/-- **Exact expected number of pendant pairs.** Choose the two leaves and their
distinct center; exactly two edges must be present and $2n-5$ others absent.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem cherry_mean (n : ℕ) (hn : 3 ≤ n) (p : I) :
    (∫ w, (cherries (pairGraph w) : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      (n.choose 2 : ℝ) * (n - 2) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * n - 5) := by
  have one (v : Fin n) : (∫ w, ((leaves (pairGraph w) v).card.choose 2 : ℝ) ∂μ n p) = mass n 1 2 p /
      2 := by
    let S : Finset (Fin n) := {v}
    let inst : Unique S := inferInstanceAs (Unique ↥({v} : Finset _))
    have z := average_codes p S (fun _ ↦ 2) (fun _ ↦ le_rfl)
    simp only [Fintype.prod_unique, Fintype.sum_unique, S, card_singleton] at z
    have defv : (default : S).val = v := mem_singleton.mp (default : S).property
    rw [defv] at z
    simp_rw [(factor _).1, Nat.cast_mul, Nat.cast_ofNat, integral_const_mul] at z
    linarith only [z]
  unfold cherries
  push_cast
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  change (∑ v : Fin n, ∫ w, ((leaves (pairGraph w) v).card.choose 2 : ℝ) ∂μ n p) = _
  simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have co := cost_eq (n := n) (m := 2) hn
  norm_num [Nat.choose] at co
  have fix : cost n 2 = 2 * n - 5 := by
    omega
  unfold mass W
  rw [fix]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    Nat.cast_choose_two]
  ring

private def sqbase (p : I) := Q p ^ 2 + (p : ℝ) ^ 2

-- A first difference controls the cancellation between the two row probabilities.
private lemma pow_gap {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (k : ℕ) :
    b ^ k - a ^ k ≤ k * (b - a) * b ^ (k - 1) := by
  have hb := ha.trans ab
  have diff := sub_nonneg.mpr ab
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have e : (b ^ k - a ^ k) * a ≤ (k : ℝ) * (b - a) * b ^ (k - 1) * b :=
        mul_le_mul ih ab ha (by positivity)
    rw [pow_succ b k, pow_succ a k]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    cases k with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.succ_sub_one] at e
      rw [mul_assoc _ (b ^ m) b, ← pow_succ] at e
      linarith only [e]

private def boundM (n : ℕ) (p : I) :=
    ((n : ℝ) ^ 2 * p * Q p ^ (2 * (n - 2)) + n ^ 3 * p ^ 2 * sqbase p ^ (n - 3)) / 2

private lemma swap_le (n : ℕ) (hn : 3 ≤ n) (p : I) : (n.choose 2 : ℝ) * swapP n p ≤ boundM n p := by
  let q := Q p
  let s := sqbase p
  have p0 := p.2.1
  have q0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have s0 : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have z := pow_gap (a := q ^ 2) (b := s) (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg (p : ℝ)))
      (n - 2)
  have tail : q ^ (2 * n - 3) = q ^ (2 * (n - 2)) * q := by
    rw [← pow_succ]
    congr 1
    omega
  have a : swapP n p ≤ (p : ℝ) * q ^ (2 * (n - 2)) + (n : ℝ) * (p : ℝ) ^ 2 * s ^ (n - 3) := by
    change s ^ (n - 2) - q ^ (2 * n - 3) ≤ _
    rw [tail]
    rw [← pow_mul, Nat.cast_sub (by omega : 2 ≤ n), show n - 2 - 1 = n - 3 by omega] at z
    change _ ≤ _ * ((q ^ 2 + (p : ℝ) ^ 2) - q ^ 2) * _ at z
    rw [add_sub_cancel_left] at z
    have qq : q = 1 - (p : ℝ) := rfl
    nlinarith only [z, show q ^ (2 * (n - 2)) * q = q ^ (2 * (n - 2)) * (1 - (p : ℝ)) from rfl,
        mul_nonneg (sq_nonneg (p : ℝ)) (pow_nonneg s0 (n - 3))]
  have cn : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have u := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (n.choose 2) : (0 : ℝ) ≤ n.choose 2)
  have v := mul_le_mul_of_nonneg_right cn (show 0 ≤ (p : ℝ) * q ^ (2 * (n - 2)) + (n : ℝ) *
      (p : ℝ) ^ 2 * s ^ (n - 3) by positivity)
  change _ ≤ ((n : ℝ) ^ 2 * p * q ^ (2 * (n - 2)) + n ^ 3 * p ^ 2 * s ^ (n - 3)) / 2
  linarith only [u, v]

private lemma large_np {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop atTop := by
  have logtop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) logtop)
  filter_upwards [(scales h).1.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2),
      eventually_ge_atTop 2] with n le hn
  exact ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast
      (show 1 < n by omega) : (1 : ℝ) < n))).mp le).le

private lemma bound_limit {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n ↦
    centerScale n (p n)) atTop (𝓝 c)) : Tendsto (fun n ↦ boundM n (p n)) atTop (𝓝 (Real.exp (-c) /
    8)) := by
  have ⟨_, p0, np2, core⟩ := scales h
  let q (n : ℕ) := Q (p n)
  let s (n : ℕ) := sqbase (p n)
  have q1 : Tendsto q atTop (𝓝 1) := by
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub p0
  have s1 : Tendsto s atTop (𝓝 1) := by
    simpa [s, sqbase, q] using (q1.pow 2).add (p0.pow 2)
  have nterm : Tendsto (fun n : ℕ ↦ n * ((p n : ℝ) ^ 2 / q n ^ 2)) atTop (𝓝 0) := by
    have z := np2.div (q1.pow 2) (by simp)
    simpa only [one_pow, div_one, Pi.div_def, mul_div_assoc] using z
  have twist := Real.tendsto_one_add_pow_exp_of_tendsto nterm
  rw [Real.exp_zero] at twist
  have a := ((core.mul (large_np h).inv_tendsto_atTop).div (q1.pow 4) (by simp))
  have b := (core.mul twist).div (s1.pow 3) (by simp)
  simp only [one_pow, mul_zero, mul_one, div_one] at a b
  have z := (a.add b).div_const 2
  rw [zero_add, show Real.exp (-c) / 4 / 2 = Real.exp (-c) / 8 by ring] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 3, q1.eventually_ne one_ne_zero, s1.eventually_ne one_ne_zero,
      (large_np h).eventually_gt_atTop 0] with n hn q0 s0 np
  have ppos : 0 < (p n : ℝ) := pos_of_mul_pos_right np (Nat.cast_nonneg _)
  have n0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have twistEq : 1 + (p n : ℝ) ^ 2 / q n ^ 2 = s n / q n ^ 2 := by
    change _ = (q n ^ 2 + (p n : ℝ) ^ 2) / q n ^ 2
    field_simp
  change (((n : ℝ) * twig n (p n) ^ 2 * ((n : ℝ) * (p n : ℝ))⁻¹ / q n ^ 4) + ((n : ℝ) *
      twig n (p n) ^ 2 * (1 + (p n : ℝ) ^ 2 / q n ^ 2) ^ n / s n ^ 3)) / 2 = _
  rw [twistEq, div_pow, ← pow_mul, pow_mul (q n) 2 n, mul_comm]
  unfold boundM twig
  change _ = (((n : ℝ) ^ 2 * (p n : ℝ) * q n ^ (2 * (n - 2))) + (n : ℝ) ^ 3 * (p n : ℝ) ^ 2 *
      s n ^ (n - 3)) / 2
  have qn : (q n ^ 2) ^ n = (q n ^ n) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  rw [pow_sub₀ _ s0 (by omega : 3 ≤ n), pow_mul, pow_sub₀ _ (pow_ne_zero 2 q0) (by omega : 2 ≤ n)]
  simp_rw [qn]
  dsimp only [q] at q0 ⊢
  field_simp [q0, s0, ppos.ne', n0]

private def sieve (r m x : ℕ) : ℝ :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * x.choose (r + j)

private lemma sieve_bound (r m x : ℕ) :
    sieve r (2 * m + 1) x ≤ (if x = r then 1 else 0) ∧ (if x = r then 1 else 0) ≤ sieve r (2 *
    m) x := by
  have fact (t : ℕ) : sieve r t x = x.choose r * ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j *
      (x - r).choose j := by
    unfold sieve
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have e := Nat.choose_mul (n := x) (k := r + j) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have g := congrArg Nat.cast (α := ℕ) (β := ℝ) e
    push_cast at g
    linear_combination (-1 : ℝ) ^ j * g
  rw [fact, fact]
  rcases lt_trichotomy x r with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [sum_range_succ', Nat.choose_zero_succ]
  · have step (j : ℕ) : (∑ t ∈ range (j + 1), (-1 : ℝ) ^ t * (x - r).choose t) = (-1 : ℝ) ^ j *
        (x - r - 1).choose j := by
      have eq : x - r = (x - r - 1) + 1 := by
        omega
      nth_rw 1 [eq]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := x - r - 1) (m := j))
    rw [step, step, ite_eq_right (Ne.symm h.ne)]
    simp only [pow_add, pow_mul, even_two, Even.neg_pow, one_pow, pow_one, mul_neg, mul_one,
      neg_mul, one_mul, Left.neg_nonpos_iff]
    constructor <;> positivity

private def part (r m n : ℕ) (p : I) :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * moment n (r + j) p

open scoped Classical in
private lemma bounds (r m n : ℕ) (p : I) :
    part r (2 * m + 1) n p ≤ (μ n p).real {w | (centers (pairGraph w)).card = r} ∧
        (μ n p).real {w | (centers (pairGraph w)).card = r} ≤ part r (2 * m) n p := by
  let X (w : Ω n) := (centers (pairGraph w)).card
  have ex (m : ℕ) : part r m n p=∫ w, sieve r m (X w) ∂μ n p := by
    simp [sieve, part, X, moment, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul]
  let A := {w : Ω n | X w = r}
  have id (w : Ω n) : A.indicator (1 : Ω n → ℝ) w = (if X w = r then 1 else 0) := by
    simp [A, Set.indicator_apply]
  change _ ≤ (μ n p).real A ∧ _ ≤ _
  rw [ex, ex, ← integral_indicator_one (Set.toFinite A).measurableSet]
  constructor
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    rw [id]
    exact (sieve_bound ..).1
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    rw [id]
    exact (sieve_bound ..).2

private def atom (a : ℝ) (r : ℕ) := Real.exp (-a) * a ^ r / r.factorial

open scoped Classical in
private lemma atom_limit {p : ℕ → I} {c : ℝ}
    (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n ↦ (μ n (p n)).real {w | (centers (pairGraph w)).card = r}) atTop
      (𝓝 (atom (Real.exp (-c) / 8) r)) := by
  let a := Real.exp (-c) / 8
  let P (j : ℕ) := (a ^ r / r.factorial) * (∑ i ∈ range j, (-a) ^ i / i.factorial)
  have lim : Tendsto P atTop (𝓝 (atom a r)) := by
    have z := ((NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat).const_mul (a ^ r /
        (r.factorial : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at z
    have eq : atom a r = (a ^ r / (r.factorial : ℝ)) * Real.exp (-a) := by
      unfold atom
      ring
    rw [eq]
    exact z
  have fixed (m : ℕ) : Tendsto (fun n ↦ part r m n (p n)) atTop (𝓝 (P (m + 1))) := by
    unfold P
    rw [mul_sum]
    apply tendsto_finsetSum
    intro j _
    have z := (moment_limit h (r + j)).const_mul ((-1 : ℝ) ^ j * (r + j).choose r)
    have factorial := Nat.choose_mul_factorial_mul_factorial (n := r + j) (k := r) (by omega)
    rw [Nat.add_sub_cancel_left] at factorial
    have eq : ((r + j).choose r : ℝ) * r.factorial * j.factorial = (r + j).factorial := by
      exact_mod_cast factorial
    have nz : (0 : ℝ) < (r + j).choose r := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + j)
    convert z using 1
    congr 1
    dsimp [a]
    rw [← eq, pow_add, neg_pow]
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.1 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (bounds ..).1
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.2 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (bounds ..).2.trans_lt hn

open scoped Classical in
private def bad (n : ℕ) := {w : Ω n | (swaps (pairGraph w)).card ≠ (centers (pairGraph w)).card}

open scoped Classical in
private lemma first (n : ℕ) (p : I) :
    moment n 1 p = (∫ w, ((centers (pairGraph w)).card : ℝ) ∂μ n p) := by
  simp [moment]

open scoped Classical in
private lemma bad_zero {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n ↦ centerScale n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (μ n (p n)).real (bad n)) atTop (𝓝 0) := by
  have m := moment_limit h 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at m
  have z := (bound_limit h).sub m
  rw [sub_self] at z
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ z
  filter_upwards [eventually_ge_atTop 3] with n hn
  have small (w : Ω n) : (bad n).indicator (1 : Ω n → ℝ) w ≤
      ((swaps (pairGraph w)).card : ℝ) - (centers (pairGraph w)).card := by
    have v := (chain_le (pairGraph w)).1.trans (chain_le (pairGraph w)).2
    rw [Set.indicator_apply]
    split_ifs with ne
    · change (swaps (pairGraph w)).card ≠ (centers (pairGraph w)).card at ne
      change (1 : ℝ) ≤ _
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show 1 + (centers (pairGraph w)).card ≤ (swaps (pairGraph w)).card by omega)
    · exact sub_nonneg.mpr (Nat.cast_le.mpr v)
  have l := integral_mono (μ := μ n (p n)) Integrable.of_finite Integrable.of_finite small
  rw [integral_indicator_one (Set.toFinite _).measurableSet,
    integral_sub Integrable.of_finite Integrable.of_finite, ← first, swap_mean] at l
  exact l.trans (sub_le_sub_right (swap_le n hn _) _)

private lemma good {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : (swaps G).card =
    (centers G).card) : swaps G = pendantPairs G ∧ ∀ v, (leaves G v).card ≤ 2 := by
  have b := chain_le G
  have ⟨c, s⟩ := pendant_spec G
  have eq := le_antisymm b.1 (b.2.trans h.le)
  constructor
  · exact (eq_of_subset_of_card_le s (by rw [h, c, eq])).symm
  · intro v
    by_contra! lt
    have le (x : Fin n) : (if 2 ≤ (leaves G x).card then 1 else 0) ≤
        (leaves G x).card.choose 2 := by
      split_ifs with h
      · exact Nat.choose_pos h
      · exact Nat.zero_le _
    have big : 1 < (leaves G v).card.choose 2 :=
        (by decide : 1 < (3 : ℕ).choose 2) |>.trans_le (Nat.choose_le_choose 2 lt)
    have z := sum_lt_sum (s := univ) (fun x _ ↦ le x) ⟨v, mem_univ _,
        by rw [ite_eq_left lt.le]; exact big⟩
    have sum : (centers G).card = ∑ x, if 2 ≤ (leaves G x).card then 1 else 0 := by
      rw [centers, card_filter]
    rw [← sum] at z
    exact (ne_of_lt z) eq

open scoped Classical in
/-- **Every eligible transposition is a pendant pair with high probability.**
In the upper window all swappable positive-degree pairs are pairs of leaves
at a common center; no center has three such leaves. Pairs of isolated vertices
are deliberately excluded. The theorem makes no claim about other automorphisms.

Source: the reduction is derived here for Frieze–Karoński's
[§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem pendant_reduction (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - 2 * Real.log (Real.log n))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | swaps (pairGraph w) = pendantPairs (pairGraph w) ∧
        ∀ v, (leaves (pairGraph w) v).card ≤ 2}) atTop (𝓝 1) := by
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (bad_zero h)
  rw [sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le z tendsto_const_nhds
  · intro n
    change 1 - (μ n (p n)).real (bad n) ≤ _
    rw [← probReal_univ (μ := μ n (p n)), ← measureReal_compl (Set.toFinite (bad n)).measurableSet]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    exact good _ (not_ne_iff.mp hw)
  · intro n
    exact measureReal_le_one

open scoped Classical in
/-- **Poisson atoms for positive-degree twin transpositions.** When
$2np-\log n-2\log\log n\to c$, the count has limiting Poisson mass with
mean $e^{-c}/8$. The threshold concerns transpositions alone, not asymmetry
of the entire graph.

Source: Frieze–Karoński,
[§3.1, proof of Theorem 3.1(ii)](https://www.math.cmu.edu/~af1p/Book.pdf#page=69),
for the binomial-moment method. The window, reduction and constant are derived here. -/
public theorem swap_atoms (p : ℕ → I) (c : ℝ) (r : ℕ)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - 2 * Real.log (Real.log n))
      atTop (𝓝 c)) :
    let a := Real.exp (-c) / 8
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | (swaps (pairGraph w)).card = r}) atTop (𝓝 (Real.exp (-a) * a ^ r / r.factorial)) := by
  have v := atom_limit h r
  have zero := bad_zero h
  have upper := v.add zero
  have lower := v.sub zero
  rw [add_zero] at upper
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro n
    have s : {w : Ω n | (centers (pairGraph w)).card = r} ⊆ {w | (swaps (pairGraph w)).card =
        r}∪bad n := by
      intro w hw
      by_cases eq : w ∈ bad n
      · exact Or.inr eq
      · exact Or.inl ((not_ne_iff.mp eq).trans hw)
    have z := (measureReal_mono (μ := μ n (p n)) s).trans (measureReal_union_le _ _)
    exact sub_le_iff_le_add.mpr z
  · intro n
    apply (measureReal_mono (μ := μ n (p n)) _).trans (measureReal_union_le _ _)
    intro w hw
    by_cases eq : w ∈ bad n
    · exact Or.inr eq
    · exact Or.inl ((not_ne_iff.mp eq).symm.trans hw)

open scoped Classical in
/-- **No nonisolated twin transposition.** In the same window, the probability
that no positive-degree pair can be swapped is $\exp(-e^{-c}/8)$ in the limit.
This event allows any number of isolated vertices.

Source: derived here from the twin-transposition law; Frieze–Karoński,
[§3.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=69), supplies the moment method only. -/
public theorem void_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - 2 * Real.log (Real.log n))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | swaps (pairGraph w) = ∅})
      atTop (𝓝 (Real.exp (-(Real.exp (-c) / 8)))) := by
      simpa using swap_atoms p c 0 h

end MathlibExt.Combinatorics.NonisolatedTwinTranspositions
