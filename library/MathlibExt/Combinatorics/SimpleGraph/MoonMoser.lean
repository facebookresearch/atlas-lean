/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# The exact maximum number of maximal cliques

We count inclusion-maximal independent sets with the existing `maxIndepSetCount`, and pass to
the complement for cliques. Branching at a vertex of minimum degree gives an integer bound.
For $n\ge2$, our attaining examples are disjoint unions of cliques of sizes two, three, and four:
a maximal independent set chooses exactly one vertex of each component.
-/

universe u

namespace SimpleGraph

open Finset MetaMathlibExt

private lemma maximal_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Maximal G.IsIndepSet S ↔ G.IsIndepSet S ∧ ∀ v ∉ S, ∃ u ∈ S, G.Adj v u := by
  classical
  rw [Set.maximal_iff_forall_insert (fun _ _ ht sub => ht.mono sub)]
  refine and_congr_right fun hi => forall_congr' fun v => forall_congr' fun hv => ?_
  rw [← G.isClique_compl, Gᶜ.isClique_insert_of_notMem hv]
  have ne : ∀ x ∈ S, v ≠ x := fun x hx eq => hv (eq.symm ▸ hx : v ∈ S)
  simp +contextual [hi, SimpleGraph.compl_adj, ne]

private abbrev MIS {V : Type*} (G : SimpleGraph V) := {S : Set V // Maximal G.IsIndepSet S}

private def residual {V : Type*} (G : SimpleGraph V) (w : V) : Set V :=
  (insert w (G.neighborSet w))ᶜ

-- The sequence starts 1,1,2,3,4,6,9,12,... . From order two on, adjoining a triangle
-- multiplies the extremal count by three.
private def g : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => 3 * g (n + 2)

private lemma shift (n : ℕ) (hn : 2 ≤ n) : g (n + 3) = 3 * g n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]; rfl

private lemma up (n : ℕ) : g n ≤ g (n + 1) ∧ 2 * g n ≤ g (n + 2) ∧
    3 * g n ≤ g (n + 3) ∧ 4 * g n ≤ g (n + 4) := by
  by_cases h : n < 5
  · interval_cases n <;> decide
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
  have ih := up (k + 2)
  rw [Nat.add_comm 5 k]
  change 3 * g (k + 2) ≤ 3 * g (k + 3) ∧ 2 * (3 * g (k + 2)) ≤ 3 * g (k + 4) ∧
    3 * (3 * g (k + 2)) ≤ 3 * g (k + 5) ∧ 4 * (3 * g (k + 2)) ≤ 3 * g (k + 6)
  change g (k + 2) ≤ g (k + 3) ∧ 2 * g (k + 2) ≤ g (k + 4) ∧
    3 * g (k + 2) ≤ g (k + 5) ∧ 4 * g (k + 2) ≤ g (k + 6) at ih
  omega
termination_by n
decreasing_by omega

private lemma factor_bound (a b : ℕ) (pos : 0 < a) : a * g b ≤ g (a + b) := by
  by_cases sm : a < 5
  · rw [Nat.add_comm]; interval_cases a <;> first
      | simpa only [one_mul] using (up b).1
      | exact (up b).2.1 | exact (up b).2.2.1 | exact (up b).2.2.2
  have ih := factor_bound (a - 3) b (by omega)
  have h := Nat.mul_le_mul_right (g b) (by omega : a ≤ 3 * (a - 3))
  have sh := shift (a - 3 + b) (by omega)
  rw [show a - 3 + b + 3 = a + b by omega] at sh
  rw [sh]; exact h.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 ih)
termination_by a
decreasing_by omega

private lemma upper {V : Type u} [Fintype V] (G : SimpleGraph V) :
    maxIndepSetCount G ≤ g (Fintype.card V) := by
  classical
  rcases isEmpty_or_nonempty V with empty | non
  · have : Subsingleton (MIS G) := inferInstance
    rw [show Fintype.card V = 0 from Fintype.card_eq_zero]; change Nat.card (MIS G) ≤ 1
    let := Fintype.ofFinite (MIS G)
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  let N (w : V) := insert w (G.neighborSet w)
  let a := (N v).ncard
  have cardN (w : V) : (N w).ncard = G.degree w + 1 := by
    dsimp only [N]
    rw [Set.ncard_insert_of_notMem (show w ∉ G.neighborSet w from G.irrefl), ncard_neighborSet]
  have pos : 0 < a := by dsimp [a]; rw [cardN]; omega
  have le : a ≤ Fintype.card V := by simpa [a] using Set.ncard_le_ncard (Set.subset_univ (N v))
  have smaller (w : N v) : Fintype.card (residual G w) = Fintype.card V - (N w).ncard := by
    rw [Set.fintypeCard_eq_ncard, residual, Set.ncard_compl, Nat.card_eq_fintype_card]
  have each (w : N v) : maxIndepSetCount (G.induce (residual G w)) ≤ g (Fintype.card V - a) := by
    have da : a ≤ (N w).ncard := by
      dsimp only [a]; rw [cardN, cardN, ← hv]
      exact Nat.add_le_add_right (G.minDegree_le_degree _) _
    have lt : Fintype.card (residual G w) < Fintype.card V := by rw [smaller]; omega
    have ih := upper (G.induce (residual G w))
    apply ih.trans; apply (monotone_nat_of_le_succ fun m => (up m).1)
    rw [smaller]; omega
  calc
    _ ≤ ∑ w : N v, maxIndepSetCount (G.induce (residual G w)) := by
      have b := maxIndepSetCount_le_sum_closedNeighborhood G v
      change maxIndepSetCount G ≤ ∑ᶠ w : N v, maxIndepSetCount (G.induce (residual G w)) at b
      rwa [finsum_eq_sum_of_fintype] at b
    _ ≤ ∑ _w : N v, g (Fintype.card V - a) := sum_le_sum fun w _ => each w
    _ = a * g (Fintype.card V - a) := by
      rw [sum_const, card_univ, nsmul_eq_mul, Set.fintypeCard_eq_ncard]; rfl
    _ ≤ _ := by simpa [Nat.add_sub_of_le le] using factor_bound a (Fintype.card V - a) pos
termination_by Fintype.card V
decreasing_by exact lt

/-- **Miller–Muller and Moon–Moser extremal number.** For $n\ge2$, the function $g(n)$
takes the value $3^{n/3}$ for $n\equiv0\pmod3$,
$4\cdot3^{(n-4)/3}$ for $n\equiv1\pmod3$, and $2\cdot3^{(n-2)/3}$ for $n\equiv2\pmod3$.
The value is one at both $n=0$ and $n=1$.

Source: D. R. Wood, *On the number of maximal independent sets in a graph*,
[Theorem 1 and the sharpness examples, pp. 17–18](https://users.monash.edu/~davidwo/papers/MoonMoser-DMTCS.pdf#page=1),
for the three residue formulas for $n\ge2$, credited to R. E. Miller and D. E. Muller and,
independently, J. W. Moon and L. Moser. The empty and singleton cases are checked here. -/
@[expose] public def moonMoserNumber (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else if n % 3 = 0 then 3 ^ (n / 3) else if n % 3 = 1 then
    4 * 3 ^ ((n - 4) / 3) else 2 * 3 ^ ((n - 2) / 3)

private lemma value (n : ℕ) : g n = moonMoserNumber n := by
  by_cases sm : n < 8
  · interval_cases n <;> decide
  have ih := value (n - 3)
  have recurrence := shift (n - 3) (by omega)
  rw [show n - 3 + 3 = n by omega, ih] at recurrence
  rw [recurrence]; unfold moonMoserNumber
  have p : (n - 3) % 3 = n % 3 := by omega
  rw [p, ite_eq_right (by omega : ¬n - 3 ≤ 1), ite_eq_right (by omega : ¬n ≤ 1)]
  split <;> rename_i h
  · rw [show n / 3 = (n - 3) / 3 + 1 by omega, pow_succ, Nat.mul_comm]
  · split
    · rw [show (n - 4) / 3 = (n - 3 - 4) / 3 + 1 by omega, pow_succ]; ring
    · rw [show (n - 2) / 3 = (n - 3 - 2) / 3 + 1 by omega, pow_succ]; ring
termination_by n
decreasing_by omega

private lemma parts (n : ℕ) : ∃ L : List ℕ, L.sum = n ∧ L.prod = g n ∧ ∀ a ∈ L, 0 < a := by
  by_cases small : n ≤ 4
  · interval_cases n
    · exact ⟨[], rfl, rfl, by simp⟩
    all_goals exact ⟨[_], rfl, rfl, by simp⟩
  obtain ⟨L, sum, prod, pos⟩ := parts (n - 3)
  have sh := shift (n - 3) (by omega)
  rw [show n - 3 + 3 = n by omega] at sh
  exact ⟨3 :: L, by simp only [List.sum_cons, sum]; omega, by simp [prod, sh],
    by simpa using pos⟩
termination_by n
decreasing_by omega

-- A section of the part map selects one vertex of each clique. Every section gives a
-- maximal independent set, and the selected vertices recover the section.
private lemma section_count {V I : Type*} [Fintype I] (U : I → Type*)
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (e : V ≃ Sigma U) :
    maxIndepSetCount (((⊤ : SimpleGraph I).comap fun v => (e v).1)ᶜ) = ∏ i, Fintype.card (U i) := by
  classical
  let c (v : V) := (e v).1
  let G := ((⊤ : SimpleGraph I).comap c)ᶜ
  let vertex (f : ∀ i, U i) (i) := e.symm ⟨i, f i⟩
  have label (f : ∀ i, U i) (i) : c (vertex f i) = i := by simp [c, vertex]
  have belongs (f : ∀ i, U i) : Maximal G.IsIndepSet (Set.range (vertex f)) := by
    apply (maximal_iff _ _).mpr
    constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne h
      have diff : i ≠ j := fun eq => ne (congrArg (vertex f) eq)
      exact h.2 (by change c _ ≠ c _; simpa only [label] using diff)
    · intro v miss
      refine ⟨vertex f (c v), ⟨_, rfl⟩, ?_, ?_⟩
      · exact fun eq => miss ⟨_, eq.symm⟩
      · change ¬ c v ≠ c (vertex f (c v)); rw [label]; simp
  let toMIS (f : ∀ i, U i) : MIS G := ⟨_, belongs f⟩
  have inj : Function.Injective toMIS := by
    intro a b eq; funext i
    have sets := congrArg Subtype.val eq
    change Set.range (vertex a) = Set.range (vertex b) at sets
    obtain ⟨j, hj⟩ : vertex a i ∈ Set.range (vertex b) := sets ▸ ⟨i, rfl⟩
    have ji : j = i := (label b j).symm.trans ((congrArg c hj).trans (label a i))
    subst j
    have eq' : (⟨i, b i⟩ : Sigma U) = ⟨i, a i⟩ := e.symm.injective hj
    simpa using eq'.symm
  have sur : Function.Surjective toMIS := by
    intro S
    have intersects (i : I) : ∃ x ∈ S.val, c x = i := by
      obtain ⟨u⟩ := ‹∀ i, Nonempty (U i)› i
      let z := e.symm ⟨i, u⟩
      have hz : c z = i := by simp [c, z]
      by_cases mem : z ∈ S.val
      · exact ⟨z, mem, hz⟩
      · obtain ⟨x, hx, adj⟩ := ((maximal_iff _ _).mp S.property).2 z mem
        have eq : c z = c x := not_not.mp adj.2
        exact ⟨x, hx, eq.symm.trans hz⟩
    choose x hx lab using intersects
    let f (i : I) : U i := (lab i) ▸ (e (x i)).2
    have he (i : I) : vertex f i = x i := by
      apply e.injective; simp only [vertex, Equiv.apply_symm_apply]
      apply Sigma.ext (lab i).symm
      simp [f]
    refine ⟨f, Subtype.ext (Set.ext fun z => ?_)⟩
    change (∃ i, vertex f i = z) ↔ z ∈ S.val
    simp only [he]
    refine ⟨fun ⟨i, hi⟩ => hi ▸ hx i, fun mem => ⟨c z, ?_⟩⟩
    by_contra ne
    exact S.property.1 (hx _) mem ne ⟨ne, fun diff => diff (lab (c z))⟩
  have eq := Nat.card_congr (Equiv.ofBijective toMIS ⟨inj, sur⟩)
  change Nat.card (∀ i, U i) = maxIndepSetCount G at eq
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi] using eq.symm

private lemma clique_count_compl {V : Type*} (G : SimpleGraph V) :
    {S : Set V | Maximal G.IsClique S}.ncard = maxIndepSetCount Gᶜ := by
  unfold maxIndepSetCount; congr 1; ext S
  simp only [Set.mem_ofPred_eq, isMaximalIndepSet_iff, isIndepSet_compl, isMaximalClique_iff]

/-- **Maximal cliques in a complete multipartite graph.** For a finite family of nonempty
finite vertex parts, the number of maximal cliques in their complete multipartite graph is the
product of the sizes of the parts. For an empty family this product is one.

Source: D. R. Wood, *On the number of maximal independent sets in a graph*,
[sharpness examples after Theorem 1, p. 18](https://users.monash.edu/~davidwo/papers/MoonMoser-DMTCS.pdf#page=2), for the
attaining examples for $n\ge2$ in the complementary graphs. The formula for arbitrary nonempty
parts is derived here. -/
public theorem maximalClique_count_completeMultipartiteGraph {I : Type*} [Fintype I]
    (U : I → Type*) [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] :
    {S : Set (Sigma U) | Maximal (completeMultipartiteGraph U).IsClique S}.ncard =
      ∏ i, Fintype.card (U i) := by
  rw [clique_count_compl]; exact section_count U (Equiv.refl _)

private lemma attain {V : Type u} [Fintype V] : ∃ G : SimpleGraph V,
    maxIndepSetCount G = g (Fintype.card V) := by
  classical
  obtain ⟨L, sum, prod, pos⟩ := parts (Fintype.card V)
  let U (i : Fin L.length) := Fin L[i.val]
  have (i : Fin L.length) : Nonempty (U i) := ⟨⟨0, pos _ (List.getElem_mem _)⟩⟩
  let e : V ≃ Sigma U := Fintype.equivOfCardEq (by simp [U, Fin.sum_univ_getElem, sum])
  exact ⟨_, (section_count U e).trans (by simp [U, Fin.prod_univ_getElem, prod])⟩

/-- **Exact maximum number of maximal independent sets.** On any fixed finite vertex set of
size $n$, the greatest possible number of inclusion-maximal independent sets is $g(n)$, where
$g(0)=g(1)=1$ and, for $n\ge2$, the three cases $n\equiv0,1,2\pmod3$ give $3^{n/3}$,
$4\cdot3^{(n-4)/3}$, and $2\cdot3^{(n-2)/3}$ respectively.

Source: D. R. Wood, *On the number of maximal independent sets in a graph*,
[Theorem 1 and the sharpness examples, pp. 17–18](https://users.monash.edu/~davidwo/papers/MoonMoser-DMTCS.pdf#page=1),
attributing the upper bound and attaining examples for $n\ge2$ to Miller and Muller and,
independently, Moon and Moser. The empty and singleton cases are checked here. -/
public theorem isGreatest_maxIndepSetCount (V : Type*) [Fintype V] :
    IsGreatest (Set.range (maxIndepSetCount (V := V))) (moonMoserNumber (Fintype.card V)) := by
  rw [← value]; exact ⟨attain, fun _ ⟨G, eq⟩ => eq ▸ upper G⟩

/-- **Exact maximum number of maximal cliques.** On a fixed set of $n$ vertices the largest
number of inclusion-maximal cliques is $3^{n/3}$ if $n\equiv0\pmod3$,
$4\cdot3^{(n-4)/3}$ if $n\equiv1\pmod3$ and $n>1$, and $2\cdot3^{(n-2)/3}$ if
$n\equiv2\pmod3$. A single vertex has one maximal clique; on zero vertices the empty clique
is maximal.

Source: D. R. Wood, *On the number of maximal independent sets in a graph*,
[Theorem 1 and the following sharpness examples, pp. 17–18](https://users.monash.edu/~davidwo/papers/MoonMoser-DMTCS.pdf#page=1),
for the independent-set bound and attainment for $n\ge2$, attributed to Miller and Muller and,
independently, Moon and Moser. The clique statement follows here by graph complementation; the
empty and singleton cases are checked directly. -/
public theorem isGreatest_maximalClique_count (V : Type*) [Fintype V] :
    IsGreatest (Set.range fun G : SimpleGraph V => {S : Set V | Maximal G.IsClique S}.ncard)
      (moonMoserNumber (Fintype.card V)) := by
  simp_rw [clique_count_compl]
  change IsGreatest (Set.range (maxIndepSetCount ∘ (compl : SimpleGraph V → _))) _
  rw [compl_surjective.range_comp]
  exact isGreatest_maxIndepSetCount V

end SimpleGraph
