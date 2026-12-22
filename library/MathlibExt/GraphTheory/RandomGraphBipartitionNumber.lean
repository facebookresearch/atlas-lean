/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bipartition number of random graphs (Erdős Problem 807)

Erdős Problem 807: is `τ(G) = n - α(G)` almost surely for the random graph `G(n, 1/2)`, where `τ(G)`
is the least number of pairwise edge-disjoint complete bipartite graphs whose union is `G` and
`α(G)` is the independence number?
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import MathlibExt.Data.Finset.PowersetCardOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

namespace MathlibExt.GraphTheory.RandomGraphBipartitionNumberErdosProblem807Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #807, https://www.erdosproblems.com/807 (status
DISPROVED). UnsolvedMath record UM-30007044 (`EP-807`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`G(n, 1/2)` is the uniform distribution on the graphs on `Fin n`; "almost surely" is the proportion
of graphs with the property tending to `1`. Complete bipartite subgraphs have nonempty sides; the
empty graph has `τ = 0`.

We prove only the negation of convergence to one. For arbitrarily large `n`, choose `k` so that
between `1/8` and `1/4` independent `k`-sets are expected. On `k+1` vertices a cut (possibly
empty) is determined by one vertex's neighbourhood, so its probability is exactly that of
independence on `k` vertices. There are many more candidates of size `k+1`; a second moment
bound gives a cut with probability at least `1/2`. With probability at least `1/4` there is
such a cut and no independent `k`-set. A star decomposition off the cut then beats `n - α(G)`.
-/

/-- `H` is a complete bipartite graph with nonempty sides `L` and `R`: its edges are exactly the
pairs with one end in each side (vertices outside `L ∪ R` are isolated). -/
def IsCompleteBipartite {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ L R : Set V, Disjoint L R ∧ L.Nonempty ∧ R.Nonempty ∧
    ∀ u v, H.Adj u v ↔ (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)

/-- The bipartition number `τ(G)`: the least number of pairwise edge-disjoint complete bipartite
subgraphs of `G` whose union is `G`. -/
noncomputable def bipartitionNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ B : Fin k → SimpleGraph V, (∀ i, B i ≤ G ∧ IsCompleteBipartite (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i).edgeSet (B j).edgeSet) ∧ G.edgeSet = ⋃ i, (B i).edgeSet}

open Classical in
/-- The proportion of the graphs on `Fin n` (the uniform model `G(n, 1/2)`) with
`τ(G) = n - α(G)`. -/
noncomputable def bipartitionEqualityProportion (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun G : SimpleGraph (Fin n) => bipartitionNumber G = n - G.indepNum).card :
      ℝ) / Fintype.card (SimpleGraph (Fin n))

/-- Erdős Problem 807: almost surely `τ(G) = n - α(G)` for the random graph `G(n, 1/2)`, that is,
the proportion of graphs on `n` vertices with `τ(G) = n - α(G)` tends to `1`. -/
def bipartitionNumberAlmostSurelyEq : Prop :=
  Filter.Tendsto bipartitionEqualityProportion Filter.atTop (nhds 1)

open Finset SimpleGraph

variable {n k : ℕ}

-- We include the two constant colourings: they both produce the empty graph on S.
private def IsCut (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Prop, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ ¬ (c u ↔ c v)

-- Use one biclique on S and, for each vertex outside S, its star to S and to later
-- vertices outside S. Discard all pieces that have an empty side.
private lemma bound_of_cut {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (h : IsCut S G) :
    bipartitionNumber G ≤ n - S.card + 1 := by
  classical
  obtain ⟨c, hc⟩ := h
  let L : Option (Fin n) → Set (Fin n)
    | none => {u | u ∈ S ∧ c u}
    | some x => {x}
  let R : Option (Fin n) → Set (Fin n)
    | none => {u | u ∈ S ∧ ¬ c u}
    | some x => {v | x ∉ S ∧ G.Adj x v ∧ (v ∈ S ∨ x < v)}
  let B (i) := fromRel fun u v => u ∈ L i ∧ v ∈ R i
  have sub (i) {u v} (hl : u ∈ L i) (hr : v ∈ R i) : G.Adj u v := by
    cases i with
    | none => exact (hc _ hl.1 _ hr.1).mpr fun e => hr.2 (e.mp hl.2)
    | some x => exact (show u = x from hl).symm ▸ hr.2.1
  have adj (i u v) : (B i).Adj u v ↔
      (u ∈ L i ∧ v ∈ R i) ∨ (u ∈ R i ∧ v ∈ L i) := by
    simp only [B, fromRel_adj]
    constructor
    · rintro ⟨_, h'⟩; tauto
    · rintro (⟨hl, hr⟩ | ⟨hr, hl⟩)
      · exact ⟨(sub i hl hr).ne, Or.inl ⟨hl, hr⟩⟩
      · exact ⟨(sub i hl hr).ne.symm, Or.inr ⟨hl, hr⟩⟩
  have unique (i j u v) (hi : (B i).Adj u v) (hj : (B j).Adj u v) : i = j := by
    rw [adj] at hi hj
    cases i <;> cases j <;> simp only [L, R, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi hj <;>
      grind
  have cover (u v) (huv : G.Adj u v) : ∃ i, (B i).Adj u v := by
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · refine ⟨none, (adj none u v).mpr ?_⟩
        have := (hc _ hu _ hv).mp huv
        simp only [L, R, Set.mem_ofPred_eq]
        tauto
      · exact ⟨some v, (adj (some v) u v).mpr (.inr ⟨⟨hv, huv.symm, .inl hu⟩, rfl⟩)⟩
    · by_cases hv : v ∈ S ∨ u < v
      · exact ⟨some u, (adj (some u) u v).mpr (.inl ⟨rfl, hu, huv, hv⟩)⟩
      · push Not at hv
        exact ⟨some v, (adj (some v) u v).mpr
          (.inr ⟨⟨hv.1, huv.symm, .inr (lt_of_le_of_ne hv.2 huv.ne.symm)⟩, rfl⟩)⟩
  let I := univ.filter fun i => (L i).Nonempty ∧ (R i).Nonempty
  let f := I.equivFin.symm
  have hI : I ⊆ insert none (Sᶜ.image some) := by
    rintro (_ | x) hi
    · exact mem_insert_self ..
    obtain ⟨v, hv⟩ := (mem_filter.mp hi).2.2
    exact mem_insert_of_mem (mem_image.mpr ⟨x, mem_compl.mpr hv.1, rfl⟩)
  have size : I.card ≤ n - S.card + 1 := by
    refine (card_le_card hI).trans ((card_insert_le ..).trans ?_)
    simpa [card_compl] using Nat.add_le_add_right (card_image_le (f := some) (s := Sᶜ)) 1
  apply le_trans _ size
  apply Nat.sInf_le
  refine ⟨fun a => B (f a), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨hl, hr⟩ := (mem_filter.mp (f a).property).2
    refine ⟨?_, L (f a), R (f a), Set.disjoint_left.mpr ?_, hl, hr, adj _⟩
    · intro u v huv
      rcases (adj _ _ _).mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact sub _ hu hv
      · exact (sub _ hv hu).symm
    · exact fun _ hu hv => (sub _ hu hv).ne rfl
  · intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro ⟨u, v⟩ ha hb
    exact hab (f.injective (Subtype.ext (unique _ _ _ _ ha hb)))
  · ext ⟨u, v⟩
    rw [Set.mem_iUnion]
    constructor
    · intro he
      obtain ⟨i, hi⟩ := cover u v he
      have hm : i ∈ I := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases (adj _ _ _).mp hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
      obtain ⟨a, ha⟩ := f.surjective ⟨i, hm⟩
      refine ⟨a, ?_⟩
      change (B (f a)).Adj u v
      rw [ha]
      exact hi
    · rintro ⟨a, ha⟩
      rcases (adj (f a) u v).mp ha with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact sub _ hu hv
      · exact (sub _ hv hu).symm

private def pairs (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e => e.toFinset ⊆ S

private lemma mem_pairs {S : Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ pairs S ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  simp only [pairs, mem_filter, mem_edgeFinset, mem_edgeSet, top_adj, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff]

private lemma card_pairs (S : Finset (Fin n)) : (pairs S).card = S.card.choose 2 := by
  unfold pairs
  rw [card_filter_edgeFinset_toFinset_subset, edgeFinset_card, ← Nat.card_eq_fintype_card,
    induce_top, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]
  simp

-- If all the edges in F are determined by the other edges, we get one factor of
-- two in the denominator for each edge in F.
private lemma count_forced (A : Finset (SimpleGraph (Fin n))) (F : Finset (Sym2 (Fin n)))
    (hF : F ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    (h : ∀ G ∈ A, ∀ H ∈ A, (∀ u v, s(u, v) ∉ F → (G.Adj u v ↔ H.Adj u v)) → G = H) :
    A.card * 2 ^ F.card ≤ Fintype.card (SimpleGraph (Fin n)) := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hA : A.card ≤ (E \ F).powerset.card := by
    apply card_le_card_of_injOn (fun G => G.edgeFinset \ F)
    · exact fun G _ => mem_powerset.mpr (sdiff_subset_sdiff_left _ (edgeFinset_mono le_top))
    intro G hG H hH e
    apply h G hG H hH
    intro u v hu
    simpa [hu] using Finset.ext_iff.mp e s(u, v)
  have hE : E.powerset.card ≤ Fintype.card (SimpleGraph (Fin n)) := by
    rw [← card_univ]
    apply card_le_card_of_surjOn (fun G => G.edgeFinset)
    intro t ht
    have htE : t ⊆ E := mem_powerset.mp ht
    refine ⟨fromEdgeSet ↑t, mem_univ _, ?_⟩
    ext ⟨u, v⟩
    simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, SetLike.mem_coe,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff, and_iff_left_iff_imp]
    exact fun he => (show (⊤ : SimpleGraph (Fin n)).Adj u v from
      mem_edgeFinset.mp (htE he)).ne
  rw [card_powerset, card_sdiff_of_subset hF] at hA
  rw [card_powerset] at hE
  refine (Nat.mul_le_mul_right _ hA).trans ?_
  rw [← pow_add, Nat.sub_add_cancel (card_le_card hF)]
  exact hE

open Classical in
private noncomputable def cuts (S : Finset (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (IsCut S)

-- The freely chosen edges incident to a pivot specify both sides. Save the old
-- values of the remaining internal edges to get an injection from all graphs.
private lemma count_cuts_ge {S : Finset (Fin n)} (hS : S.card = k + 1) :
    Fintype.card (SimpleGraph (Fin n)) ≤ (cuts S).card * 2 ^ (k.choose 2) := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let F := pairs (S.erase a)
  let complete (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := {
    Adj u v := if u ∈ S ∧ v ∈ S then ¬ (G.Adj a u ↔ G.Adj a v) else G.Adj u v
    symm := ⟨fun u v => by
      simp only [and_comm (a := v ∈ S), adj_comm (u := v) (v := u),
        iff_comm (a := G.Adj a v) (b := G.Adj a u), imp_self]⟩
    loopless := ⟨fun u => by simp⟩ }
  have off (G : SimpleGraph (Fin n)) (u v) (he : s(u, v) ∉ F) :
      (complete G).Adj u v ↔ G.Adj u v := by
    simp only [complete]
    split
    · simp only [F, mem_pairs, mem_erase] at he
      by_cases hu : u = a
      · subst u; simp
      by_cases hv : v = a
      · subst v; simp [adj_comm]
      have : u = v := by tauto
      subst v; simp
    · rfl
  have hF : F.card = k.choose 2 := by simp [F, card_pairs, card_erase_of_mem ha, hS]
  rw [← card_univ, ← hF, ← card_powerset, ← card_product]
  apply card_le_card_of_injOn (fun G => (complete G, G.edgeFinset ∩ F))
  · intro G _
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, G.Adj a, ?_⟩,
      mem_powerset.mpr inter_subset_right⟩
    intro u hu v hv
    simp [complete, hu, hv]
  intro G _ H _ h
  obtain ⟨hc, hf⟩ := Prod.mk.inj h
  ext u v
  by_cases he : s(u, v) ∈ F
  · simpa [he] using Finset.ext_iff.mp hf s(u, v)
  · rw [← off G _ _ he, ← off H _ _ he, hc]

private lemma pivot_adj {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (h : G ∈ cuts S)
    {a u v} (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    G.Adj u v ↔ ¬ (G.Adj a u ↔ G.Adj a v) := by
  classical
  obtain ⟨c, hc⟩ := (mem_filter.mp h).2
  rw [hc u hu v hv, hc a ha u hu, hc a ha v hv]
  tauto

private def weight (j : ℕ) : ℕ := 2 ^ ((j - 1).choose 2)

-- Use a common pivot whenever possible, so neither pivot star is forced. The
-- repeated constraints are exactly the pairs in the overlap off the pivot.
open Classical in
private lemma count_cuts_inter {S T : Finset (Fin n)} (hS : S.card = k + 1)
    (hT : T.card = k + 1) :
    (cuts S ∩ cuts T).card * (2 ^ (k.choose 2)) ^ 2 ≤
      Fintype.card (SimpleGraph (Fin n)) * weight (T ∩ S).card := by
  obtain ⟨a, b, ha, hb, ha', hb', he⟩ : ∃ a b, a ∈ S ∧ b ∈ T ∧ a ∉ T.erase b ∧ b ∉ S.erase a ∧
      (S.erase a ∩ T.erase b).card = (T ∩ S).card - 1 := by
    by_cases h : (T ∩ S).Nonempty
    · obtain ⟨a, ha⟩ := h
      have e : S.erase a ∩ T.erase a = (T ∩ S).erase a := by ext; simp; tauto
      exact ⟨a, a, (mem_inter.mp ha).2, (mem_inter.mp ha).1, notMem_erase _ _,
        notMem_erase _ _, by rw [e, card_erase_of_mem ha]⟩
    · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < T.card by omega)
      have e : S.erase a ∩ T.erase b = ∅ := eq_empty_of_forall_notMem fun x hx =>
        h ⟨x, mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).2,
          mem_of_mem_erase (mem_inter.mp hx).1⟩⟩
      exact ⟨a, b, ha, hb, fun p => h ⟨a, mem_inter.mpr ⟨mem_of_mem_erase p, ha⟩⟩,
        fun p => h ⟨b, mem_inter.mpr ⟨hb, mem_of_mem_erase p⟩⟩,
        by simp [e, not_nonempty_iff_eq_empty.mp h]⟩
  let F := pairs (S.erase a) ∪ pairs (T.erase b)
  have forced : (cuts S ∩ cuts T).card * 2 ^ F.card ≤ Fintype.card (SimpleGraph (Fin n)) := by
    apply count_forced _ F (union_subset (filter_subset ..) (filter_subset ..))
    intro G hG H hH h
    obtain ⟨gs, gt⟩ := mem_inter.mp hG
    obtain ⟨hs, ht⟩ := mem_inter.mp hH
    have pa (x) := h a x (by simp [F, mem_pairs, ha'])
    have pb (x) := h b x (by simp [F, mem_pairs, hb'])
    ext u v
    by_cases hf : s(u, v) ∈ F
    · simp only [F, mem_union, mem_pairs, mem_erase] at hf
      rcases hf with ⟨_, ⟨_, hu⟩, _, hv⟩ | ⟨_, ⟨_, hu⟩, _, hv⟩
      · rw [pivot_adj gs ha hu hv, pivot_adj hs ha hu hv, pa, pa]
      · rw [pivot_adj gt hb hu hv, pivot_adj ht hb hu hv, pb, pb]
    · exact h u v hf
  have common : pairs (S.erase a) ∩ pairs (T.erase b) = pairs (S.erase a ∩ T.erase b) := by
    ext e; simp only [pairs, mem_inter, mem_filter, subset_inter_iff]; tauto
  have size := card_union_add_card_inter (pairs (S.erase a)) (pairs (T.erase b))
  rw [common, card_pairs, he, card_pairs, card_pairs, card_erase_of_mem ha,
    card_erase_of_mem hb, hS, hT, Nat.add_sub_cancel] at size
  rw [sq, ← pow_add, ← size, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ forced

-- Cauchy-Schwarz for the number of events containing a point, with denominators
-- cleared. It suffices to control the sum of joint counts in each row.
private lemma half_of_second_moment {ι Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (I : Finset ι) (A : ι → Finset Ω) (d : ℕ) (hi : 0 < I.card)
    (first : ∀ i ∈ I, Fintype.card Ω ≤ (A i).card * d)
    (second : ∀ i ∈ I, (∑ j ∈ I, (A i ∩ A j).card) * d ^ 2 ≤ Fintype.card Ω * (2 * I.card)) :
    Fintype.card Ω ≤ 2 * (I.biUnion A).card := by
  let U := I.biUnion A
  let f (x : Ω) := ∑ i ∈ I, if x ∈ A i then 1 else 0
  have hsub {i} (hi : i ∈ I) : A i ⊆ U := fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
  have h₁ : I.card * Fintype.card Ω ≤ (∑ x ∈ U, f x) * d := by
    unfold f
    rw [sum_comm, sum_mul, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i h => ?_
    have e : U.filter (· ∈ A i) = A i := by
      ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub h hx
    simpa only [sum_boole, Nat.cast_id, e] using first i h
  have h₂ : (∑ x ∈ U, f x ^ 2) * d ^ 2 ≤ I.card * (Fintype.card Ω * (2 * I.card)) := by
    have eq : (∑ x ∈ U, f x ^ 2) = ∑ i ∈ I, ∑ j ∈ I, (A i ∩ A j).card := by
      unfold f
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have e : U.filter (fun x => x ∈ A i ∧ x ∈ A j) = A i ∩ A j := by
        ext x; simp only [mem_filter, mem_inter, and_iff_right_iff_imp]
        exact fun hx => hsub hi hx.1
      simp [mul_ite, ← ite_and, sum_boole, e]
    rw [eq, sum_mul, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum second
  have cs := sq_sum_le_card_mul_sum_sq (s := U) (f := f)
  rw [Nat.cast_id] at cs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < I.card ^ 2 * Fintype.card Ω by positivity)
  calc
    _ = (I.card * Fintype.card Ω) ^ 2 := by ring
    _ ≤ ((∑ x ∈ U, f x) * d) ^ 2 := Nat.pow_le_pow_left h₁ _
    _ ≤ (U.card * ∑ x ∈ U, f x ^ 2) * d ^ 2 := by rw [mul_pow]; gcongr
    _ ≤ U.card * (I.card * (Fintype.card Ω * (2 * I.card))) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ = _ := by unfold U; ring

-- The sum over all T with fixed overlap j has a combinatorial factor and a
-- correlation factor. For small j, use the cost of including j specified vertices.
private lemma small_overlap {s j m : ℕ} (hj : 0 < j) (hjs : j ≤ s) (hjm : j ≤ 4 * m)
    (hn : s ^ 3 * 2 ^ (2 * m) ≤ n - s) :
    s * (s.choose j * (n - s).choose (s - j) * weight j) ≤ n.choose s := by
  have hsp : 0 < s := by omega
  have hdec : (s ^ 3 * 2 ^ (2 * m)) ^ j ≤ n.descFactorial j :=
    (Nat.pow_le_pow_left (by omega : s ^ 3 * 2 ^ (2 * m) ≤ n + 1 - j) j).trans
      (Nat.pow_sub_le_descFactorial n j)
  have hw : weight j ≤ (2 ^ (2 * m)) ^ j := by
    rw [weight, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul (show j - 1 ≤ 4 * m by omega) (show j - 1 - 1 ≤ j by omega)
    rw [show 4 * m * j = 2 * (2 * m * j) by ring] at h
    omega
  have hp : 0 < (s ^ 3 * 2 ^ (2 * m)) ^ j := by positivity
  apply Nat.le_of_mul_le_mul_right _ (hp.trans_le hdec)
  calc
    _ ≤ (s * s.choose j * weight j) * ((n - j).choose (s - j) * n.descFactorial j) := by
      rw [show s * (s.choose j * (n - s).choose (s - j) * weight j) * n.descFactorial j =
        (s * s.choose j * weight j) * ((n - s).choose (s - j) * n.descFactorial j) by ring]
      gcongr
    _ = n.choose s * (s * s.choose j * s.descFactorial j * weight j) := by
      have e : (n - j).choose (s - j) * n.descFactorial j = n.choose s * s.descFactorial j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          mul_left_comm _ j.factorial (s.choose j), Nat.choose_mul hjs]
        ring
      rw [e]; ring
    _ ≤ n.choose s * (s ^ j * s ^ j * s ^ j * (2 ^ (2 * m)) ^ j) := by
      gcongr
      · exact Nat.le_self_pow hj.ne' s
      · exact Nat.choose_le_pow _ _
      · exact Nat.descFactorial_le_pow _ _
    _ = n.choose s * (s ^ 3 * 2 ^ (2 * m)) ^ j := by
      rw [mul_pow, pow_right_comm s 3 j]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hdec

-- For large j, instead encode the s-j deleted and s-j added vertices. Relative
-- to the diagonal, the loss of forced pairs pays for all these choices.
private lemma large_overlap {s j m : ℕ} (hs : s = 8 * m + 2) (hj : 4 * m < j) (hjs : j ≤ s)
    (hn : s * n ≤ 2 ^ (6 * m)) (hd : s * weight s ≤ n.choose s) :
    s * (s.choose j * (n - s).choose (s - j) * weight j) ≤ n.choose s := by
  have he : 6 * m * (s - j) + (j - 1).choose 2 ≤ (s - 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    have h : 2 * (6 * m * (s - j)) + (j - 1) * (j - 1 - 1) ≤ (s - 1) * (s - 1 - 1) := by
      by_cases hj' : j = 1
      · have : m = 0 := by omega
        simp [hj', this]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ j)
      rw [show s - 1 = 8 * m + 1 by omega, Nat.add_sub_cancel,
        show j - 1 = r + 1 by omega, Nat.add_sub_cancel]
      have e : 8 * m = (s - j) + r := by omega
      have hmul := Nat.mul_le_mul_left (s - j) (show 12 * m ≤ 8 * m + (r + 1) by omega)
      rw [e] at hmul ⊢
      nlinarith
    omega
  refine le_trans (Nat.mul_le_mul_left s ?_) hd
  calc
    _ ≤ (s * n) ^ (s - j) * weight j := by
      rw [← Nat.choose_symm hjs, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_pow ..)
        ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)))
    _ ≤ (2 ^ (6 * m)) ^ (s - j) * weight j := by gcongr
    _ ≤ weight s := by
      rw [weight, weight, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) he

private lemma row_bound {s m : ℕ} (hs : s = 8 * m + 2) (hn : s ^ 3 * 2 ^ (2 * m) ≤ n - s)
    (hn' : s * n ≤ 2 ^ (6 * m)) (hd : s * weight s ≤ n.choose s)
    {S : Finset (Fin n)} (hS : S.card = s) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard s, weight (T ∩ S).card) ≤ 2 * n.choose s := by
  let F := (univ : Finset (Fin n)).powersetCard s
  let b (j : ℕ) := s.choose j * (n - s).choose (s - j) * weight j
  have hsum : (∑ T ∈ F, weight (T ∩ S).card) = ∑ j ∈ range (s + 1), b j := by
    rw [← sum_fiberwise_of_maps_to (g := fun T => (T ∩ S).card) (t := range (s + 1))
      (fun T (_ : T ∈ F) => mem_range.mpr (Nat.lt_succ_of_le
        (hS ▸ card_le_card (inter_subset_right : T ∩ S ⊆ S))))]
    apply sum_congr rfl
    intro j hj
    trans ∑ _ ∈ F.filter (fun T => (T ∩ S).card = j), weight j
    · exact sum_congr rfl fun T h => congrArg weight (mem_filter.mp h).2
    · rw [sum_const, smul_eq_mul, card_filter_powersetCard_inter_eq_choose (subset_univ S)
        (Nat.le_of_lt_succ (mem_range.mp hj)), hS, card_univ, Fintype.card_fin]
  have htail : (∑ j ∈ range s, b (j + 1)) ≤ n.choose s := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    rw [mul_sum]
    refine le_trans (b := ∑ _j ∈ range s, n.choose s) ?_ (by simp)
    apply sum_le_sum
    intro j hj
    have hjs : j + 1 ≤ s := mem_range.mp hj
    rcases le_or_gt (j + 1) (4 * m) with h | h
    · exact small_overlap (Nat.succ_pos _) hjs h hn
    · exact large_overlap hs h hjs hn' hd
  have hzero : b 0 ≤ n.choose s := by
    simpa [b, weight] using Nat.choose_le_choose s (Nat.sub_le n s)
  rw [hsum, sum_range_succ', two_mul]
  exact Nat.add_le_add htail hzero

-- Exponential room for the polynomial losses in the two overlap estimates.
private lemma room {m : ℕ} (hm : 64 ≤ m) : 16 * (8 * m + 2) ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    have h : 16 * (8 * (m + 1) + 2) ^ 3 ≤ 16 * (8 * m + 2) ^ 3 * 2 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      gcongr <;> decide
    exact h.trans (Nat.mul_le_mul_right _ ih)

-- Stop at the first n for which the expected number of independent k-sets is at
-- least 1/8. It is at most 1/4 there, but the expected number of (k+1)-cuts is
-- larger by the factor (n-k)/(k+1).
private lemma parameters {m : ℕ} (hm : 64 ≤ m) (hk : k = 8 * m + 1) :
    ∃ n ≥ m, k + 1 ≤ n ∧ 4 * n.choose k ≤ 2 ^ (k.choose 2) ∧
      (k + 1) ^ 3 * 2 ^ (2 * m) ≤ n - (k + 1) ∧ (k + 1) * n ≤ 2 ^ (6 * m) ∧
      (k + 1) * weight (k + 1) ≤ n.choose (k + 1) := by
  have hr : 16 * (k + 1) ^ 3 ≤ 2 ^ m := by rw [hk]; exact room hm
  have hp : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have he : k.choose 2 = 4 * m * k := by
    rw [Nat.choose_two_right, show k - 1 = 8 * m by omega,
      show k * (8 * m) = 4 * m * k * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  have hu : 2 ^ (k.choose 2) ≤ (2 ^ (5 * m)).choose k := by
    rw [he, pow_mul]
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)) ?_
    rw [← mul_pow]
    apply le_trans _ (Nat.pow_sub_le_descFactorial _ _)
    apply Nat.pow_le_pow_left
    have hh := Nat.mul_le_mul_right (2 ^ (4 * m)) (show 2 * k ≤ 2 ^ m by omega)
    rw [← pow_add, show m + 4 * m = 5 * m by omega, mul_assoc] at hh
    have h1 := Nat.le_mul_of_pos_right k (show 0 < 2 ^ (4 * m) by positivity)
    omega
  have hex : ∃ n : ℕ, 2 ^ (k.choose 2) ≤ 8 * n.choose k := ⟨2 ^ (5 * m), by omega⟩
  let n := Nat.find hex
  have hn : 2 ^ (k.choose 2) ≤ 8 * n.choose k := Nat.find_spec hex
  have hhi : n ≤ 2 ^ (5 * m) := Nat.find_min' hex (by omega)
  have hlo : 2 ^ (3 * m) < n := by
    by_contra! h
    have h1 : 2 ^ (4 * m * k) ≤ 2 ^ (3 + 3 * m * k) := by
      rw [← he, pow_add, pow_mul 2 (3 * m)]
      exact hn.trans (Nat.mul_le_mul_left 8 ((Nat.choose_le_pow ..).trans
        (Nat.pow_le_pow_left h k)))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    nlinarith
  have hbig := Nat.mul_le_mul_right (2 ^ (2 * m)) hr
  rw [mul_assoc, ← pow_add, show m + 2 * m = 3 * m by omega] at hbig
  have hpad : (k + 1) ^ 3 ≤ (k + 1) ^ 3 * 2 ^ (2 * m) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hsq : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨n, by omega, by omega, ?_, by omega, ?_, ?_⟩
  · have hprev : 8 * (n - 1).choose k < 2 ^ (k.choose 2) :=
      lt_of_not_ge (Nat.find_min hex (show n - 1 < n by omega))
    have e := Nat.choose_mul_succ_eq (n - 1) k
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at e
    have hle : n.choose k ≤ 2 * (n - 1).choose k := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n - k by omega)
      rw [← e, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · refine (Nat.mul_le_mul (show k + 1 ≤ 2 ^ m by omega) hhi).trans ?_
    rw [← pow_add, show m + 5 * m = 6 * m by omega]
  · rw [weight, Nat.add_sub_cancel]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    calc
      _ ≤ (k + 1) * (8 * n.choose k) * (k + 1) := by gcongr
      _ = n.choose k * (8 * (k + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

open Classical in
private lemma few_independent (h : 4 * n.choose k ≤ 2 ^ (k.choose 2)) :
    4 * (univ.filter fun G : SimpleGraph (Fin n) => k ≤ G.indepNum).card ≤
      Fintype.card (SimpleGraph (Fin n)) := by
  let I := (univ : Finset (Fin n)).powersetCard k
  let A (S : Finset (Fin n)) := univ.filter fun G : SimpleGraph (Fin n) => G.IsIndepSet S
  have cover : (univ.filter fun G : SimpleGraph (Fin n) => k ≤ G.indepNum) ⊆ I.biUnion A := by
    intro G hG
    obtain ⟨T, ht⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨hi, he⟩ := (G.isNIndepSet_iff ..).mp ht
    obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (show k ≤ T.card by
      rw [he]; exact (mem_filter.mp hG).2)
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, fun _ hu _ hv => hi (hs hu) (hs hv)⟩⟩
  have count (S) (hs : S ∈ I) : (A S).card * 2 ^ (k.choose 2) ≤
      Fintype.card (SimpleGraph (Fin n)) := by
    rw [← (mem_powersetCard.mp hs).2, ← card_pairs]
    apply count_forced _ (pairs S) (filter_subset ..)
    intro G hg H hh off
    ext u v
    by_cases e : s(u, v) ∈ pairs S
    · obtain ⟨hne, hu, hv⟩ := mem_pairs.mp e
      exact iff_of_false ((mem_filter.mp hg).2 hu hv hne) ((mem_filter.mp hh).2 hu hv hne)
    · exact off u v e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (k.choose 2) by positivity)
  rw [mul_assoc]
  calc
    _ ≤ 4 * ((∑ S ∈ I, (A S).card) * 2 ^ (k.choose 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le))
    _ ≤ 4 * (∑ _S ∈ I, Fintype.card (SimpleGraph (Fin n))) := by
      rw [sum_mul]; exact Nat.mul_le_mul_left _ (sum_le_sum count)
    _ = Fintype.card (SimpleGraph (Fin n)) * (4 * n.choose k) := by simp [I]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

private lemma proportion_le {m : ℕ} (hk : k = 8 * m + 1) (hkn : k + 1 ≤ n)
    (h : 4 * n.choose k ≤ 2 ^ (k.choose 2)) (hn : (k + 1) ^ 3 * 2 ^ (2 * m) ≤ n - (k + 1))
    (hn' : (k + 1) * n ≤ 2 ^ (6 * m)) (hd : (k + 1) * weight (k + 1) ≤ n.choose (k + 1)) :
    bipartitionEqualityProportion n ≤ 3 / 4 := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard (k + 1)
  let E := univ.filter fun G : SimpleGraph (Fin n) => bipartitionNumber G = n - G.indepNum
  let B := univ.filter fun G : SimpleGraph (Fin n) => k ≤ G.indepNum
  have hI : I.card = n.choose (k + 1) := by simp [I]
  have many : Fintype.card (SimpleGraph (Fin n)) ≤ 2 * (I.biUnion cuts).card := by
    apply half_of_second_moment I cuts (2 ^ (k.choose 2)) (hI.symm ▸ Nat.choose_pos hkn)
    · exact fun S hS => count_cuts_ge (mem_powersetCard.mp hS).2
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    rw [sum_mul, hI]
    refine le_trans (b := ∑ T ∈ I, Fintype.card (SimpleGraph (Fin n)) * weight (T ∩ S).card) ?_ ?_
    · exact sum_le_sum fun T hT => count_cuts_inter hs (mem_powersetCard.mp hT).2
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (row_bound (by omega) hn hn' hd hs)
  have sub : E ∩ I.biUnion cuts ⊆ B := by
    intro G hG
    obtain ⟨hE, hC⟩ := mem_inter.mp hG
    obtain ⟨S, hs, hg⟩ := mem_biUnion.mp hC
    have hb := bound_of_cut (S := S) (G := G) (mem_filter.mp hg).2
    rw [(mem_filter.mp hE).2, (mem_powersetCard.mp hs).2] at hb
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have few : 4 * B.card ≤ Fintype.card (SimpleGraph (Fin n)) := few_independent h
  have bound : 4 * E.card ≤ 3 * Fintype.card (SimpleGraph (Fin n)) := by
    have := card_le_card sub
    have := card_union_add_card_inter E (I.biUnion cuts)
    have := card_le_univ (E ∪ I.biUnion cuts)
    omega
  have realBound : 4 * (E.card : ℝ) ≤ 3 * Fintype.card (SimpleGraph (Fin n)) :=
    by exact_mod_cast bound
  change (E.card : ℝ) / Fintype.card (SimpleGraph (Fin n)) ≤ _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/--
Resolved false: Alon showed that for `n` in a set of density 1 the random graph `G(n, 1/2)` has
`τ(G) ≤ n - α(G) - 1` with high probability, so the proportion with equality tends to `0` along
those `n`; Alon, Bohman and Huang (Theorem 1.1) improved this to `τ(G) ≤ n - (1 + c) α(G)`.
erdosproblems.com/807 lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem
#807, https://www.erdosproblems.com/807 (status DISPROVED); resolution: N. Alon, Bipartite
decomposition of random graphs, J. Combin. Theory Ser. B 113 (2015), 220-235; N. Alon, T. Bohman and
H. Huang, More on the bipartite decomposition of random graphs, J. Graph Theory 84 (2017), 45-52,
arXiv:1409.6165, Alon: for n in a set of density 1, τ(G) ≤ n - α(G) - 1 whp; Alon-Bohman-Huang
Theorem 1.1: τ(G) ≤ n - (1 + c) α(G) whp, https://arxiv.org/abs/1409.6165.
-/
public theorem bipartitionNumberAlmostSurelyEq_refuted : ¬ bipartitionNumberAlmostSurelyEq := by
  intro h
  unfold bipartitionNumberAlmostSurelyEq at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.eventually_const_lt (by norm_num : (3 : ℝ) / 4 < 1))
  let m := max 64 N
  obtain ⟨n, hnm, hkn, h₁, h₂, h₃, h₄⟩ := parameters (m := m) (le_max_left ..) rfl
  exact (hN n ((le_max_right 64 N).trans hnm)).not_ge (proportion_le rfl hkn h₁ h₂ h₃ h₄)

end MathlibExt.GraphTheory.RandomGraphBipartitionNumberErdosProblem807Wanted
