/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.BoundedColoring
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace SimpleGraph

variable {V : Type*}

-- A spanning graph below a fixed graph amounts to an arbitrary subset of its edges.
private def belowEquiv (H : SimpleGraph V) : {G : SimpleGraph V // G ≤ H} ≃ Set H.edgeSet where
  toFun G := Subtype.val ⁻¹' G.val.edgeSet
  invFun S := ⟨fromEdgeSet (Subtype.val '' S), (fromEdgeSet_le H).mpr fun _ he => by
    obtain ⟨e, _, rfl⟩ := he.1
    exact e.property⟩
  left_inv G := by
    apply Subtype.ext
    change fromEdgeSet (Subtype.val '' (Subtype.val ⁻¹' G.val.edgeSet : Set H.edgeSet)) = G.val
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_self_of_subset_left (edgeSet_mono G.property), fromEdgeSet_edgeSet]
  right_inv S := by
    ext e
    change e.val ∈ (fromEdgeSet (Subtype.val '' S)).edgeSet ↔ e ∈ S
    simp [edgeSet_fromEdgeSet, H.not_isDiag_of_mem_edgeSet e.property]

private theorem card_below [Finite V] (H : SimpleGraph V) :
    Nat.card {G : SimpleGraph V // G ≤ H} = 2 ^ Nat.card H.edgeSet := by
  classical
  let instV := Fintype.ofFinite V
  rw [Nat.card_congr (belowEquiv H), Nat.card_eq_fintype_card, Fintype.card_set,
    Nat.card_eq_fintype_card]

private theorem count_graphs [Fintype V] :
    Nat.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  classical
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (fun G : SimpleGraph V => le_top (a := G))),
    card_below, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]

-- Specifying an independent vertex set fixes all internal edge bits to zero.
private theorem count_independent [Fintype V] (S : Finset V) :
    Nat.card {G : SimpleGraph V // G.IsIndepSet S} =
      2 ^ ((Fintype.card V).choose 2 - S.card.choose 2) := by
  classical
  let i : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let K := (⊤ : SimpleGraph S).map i
  have he (G : SimpleGraph V) : G.IsIndepSet S ↔ G ≤ ⊤ \ K := by
    constructor
    · intro h a b hab
      refine ⟨hab.ne, ?_⟩
      rintro ⟨_, x, y, _, rfl, rfl⟩
      exact h x.property y.property hab.ne hab
    · intro h a ha b hb hne hab
      exact (h hab).2 ⟨hne, ⟨a, ha⟩, ⟨b, hb⟩, fun q => hne (Subtype.mk.inj q), rfl, rfl⟩
  have hc : K.edgeFinset.card = S.card.choose 2 := by
    rw [card_edgeFinset_map i, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), card_below, Nat.card_eq_fintype_card,
    card_edgeSet, edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono le_top),
    card_edgeFinset_top_eq_card_choose_two, hc]

open scoped Classical in
/-- **Expected number of independent sets of a given size.** For a uniformly random labeled
simple graph on a finite set of $n$ vertices and any nonnegative integer $t$, the expected number
of independent sets of size $t$ is $\binom nt/2^{\binom t2}$. This includes $t=0$ and $t>n$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, independent-set expectation before Lemma 3.1)][heckelPanagiotou2024].
The finite counting proof includes the empty and infeasible sizes. -/
public theorem mean_independent_set_count [Fintype V] (t : ℕ) :
    (∑ G : SimpleGraph V, (Nat.card {S : Finset V // G.IsNIndepSet t S} : ℝ)) /
        Nat.card (SimpleGraph V) = (Fintype.card V).choose t / (2 : ℝ) ^ t.choose 2 := by
  classical
  let A := {S : Finset V // S.card = t}
  have he (G : SimpleGraph V) : {S : Finset V // G.IsNIndepSet t S} ≃
      {s : A // G.IsIndepSet s.val} :=
    ⟨fun s => ⟨⟨s.val, s.property.card_eq⟩, s.property.isIndepSet⟩,
      fun s => ⟨s.val.val, ⟨s.property, s.val.property⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have h (G : SimpleGraph V) := Nat.card_congr (he G)
  have hsum : (∑ G : SimpleGraph V, Nat.card {S : Finset V // G.IsNIndepSet t S}) =
      (Fintype.card V).choose t * 2 ^ ((Fintype.card V).choose 2 - t.choose 2) := by
    simp_rw [h]
    trans ∑ s : A, Nat.card {G : SimpleGraph V // G.IsIndepSet s.val}
    · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      rw [Finset.sum_comm]
    · have hs (s : A) : s.val.card = t := s.property
      simp only [count_independent, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [A, Fintype.card_finset_len]
  rw [← Nat.cast_sum, hsum, count_graphs]
  by_cases ht : t ≤ Fintype.card V
  · have hk := Nat.choose_le_choose 2 ht
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity)
      (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]

open scoped Classical in
private theorem count_as_sum {α : Type*} [Fintype α] (p : α → Prop) :
    Nat.card {a : α // p a} = ∑ a, if p a then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

open scoped Classical in
/-- **Finite lower-tail transfer for bounded coloring.** Let $G$ be a uniformly random graph on a
finite set of $n$ vertices. Let $t,d$ be positive integers, $k$ a nonnegative integer, and let
$\chi_t(G)$ be the least number of colors in a proper coloring with at most $t$ vertices of each
color. With $\chi(G)$ the ordinary chromatic number,
$\Pr[\chi(G)+d\le k]\le\Pr[\chi_t(G)\le k]+\binom n{t+1}/(d\,2^{\binom{t+1}2})$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
Here the independent-edge law is used directly on finite labeled graphs.
The transfer uses a transversal of the large independent sets and Markov's inequality. -/
public theorem prob_chromatic_add_le_of_bounded [Fintype V] {t d : ℕ} (ht : 0 < t) (hd : 0 < d)
    (k : ℕ) :
    let D := (Nat.card (SimpleGraph V) : ℝ)
    let b := fun G : SimpleGraph V =>
      sInf {l : ℕ | ∃ C : G.Coloring (Fin l), ∀ i, (C.colorClass i).ncard ≤ t}
    (Nat.card {G : SimpleGraph V // G.chromaticNumber.toNat + d ≤ k} : ℝ) / D ≤
      (Nat.card {G : SimpleGraph V // b G ≤ k} : ℝ) / D +
        ((Fintype.card V).choose (t + 1) / (2 : ℝ) ^ (t + 1).choose 2) / d := by
  classical
  intro D b
  let X (G : SimpleGraph V) := Nat.card {S : Finset V // G.IsNIndepSet (t + 1) S}
  let p (G : SimpleGraph V) := G.chromaticNumber.toNat + d ≤ k
  let q (G : SimpleGraph V) := b G ≤ k
  have point (G : SimpleGraph V) :
      d * (if p G then 1 else 0) ≤ d * (if q G then 1 else 0) + X G := by
    split_ifs with hp hq hq <;> try omega
    have hsplit : b G ≤ G.chromaticNumber.toNat + X G :=
      boundedChromaticNumber_le_add_indepSetCount G ht
    change G.chromaticNumber.toNat + d ≤ k at hp
    change ¬b G ≤ k at hq
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun G _ => point G)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hnat : d * Nat.card {G // p G} ≤ d * Nat.card {G // q G} + ∑ G, X G := by
    rw [count_as_sum p, count_as_sum q]
    convert! hsum
  have hreal : (d : ℝ) * Nat.card {G // p G} ≤ (d : ℝ) * Nat.card {G // q G} + ∑ G, (X G : ℝ) := by
    exact_mod_cast hnat
  have hmean : (∑ G, (X G : ℝ)) / D =
      (Fintype.card V).choose (t + 1) / (2 : ℝ) ^ (t + 1).choose 2 :=
    mean_independent_set_count (t + 1)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.card_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  change (Nat.card {G // p G} : ℝ) / D ≤ Nat.card {G // q G} / D + _
  rw [← hmean]
  field_simp
  linarith

/-- **Avoiding a prescribed collection of edges.** Let $H$ be a simple graph on a finite set and
let $G$ be uniformly random on the same vertex set. Then the probability that $G$ contains none
of the edges of $H$ is $2^{-|E(H)|}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
Here the independent-edge law is used directly on finite labeled graphs. -/
public theorem uniform_edge_avoidance_probability [Finite V] (H : SimpleGraph V) :
    (Nat.card {G : SimpleGraph V // G ≤ ⊤ \ H} : ℝ) / Nat.card (SimpleGraph V) =
      ((2 : ℝ) ^ H.edgeSet.ncard)⁻¹ := by
  classical
  let instV := Fintype.ofFinite V
  have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have hk := H.card_edgeFinset_le_card_choose_two
  rw [card_below, count_graphs, Nat.card_eq_fintype_card, card_edgeSet, edgeFinset_sdiff,
    Finset.card_sdiff_of_subset (edgeFinset_mono le_top), card_edgeFinset_top_eq_card_choose_two,
    hcard, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← one_div]
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel hk, one_mul]

/-- **Edge-overlap factor for two independence constraints.** Let $A,B$ be simple graphs on a
finite vertex set and let $G$ be uniformly random on the same vertices. Write $p(H)$ for the
probability that $G$ contains no edge of $H$. Then
$p(A\cup B)=2^{|E(A)\cap E(B)|}p(A)p(B)$. In particular, two systems of forbidden edges need not
be independent even if the partitions that give rise to them share no identical class.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
Here the independent-edge law is used directly on finite labeled graphs.
Counting the unrestricted edge bits gives the factor. -/
public theorem joint_edge_avoidance [Finite V] (A B : SimpleGraph V) :
    let p := fun H : SimpleGraph V =>
      (Nat.card {G : SimpleGraph V // G ≤ ⊤ \ H} : ℝ) / Nat.card (SimpleGraph V)
    p (A ⊔ B) = 2 ^ (A ⊓ B).edgeSet.ncard * p A * p B := by
  classical
  let instV := Fintype.ofFinite V
  dsimp only
  simp_rw [uniform_edge_avoidance_probability]
  have hc : (A ⊔ B).edgeSet.ncard + (A ⊓ B).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard := by
    rw [edgeSet_sup, edgeSet_inf]
    exact Set.ncard_union_add_ncard_inter _ _
  have hp := congrArg (fun k => (2 : ℝ) ^ k) hc
  simp only [pow_add] at hp
  field_simp
  linarith

end SimpleGraph
