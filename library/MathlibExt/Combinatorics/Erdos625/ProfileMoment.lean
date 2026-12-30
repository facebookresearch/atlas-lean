/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.FirstMoment
public import MathlibExt.Combinatorics.Erdos625.ProfileCount
import Mathlib.Tactic

namespace SimpleGraph

open Finset

variable {V : Type*}

private def within (S : Finset V) : SimpleGraph V := (⊤ : SimpleGraph S).map Subtype.val

private theorem within_adj {S : Finset V} {x y : V} :
    (within S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  constructor
  · rintro ⟨hne, a, b, _, rfl, rfl⟩
    exact ⟨hne, a.property, b.property⟩
  · rintro ⟨hne, hx, hy⟩
    exact ⟨hne, ⟨x, hx⟩, ⟨y, hy⟩, fun he => hne (Subtype.mk.inj he), rfl, rfl⟩

private abbrev forbidden (P : Finset (Finset V)) := P.sup within

private theorem forbidden_adj {P : Finset (Finset V)} {x y : V} :
    (forbidden P).Adj x y ↔ ∃ S ∈ P, x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  classical
  induction P using Finset.induction with
  | empty => simp [forbidden]
  | insert S P _ ih => simp [forbidden, within_adj, ← ih, sup_adj]

private theorem independent_iff_avoid {G : SimpleGraph V} {P : Finset (Finset V)} :
    (∀ S ∈ P, G.IsIndepSet S) ↔ G ≤ ⊤ \ forbidden P := by
  constructor
  · intro h a b hab
    refine ⟨hab.ne, ?_⟩
    intro hf
    obtain ⟨S, hS, hne, ha, hb⟩ := forbidden_adj.mp hf
    exact h S hS ha hb hne hab
  · intro h S hS a ha b hb hne hab
    exact (h hab).2 (forbidden_adj.mpr ⟨S, hS, hne, ha, hb⟩)

private theorem card_restricted [Finite V] (P : Finset (Finset V))
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id) (H : SimpleGraph V) :
    ((forbidden P) ⊓ H).edgeSet.ncard = ∑ S ∈ P, (within S ⊓ H).edgeSet.ncard := by
  classical
  induction P using Finset.induction with
  | empty => simp [forbidden]
  | insert S P hS ih =>
    have hd' := hd.subset (show (↑P : Set (Finset V)) ⊆ ↑(insert S P) from subset_insert _ _)
    have hdE : Disjoint (within S).edgeSet (forbidden P).edgeSet := by
      apply Set.disjoint_left.mpr
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨_, ha, _⟩ := within_adj.mp (show (within S).Adj a b from h1)
        obtain ⟨U, hU, _, hu, _⟩ := forbidden_adj.mp (show (forbidden P).Adj a b from h2)
        exact Finset.disjoint_left.mp
          (hd (mem_insert_self _ _) (mem_insert_of_mem hU) (ne_of_mem_of_not_mem hU hS).symm) ha hu
    have hdis := hdE.mono (edgeSet_mono (inf_le_left (b := H)))
      (edgeSet_mono (inf_le_left (b := H)))
    rw [Finset.sum_insert hS, forbidden, Finset.sup_insert, inf_sup_right, edgeSet_sup,
      Set.ncard_union_eq hdis, ih hd']

private theorem within_card [Finite V] (S : Finset V) :
    (within S).edgeSet.ncard = S.card.choose 2 := by
  classical
  let instV := Fintype.ofFinite V
  let i : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hc := card_edgeFinset_map i (⊤ : SimpleGraph S)
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe] at hc
  rw [Set.ncard_eq_toFinset_card']
  convert! hc
  ext e
  simp only [Set.mem_toFinset, mem_edgeFinset]
  rfl

private theorem card_forbidden [Finite V] (P : Finset (Finset V))
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id) :
    (forbidden P).edgeSet.ncard = ∑ S ∈ P, S.card.choose 2 := by
  simpa only [inf_top_eq, within_card] using card_restricted P hd ⊤

open scoped Classical in
/-- **Mean number of independent block systems.** Given a subset $s$ of a finite vertex set and a
multiset $m$ of nonnegative integers, this is the expected number of unordered families of
nonempty pairwise disjoint subsets of $s$ with sizes $m$ that are all independent sets in the
uniform random graph on that vertex set. The blocks need not cover $s$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public noncomputable def profileMeanOn [Fintype V] (s : Finset V) (m : Multiset ℕ) : ℝ :=
  (∑ G : SimpleGraph V, (Nat.card {P : s.profileFamilies m // ∀ B ∈ P.val, G.IsIndepSet B} : ℝ)) /
    Nat.card (SimpleGraph V)

/-- **Independence probability for a fixed profile realization.** On a finite vertex set fix an
unordered family $P$ of pairwise disjoint nonempty blocks with size multiset $m$, all contained
in a set $s$. In the uniform graph the probability that every block is independent is
$2^{-\sum_{u\in m}\binom u2}$, counting sizes with multiplicity, whether or not the blocks cover
$s$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite graph calculation in the stated form is given here. -/
public theorem fixed_profile_probability [Finite V] {s : Finset V} {m : Multiset ℕ}
    (P : s.profileFamilies m) :
    (Nat.card {G : SimpleGraph V // ∀ B ∈ P.val, G.IsIndepSet B} : ℝ) / Nat.card (SimpleGraph V) =
      ((2 : ℝ) ^ (m.map (fun u => u.choose 2)).sum)⁻¹ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun G => independent_iff_avoid (G := G) (P := P.val))),
    uniform_edge_avoidance_probability, card_forbidden P.val P.property.2.2]
  have hm := congrArg (fun M : Multiset ℕ => (M.map (fun u => u.choose 2)).sum) P.property.1
  apply congrArg (fun r : ℕ => ((2 : ℝ) ^ r)⁻¹)
  change (P.val.val.map (fun B => B.card.choose 2)).sum = _
  simpa only [Multiset.map_map, Function.comp_def] using hm

open scoped Classical in
/-- **Mean number of independent block families of a prescribed profile.** Let $s$ be a subset
of a finite vertex set, let $n=|s|$, and let $m$ be a multiset of positive integers with
$v=\sum_{u\in m}u\le n$. Write $k_u$ for the multiplicity of $u$ in $m$ and
$f=\sum_{u\in m}\binom{u}{2}$, counting repetitions in both sums. In a uniformly random simple
graph on the vertex set, let $X$ count the unordered families of disjoint independent subsets of
$s$ with block sizes $m$. Then $\mathbb E X=n!/((n-v)!\,2^f\prod_{u:k_u>0}(u!)^{k_u}k_u!)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite graph calculation in the stated form is given here. -/
public theorem mean_profile_count [Fintype V] (s : Finset V) (m : Multiset ℕ)
    (hpos : 0 ∉ m) (hfit : m.sum ≤ s.card) :
    profileMeanOn s m = s.card.factorial /
      (((m.map Nat.factorial).prod * ∏ u ∈ m.toFinset, (m.count u).factorial : ℕ) *
        ((s.card - m.sum).factorial : ℝ) * 2 ^ (m.map (fun u => u.choose 2)).sum) := by
  classical
  unfold profileMeanOn
  let f := (m.map (fun u => u.choose 2)).sum
  let D := (Nat.card (SimpleGraph V) : ℝ)
  have hp (P : s.profileFamilies m) :
      (Nat.card {G : SimpleGraph V // ∀ B ∈ P.val, G.IsIndepSet B} : ℝ) / D = (2 ^ f)⁻¹ :=
    fixed_profile_probability P
  have hswap : (∑ G : SimpleGraph V,
      Nat.card {P : s.profileFamilies m // ∀ B ∈ P.val, G.IsIndepSet B}) =
      ∑ P : s.profileFamilies m, Nat.card {G : SimpleGraph V // ∀ B ∈ P.val, G.IsIndepSet B} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← Nat.cast_sum, hswap, Nat.cast_sum, Finset.sum_div]
  change (∑ P : s.profileFamilies m, _ / D) = _
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let A := (m.map Nat.factorial).prod * ∏ u ∈ m.toFinset, (m.count u).factorial
  let R := (s.card - m.sum).factorial
  have hc : (Fintype.card (s.profileFamilies m) : ℝ) * (A : ℝ) * R = s.card.factorial := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := s.profileFamilies m) ▸
      s.card_profileFamilies_mul m hpos hfit)
  have hA : (0 : ℝ) < A := by
    by_contra! hn
    have he := le_antisymm hn (Nat.cast_nonneg A)
    rw [he, mul_zero, zero_mul] at hc
    exact (Nat.cast_pos.mpr s.card.factorial_pos).ne hc
  have hR : (0 : ℝ) < R := by dsimp [R]; positivity
  change _ * ((2 : ℝ) ^ f)⁻¹ = _ / ((A : ℝ) * R * (2 : ℝ) ^ f)
  rw [eq_div_iff (by positivity), ← hc]
  field_simp

open scoped Classical in
/-- **Exact overlap multiplier for two disjoint block families.** On a finite vertex set, let $P$
and $Q$ be two finite block families whose members are pairwise disjoint within each family. Let
$p(R)$ be the probability in the uniform labeled simple graph that all members of $R$ are
independent sets. Then $p(P\cup Q)=2^g p(P)p(Q)$, where
$g=\sum_{S\in P}\sum_{T\in Q}\binom{|S\cap T|}{2}$. The sum includes identical blocks.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite graph calculation in the stated form is given here. -/
public theorem joint_probability_block_overlap [Finite V] (P Q : Finset (Finset V))
    (hP : (P : Set (Finset V)).PairwiseDisjoint id)
    (hQ : (Q : Set (Finset V)).PairwiseDisjoint id) :
    let p := fun R : Finset (Finset V) =>
      (Nat.card {G : SimpleGraph V // ∀ B ∈ R, G.IsIndepSet B} : ℝ) / Nat.card (SimpleGraph V)
    p (P ∪ Q) = 2 ^ (∑ S ∈ P, ∑ T ∈ Q, (S ∩ T).card.choose 2) * p P * p Q := by
  classical
  intro p
  let q := fun H : SimpleGraph V =>
    (Nat.card {G : SimpleGraph V // G ≤ ⊤ \ H} : ℝ) / Nat.card (SimpleGraph V)
  have he (R : Finset (Finset V)) : p R = q (forbidden R) := by
    dsimp only [p, q]
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun G => independent_iff_avoid (G := G) (P := R)))]
  have hi (S T : Finset V) : within T ⊓ within S = within (S ∩ T) := by
    ext x y
    simp only [inf_adj, within_adj, mem_inter]
    tauto
  have hc : (forbidden P ⊓ forbidden Q).edgeSet.ncard =
      ∑ S ∈ P, ∑ T ∈ Q, (S ∩ T).card.choose 2 := by
    rw [card_restricted P hP]
    refine sum_congr rfl fun S _ => ?_
    rw [inf_comm, card_restricted Q hQ]
    simp_rw [fun T => hi S T, within_card]
  rw [he, he, he, show forbidden (P ∪ Q) = forbidden P ⊔ forbidden Q from sup_union, ← hc]
  exact joint_edge_avoidance (forbidden P) (forbidden Q)

open scoped Classical in
/-- **A test set under a planted coloring.** Let $P$ be any pairwise disjoint family of blocks
on a finite vertex set and condition the uniform graph on all of them being independent. For
every test set $W$, its conditional probability of independence is
$2^{\sum_{A\in P}\binom{|A\cap W|}{2}}/2^{\binom{|W|}{2}}$. The blocks need not cover $W$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite graph calculation in the stated form is given here. -/
public theorem conditional_test_independent [Finite V] (P : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (W : Finset V) :
    let I := {G : SimpleGraph V // ∀ B ∈ P, G.IsIndepSet B}
    (Nat.card {G : I // G.val.IsIndepSet W} : ℝ) / Nat.card I =
      (2 : ℝ) ^ (∑ B ∈ P, (B ∩ W).card.choose 2) / 2 ^ W.card.choose 2 := by
  classical
  intro I
  let p (R : Finset (Finset V)) :=
    (Nat.card {G : SimpleGraph V // ∀ B ∈ R, G.IsIndepSet B} : ℝ) / Nat.card (SimpleGraph V)
  have hsing : p {W} = ((2 : ℝ) ^ W.card.choose 2)⁻¹ := by
    dsimp only [p]
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun G => independent_iff_avoid (G := G) (P := {W}))), uniform_edge_avoidance_probability]
    simp only [forbidden, sup_singleton, within_card]
  have joint := joint_probability_block_overlap P {W} hd (by simp)
  change p (P ∪ {W}) = _ * p P * p {W} at joint
  simp only [sum_singleton, hsing] at joint
  let D := (Nat.card (SimpleGraph V) : ℝ)
  let he : {G : I // G.val.IsIndepSet W} ≃
      {G : SimpleGraph V // ∀ B ∈ P ∪ {W}, G.IsIndepSet B} := {
    toFun := fun x => ⟨x.val.val, fun B h => by
      rcases mem_union.mp h with h | h
      · exact x.val.property B h
      · exact mem_singleton.mp h ▸ x.property⟩
    invFun := fun x => ⟨⟨x.val, fun B h => x.property B (mem_union_left _ h)⟩,
      x.property W (mem_union_right _ (mem_singleton_self _))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hi : Nonempty I := ⟨⟨⊥, fun _ _ _ _ _ _ _ h => h⟩⟩
  have hI : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.card_pos
  rw [Nat.card_congr he, div_eq_iff hI.ne']
  change _ / D = _ * (Nat.card I / D) * _ at joint
  field_simp at joint ⊢
  linarith only [joint]

private theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  have he : (((a + b).choose 2 : ℕ) : ℝ) = (a.choose 2 : ℝ) + b.choose 2 + a * b := by
    simp only [Nat.cast_choose_two, Nat.cast_add]; ring
  exact_mod_cast he

open scoped Classical in
/-- **An independent set drawn from two conditioned color classes.** Let $P$ be a pairwise
disjoint family of subsets of a finite vertex set and let $A,B$ be distinct members. For
$S\subseteq A$ and $U\subseteq B$, in the uniform graph conditioned on all blocks of $P$ being
independent, $S\cup U$ is independent with probability $2^{-|S||U|}$. No lower bound on either
subset size is required.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite graph calculation in the stated form is given here. -/
public theorem conditional_two_block_independent {V : Type*} [Finite V]
    (P : Finset (Finset V)) (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    {A B S U : Finset V} (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B) (hS : S ⊆ A) (hU : U ⊆ B) :
    let I := {G : SimpleGraph V // ∀ B ∈ P, G.IsIndepSet B}
    (Nat.card {G : I // G.val.IsIndepSet (S ∪ U : Finset V)} : ℝ) / Nat.card I =
      ((2 : ℝ) ^ (S.card * U.card))⁻¹ := by
  classical
  intro I
  let W := S ∪ U
  have hdAB := hd hA hB hne
  have hdSU := hdAB.mono hS hU
  have hcard : W.card = S.card + U.card := card_union_of_disjoint hdSU
  have hsW : A ∩ W = S := by
    ext x; simp only [W, mem_inter, mem_union]; constructor
    · rintro ⟨ha, hs | hu⟩
      · exact hs
      · exact (Finset.disjoint_left.mp hdAB ha (hU hu)).elim
    · exact fun hs => ⟨hS hs, Or.inl hs⟩
  have huW : B ∩ W = U := by
    ext x; simp only [W, mem_inter, mem_union]; constructor
    · rintro ⟨hb, hs | hu⟩
      · exact (Finset.disjoint_left.mp hdAB (hS hs) hb).elim
      · exact hu
    · exact fun hu => ⟨hU hu, Or.inr hu⟩
  have g : ∑ T ∈ P, (T ∩ W).card.choose 2 = S.card.choose 2 + U.card.choose 2 := by
    have hAB : {A, B} ⊆ P := insert_subset hA (singleton_subset_iff.mpr hB)
    rw [← sum_sdiff hAB]
    have hz : ∑ T ∈ P \ {A, B}, (T ∩ W).card.choose 2 = 0 := by
      apply sum_eq_zero
      intro T hT
      obtain ⟨ht, hn⟩ := mem_sdiff.mp hT
      have htA : T ≠ A := fun h => hn (by simp [h])
      have htB : T ≠ B := fun h => hn (by simp [h])
      have hdis : Disjoint T W := Finset.disjoint_union_right.mpr
        ⟨(hd ht hA htA).mono_right hS, (hd ht hB htB).mono_right hU⟩
      simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]
    simp [hz, hne, hsW, huW]
  have he := conditional_test_independent P hd W
  simp only [g, hcard, choose_two_add, pow_add] at he
  rw [he]
  field_simp

private theorem linear_forbidden_card [Finite V] [DecidableEq V] (P : Finset (Finset V))
    (h : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) :
    (forbidden P).edgeSet.ncard = ∑ A ∈ P, A.card.choose 2 := by
  classical
  induction P using Finset.induction with
  | empty => simp [forbidden]
  | insert A P ha ih =>
    have hp := ih (fun B hB C hC => h B (mem_insert_of_mem hB) C (mem_insert_of_mem hC))
    have hd : Disjoint (within A).edgeSet (forbidden P).edgeSet := by
      apply Set.disjoint_left.mpr
      intro e he hf
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hne, hx, hy⟩ := within_adj.mp (show (within A).Adj x y from he)
        obtain ⟨B, hB, _, hxb, hyb⟩ := forbidden_adj.mp (show (forbidden P).Adj x y from hf)
        have hab := h A (mem_insert_self ..) B (mem_insert_of_mem hB)
          (ne_of_mem_of_not_mem hB ha).symm
        exact hne (Finset.card_le_one.mp hab x (mem_inter.mpr ⟨hx, hxb⟩) y
          (mem_inter.mpr ⟨hy, hyb⟩))
    rw [forbidden, sup_insert, edgeSet_sup, Set.ncard_union_eq hd, within_card,
      sum_insert ha, ← hp]

open scoped Classical in
/-- **Independent sets with disjoint internal edge sets.** On a finite vertex set let $P$ be a
family of subsets whose distinct members intersect in at most one vertex. In the uniform graph,
the probability that all members are independent is $2^{-\sum_{A\in P}\binom{|A|}{2}}$.
Vertex disjointness is not required: the constrained edge coordinates are disjoint.

Source: [The mathlib Community, *The mathlib4 Library*
(Combinatorics/SimpleGraph/Basic, lines 469–481)][mathlibFiniteProbability436], for the
edge-coordinate model. The probability follows here by counting distinct constrained edges. -/
public theorem linear_independence_probability [Finite V] (P : Finset (Finset V))
    (h : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) :
    (Nat.card {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A} : ℝ) / Nat.card (SimpleGraph V) =
      ((2 : ℝ) ^ (∑ A ∈ P, A.card.choose 2))⁻¹ := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun G => independent_iff_avoid (P := P) (G := G))),
    uniform_edge_avoidance_probability, linear_forbidden_card P h]

end SimpleGraph
