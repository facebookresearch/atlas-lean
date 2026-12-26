/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1036.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting induced subgraphs of Ramsey graphs (Erdős Problem 1036)

Label vertices by their adjacency patterns on a short tuple of marked vertices. We can arrange
that vertices with the same label have almost identical neighbourhoods. Too few labels would
then yield many disjoint blocks of equal-labelled vertices, with each pair of blocks joined by
all edges or none. Inside each block we can find both a clique and an independent set of a
prescribed constant size. A homogeneous set of blocks therefore amplifies to a homogeneous set
of vertices exceeding the given bound.

Every subset of the labels not used on the marks now gives an induced graph containing the
marks. Even after forgetting where the marks are, we retain enough isomorphism types.
-/

@[expose] public section

open Filter Finset SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem1036Wanted

/-- For a graph `G` on any vertex type and real `k`, there is a family of vertex sets whose
induced graphs are pairwise non-isomorphic and whose cardinality, counted as zero for an
infinite family, is at least `k`. -/
def HasManyNonIsomorphicInducedSubgraphs {V : Type*} (G : SimpleGraph V)
    (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), (𝒮.Pairwise fun s t => IsEmpty (G.induce s ≃g G.induce t)) ∧
    k ≤ (𝒮.ncard : ℝ)

/-- The Alon–Hajnal bound is the statement that for each real $c > 0$ there is a real $C > 0$
such that, for every sufficiently large $n$, any simple graph on $n$ vertices with clique and
independence numbers both at most $c \log n$ has at least $\exp(n (\log n)^{-C \log \log n})$
pairwise non-isomorphic induced subgraphs. All logarithms are natural. -/
def alonHajnal : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) ≤ c * Real.log (n : ℝ) →
      (G.indepNum : ℝ) ≤ c * Real.log (n : ℝ) →
        HasManyNonIsomorphicInducedSubgraphs G
          (Real.exp ((n : ℝ) * Real.log (n : ℝ) ^
            (-(C * Real.log (Real.log (n : ℝ))))))

section Blocks

variable {V α : Type*} {L m d q k : ℕ}

-- Keep taking whole blocks from a fibre. At most `L` vertices per label are needed as slack.
private lemma pack_blocks (p : V → α) (P : Finset α) (hL : 0 < L)
    (W : Finset V) (hp : ∀ x ∈ W, p x ∈ P) (hsize : #P * L + m * L < #W) :
    ∃ F : Finset (Finset V), #F = m ∧ (F : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ B ∈ F, B ⊆ W ∧ #B = L ∧ ∀ x ∈ B, ∀ y ∈ B, p x = p y := by
  classical
  induction m generalizing W with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨z, -, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hp
      (show #P * L < #W by omega)
    obtain ⟨B, hB, hc⟩ := exists_subset_card_eq hz.le
    have hb : B ⊆ W := hB.trans (filter_subset _ _)
    obtain ⟨F, hf, hd, h⟩ := ih (W \ B) (fun x hx => hp x (mem_sdiff.mp hx).1)
      (by have := card_sdiff_add_card_eq_card hb; omega)
    have hdis : ∀ C ∈ F, Disjoint B C := fun C hC => disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp ((h C hC).1 hy)).2 hx
    have hn : B ∉ F := by
      intro hBF
      simp [disjoint_self.mp (hdis B hBF)] at hc
      omega
    refine ⟨insert B F, by rw [card_insert_of_notMem hn, hf], ?_, ?_⟩
    · rw [coe_insert, Set.PairwiseDisjoint, Set.pairwise_insert_of_symm]
      exact ⟨hd, fun C hC _ => hdis C hC⟩
    · intro C hC
      rcases mem_insert.mp hC with rfl | hC
      · exact ⟨hb, hc, fun _ hx _ hy => (mem_filter.mp (hB hx)).2.trans
          (mem_filter.mp (hB hy)).2.symm⟩
      exact ⟨(h C hC).1.trans sdiff_subset, (h C hC).2⟩

-- In a directed graph of outdegree at most `d`, some vertex has indegree at most `d` too.
-- Delete that vertex and all its neighbours and repeat.
private lemma thin_blocks (R : α → α → Prop) [DecidableRel R] (F : Finset α)
    (hdeg : ∀ x ∈ F, #(F.bipartiteAbove R x) ≤ d) (hsize : m * (2 * d + 1) ≤ #F) :
    ∃ T ⊆ F, #T = m ∧ (T : Set α).Pairwise fun x y => ¬ R x y := by
  classical
  induction m generalizing F with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    have hlow : ∃ x ∈ F, #(F.bipartiteBelow R x) ≤ d := by
      by_contra! h
      have := card_mul_le_card_mul' R (n := d + 1) h hdeg
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨x, hx, hlow⟩ := hlow
    let D := insert x (F.bipartiteAbove R x ∪ F.bipartiteBelow R x)
    have hD : #D ≤ 2 * d + 1 := by
      apply (card_insert_le _ _).trans
      have := card_union_le (F.bipartiteAbove R x) (F.bipartiteBelow R x)
      have := hdeg x hx
      omega
    obtain ⟨T, ht, hc, hp⟩ := ih (F \ D) (fun y hy =>
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg y (mem_sdiff.mp hy).1))
      (by have := le_card_sdiff D F; omega)
    have hout : ∀ y ∈ T, y ≠ x ∧ ¬ R x y ∧ ¬ R y x := by
      intro y hy
      obtain ⟨hyF, hyD⟩ := mem_sdiff.mp (ht hy)
      simpa [D, hyF] using hyD
    refine ⟨insert x T, insert_subset hx (ht.trans sdiff_subset),
      by rw [card_insert_of_notMem (fun h => (hout _ h).1 rfl), hc], ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with he | ha'
    · subst a
      rcases mem_insert.mp hb with he | hb'
      · exact (hab he.symm).elim
      exact (hout b hb').2.1
    rcases mem_insert.mp hb with he | hb'
    · subst b
      exact (hout a ha').2.2
    exact hp ha' hb' hab

variable [Fintype V] (G : SimpleGraph V)

open scoped Classical in
private noncomputable def differences (x y : V) : Finset V :=
  univ.filter fun z => ¬ (G.Adj x z ↔ G.Adj y z)

-- Blocks of equal labels have few vertices that see only part of a block. As the blocks are
-- disjoint, this bounds the outdegree of the relation “some vertex over there splits me”.
private lemma uniform_blocks [DecidableEq α] (p : V → α)
    (hclose : ∀ x y, p x = p y → #(differences G x y) ≤ d) (hL : 0 < L)
    (hsize : #(univ.image p) * L + m * (2 * (L * (L * d)) + 1) * L < Fintype.card V) :
    ∃ T : Finset (Finset V), #T = m ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ B ∈ T, #B = L) ∧ ∀ B ∈ T, ∀ C ∈ T, B ≠ C →
        ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ C, G.Adj x z ↔ G.Adj y z := by
  classical
  obtain ⟨F, hf, hd, h⟩ := pack_blocks p (univ.image p) hL univ
    (fun x hx => mem_image_of_mem p hx) (by rw [card_univ]; exact hsize)
  let E (B : Finset V) := B.biUnion fun x => B.biUnion fun y => differences G x y
  let R (B C : Finset V) := ∃ z ∈ E B, z ∈ C
  have hdeg : ∀ B ∈ F, #(F.bipartiteAbove R B) ≤ L * (L * d) := by
    intro B hB
    have hE : #(E B) ≤ L * (L * d) := by
      have hc := (h B hB).2.1
      apply (card_biUnion_le_card_mul B _ (L * d) ?_).trans (by rw [hc])
      intro x hx
      apply (card_biUnion_le_card_mul B _ d ?_).trans (by rw [hc])
      exact fun y hy => hclose x y ((h B hB).2.2 x hx y hy)
    refine (card_le_card_of_forall_subsingleton (fun C z => z ∈ C)
      (fun C hC => (mem_filter.mp hC).2) ?_).trans hE
    intro z _ C hC D hD
    by_contra hne
    exact disjoint_left.mp (hd (mem_filter.mp hC.1).1
      (mem_filter.mp hD.1).1 hne) hC.2 hD.2
  obtain ⟨T, ht, hc, hp⟩ := thin_blocks R F hdeg hf.ge
  refine ⟨T, hc, Set.Pairwise.mono ht hd, fun B hB => (h B (ht hB)).2.1, ?_⟩
  intro B hB C hC hne x hx y hy z hz
  by_contra hbad
  exact hp hB hC hne ⟨z, mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr
    ⟨y, hy, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩⟩, hz⟩

-- Amplify a clique of `q` completely joined blocks by taking a `k`-clique inside each block.
open RamseyGraphRegularInducedErdosProblem1031Wanted in
omit [Fintype V] in
private lemma amplify_clique [Finite V] (T : Finset (Finset V)) (ht : #T = q)
    (hd : (T : Set (Finset V)).PairwiseDisjoint id)
    (hcard : ∀ B ∈ T, (k + q * k).choose k ≤ #B)
    (hjoin : ∀ B ∈ T, ∀ C ∈ T, B ≠ C → ∀ x ∈ B, ∀ y ∈ C, G.Adj x y)
    (hi : G.indepNum < q * k) : q * k ≤ G.cliqueNum := by
  classical
  have h : ∀ B ∈ T, ∃ U ⊆ B, #U = k ∧ G.IsClique (U : Set V) := by
    intro B hB
    rcases exists_clique_or_indep G k (q * k) B (hcard B hB) with h | ⟨U, -, hc, hu⟩
    · exact h
    · exact (hi.not_ge (hc ▸ hu.card_le_indepNum)).elim
  choose! U hu hc hcl using h
  have hdis : (T : Set (Finset V)).PairwiseDisjoint U := fun B hB C hC hne =>
    (hd hB hC hne).mono (hu B hB) (hu C hC)
  have hbig : G.IsClique (T.biUnion U : Set V) := by
    intro x hx y hy hne
    obtain ⟨B, hB, hx⟩ := mem_biUnion.mp hx
    obtain ⟨C, hC, hy⟩ := mem_biUnion.mp hy
    by_cases he : B = C
    · subst C
      exact hcl B hB hx hy hne
    exact hjoin B hB C hC he x (hu B hB hx) y (hu C hC hy)
  have heq : #(T.biUnion U) = q * k := by
    rw [card_biUnion hdis, sum_congr rfl hc, sum_const, smul_eq_mul, ht]
  exact heq ▸ hbig.card_le_cliqueNum

open RamseyGraphRegularInducedErdosProblem1031Wanted in
private lemma many_labels [Nonempty V] [DecidableEq α] (p : V → α)
    (hclose : ∀ x y, p x = p y → #(differences G x y) ≤ d)
    (hc : G.cliqueNum < q * k) (hi : G.indepNum < q * k)
    (hL : (k + q * k).choose k ≤ L)
    (hn : 2 * (2 ^ (q + q) * (2 * (L * (L * d)) + 1) * L) ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * #(univ.image p) * L := by
  classical
  by_contra! hsmall
  have hpos := (Nat.choose_pos (Nat.le_add_right k (q * k))).trans_le hL
  rw [mul_assoc] at hsmall
  obtain ⟨T, ht, hd, hcard, hu⟩ := uniform_blocks G p (m := 2 ^ (q + q)) hclose hpos
    (by omega)
  have hex : ∀ B ∈ T, ∃ x, x ∈ B := fun B hB => card_pos.mp (hcard B hB ▸ hpos)
  choose! f hf using hex
  have hadj : ∀ B ∈ T, ∀ C ∈ T, B ≠ C → ∀ x ∈ B, ∀ y ∈ C,
      G.Adj x y ↔ (G.comap f).Adj B C := by
    intro B hB C hC hne x hx y hy
    rw [comap_adj, hu B hB C hC hne x hx (f B) (hf B hB) y hy, adj_comm,
      hu C hC B hB hne.symm y hy (f C) (hf C hC) (f B) (hf B hB), adj_comm]
  have hlarge : ∀ B ∈ T, (k + q * k).choose k ≤ #B := fun B hB => hL.trans_eq (hcard B hB).symm
  rcases exists_clique_or_indep (G.comap f) q q T ((Nat.choose_le_two_pow _ _).trans_eq ht.symm)
      with ⟨S, hs, he, hcl⟩ | ⟨S, hs, he, hind⟩
  · apply hc.not_ge
    exact amplify_clique G S he (Set.Pairwise.mono hs hd) (fun B hB => hlarge B (hs hB))
      (fun B hB C hC hne x hx y hy => (hadj B (hs hB) C (hs hC) hne x hx y hy).mpr
        (hcl hB hC hne)) hi
  · rw [← cliqueNum_compl] at hi
    apply hi.not_ge
    refine amplify_clique Gᶜ S he (Set.Pairwise.mono hs hd) (fun B hB => hlarge B (hs hB))
      ?_ (by simpa using hc)
    intro B hB C hC hne x hx y hy
    rw [compl_adj]
    refine ⟨fun h => disjoint_left.mp (hd (hs hB) (hs hC) hne) hx (h.symm ▸ hy), ?_⟩
    exact fun h => hind hB hC hne ((hadj B (hs hB) C (hs hC) hne x hx y hy).mp h)

end Blocks

section Counting

variable {n a d : ℕ} (G : SimpleGraph (Fin n))

private def pattern (t : Fin a → Fin n) (x : Fin n) : Set (Fin a) := {i | G.Adj x (t i)}

-- For a pair with more than `d` differences, at most `(n - d)^a` tuples fail to separate it.
private lemma exists_marks (h : n ^ 2 * (n - d) ^ a < n ^ a) :
    ∃ t : Fin a → Fin n, ∀ x y, pattern G t x = pattern G t y → #(differences G x y) ≤ d := by
  classical
  let D (b : Fin n × Fin n) := differences G b.1 b.2
  let bad := univ.filter fun b => d < #(D b)
  let misses (b : Fin n × Fin n) := Fintype.piFinset fun _ : Fin a => univ \ D b
  have hbad : #bad ≤ n ^ 2 := by
    simpa [sq] using card_le_univ bad
  have hm : ∀ b ∈ bad, #(misses b) ≤ (n - d) ^ a := by
    intro b hb
    unfold misses
    rw [Fintype.card_piFinset_const, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (mem_filter.mp hb).2.le n) a
  have hlt : #(bad.biUnion misses) < #(univ : Finset (Fin a → Fin n)) := by
    rw [card_univ, Fintype.card_pi_const, Fintype.card_fin]
    exact ((card_biUnion_le_card_mul _ _ _ hm).trans (Nat.mul_le_mul_right _ hbad)).trans_lt h
  obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun x y he => le_of_not_gt fun hx => ht ?_⟩
  refine mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hx⟩,
    Fintype.mem_piFinset.mpr fun i => mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  exact fun hi => (mem_filter.mp hi).2 (Set.ext_iff.mp he i)

-- A maximal family of pairwise non-isomorphic induced graphs supplies representatives.
private lemma representatives :
    ∃ S : Finset (Set (Fin n)),
      (S : Set _).Pairwise (fun s t => IsEmpty (G.induce s ≃g G.induce t)) ∧
      ∀ s : Set (Fin n), ∃ t ∈ S, Nonempty (G.induce s ≃g G.induce t) := by
  classical
  let R (s t : Set (Fin n)) := IsEmpty (G.induce s ≃g G.induce t)
  let F := univ.filter fun S : Finset (Set (Fin n)) => (S : Set _).Pairwise R
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image card ⟨∅, by simp [F]⟩
  have hp := (mem_filter.mp hS).2
  refine ⟨S, hp, fun s => ?_⟩
  by_contra! h
  have hn : s ∉ S := fun hs => (h s hs).false Iso.refl
  have hmem : insert s S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coe_insert, Set.pairwise_insert]
    exact ⟨hp, fun t ht _ => ⟨h t ht, ⟨fun e => (h t ht).false e.symm⟩⟩⟩
  have := hmax _ hmem
  rw [card_insert_of_notMem hn] at this
  omega

-- Choose which labels occur, apart from labels already present on the marks. The induced
-- graph's isomorphism type together with the ordered images of the marks recovers that choice.
open scoped Classical in
private lemma count_patterns (t : Fin a → Fin n) :
    ∃ S : Finset (Set (Fin n)),
      (S : Set _).Pairwise (fun s u => IsEmpty (G.induce s ≃g G.induce u)) ∧
      2 ^ #(univ.image (pattern G t)) ≤ #S * n ^ a * 2 ^ a := by
  classical
  obtain ⟨S, hS, hrep⟩ := representatives G
  let p := pattern G t
  let M := univ.image (p ∘ t)
  let P := univ.image p \ M
  let s (U : Finset (Set (Fin a))) : Set (Fin n) := {v | p v ∈ U ∨ p v ∈ M}
  have hmark : ∀ U i, t i ∈ s U := fun U i => Or.inr (mem_image_of_mem (p ∘ t) (mem_univ i))
  choose f hf he using fun U => hrep (s U)
  let e (U) := (he U).some
  let g (U) (i : Fin a) := (e U ⟨t i, hmark U i⟩).val
  have recovers (U) (hu : U ∈ P.powerset) (b : Set (Fin a)) (hb : b ∈ P) :
      b ∈ U ↔ ∃ v ∈ f U, pattern G (g U) v = b := by
    have heq (v : s U) : pattern G (g U) (e U v).val = p v.val := by
      ext i
      exact (e U).map_adj_iff (v := v) (w := ⟨t i, hmark U i⟩)
    constructor
    · intro h
      obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_sdiff.mp (mem_powerset.mp hu h)).1
      let w : s U := ⟨v, Or.inl h⟩
      exact ⟨_, (e U w).property, heq w⟩
    · rintro ⟨v, hv, hvb⟩
      obtain ⟨w, hw⟩ := (e U).surjective ⟨v, hv⟩
      have he' := heq w
      rw [hw] at he'
      have hb' : p w.val = b := he'.symm.trans hvb
      have hwU : p w.val ∈ U ∨ p w.val ∈ M := w.property
      rw [hb'] at hwU
      exact hwU.resolve_right (mem_sdiff.mp hb).2
  have hcnt : #P.powerset ≤ #(S ×ˢ (univ : Finset (Fin a → Fin n))) := by
    refine card_le_card_of_injOn (fun U => (f U, g U))
      (fun U _ => mem_product.mpr ⟨hf U, mem_univ _⟩) ?_
    intro U hu W hw heq
    have h1 : f U = f W := congrArg Prod.fst heq
    have h2 : g U = g W := congrArg Prod.snd heq
    ext b
    by_cases hb : b ∈ P
    · rw [recovers U hu b hb, recovers W hw b hb, h1, h2]
    · exact iff_of_false (fun h => hb (mem_powerset.mp hu h)) (fun h => hb (mem_powerset.mp hw h))
  rw [card_powerset, card_product, card_univ, Fintype.card_pi_const, Fintype.card_fin] at hcnt
  have hm : #M ≤ a := card_image_le.trans (by simp)
  have hle : #(univ.image p) ≤ #P + a :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hm _)
  refine ⟨S, hS, (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hcnt

end Counting

section Estimates

open Real

variable {n a d L p s q r : ℕ}

-- Union bound for ordered pairs, using `log (1 - x) ≤ -x`.
private lemma marks_estimate (hd : d < n) (ha : 2 * log n < (a : ℝ) * d / n) :
    n ^ 2 * (n - d) ^ a < n ^ a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hdiff : 0 < (n : ℝ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have he : log ((n : ℝ) - d) - log n ≤ -(d : ℝ) / n := by
    rw [← log_div hdiff.ne' hn.ne']
    apply (log_le_sub_one_of_pos (div_pos hdiff hn)).trans
    rw [sub_div, div_self hn.ne', neg_div]
    linarith
  have h : (n : ℝ) ^ 2 * ((n : ℝ) - d) ^ a < (n : ℝ) ^ a := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, Nat.cast_ofNat]
    rw [mul_div_assoc] at ha
    rw [neg_div] at he
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a)]
  rw [← Nat.cast_sub hd.le] at h
  exact_mod_cast h

private lemma count_estimate (hn : 0 < n) (hL : 0 < L) (hp : n ≤ 2 * p * L)
    (hcost : (a : ℝ) * (log n + 1) * (8 * L) ≤ n)
    (hcount : 2 ^ p ≤ s * n ^ a * 2 ^ a) : exp ((n : ℝ) / (8 * L)) ≤ s := by
  have hs : 0 < s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul, zero_mul] at hcount
    exact (by positivity : 0 < 2 ^ p).not_ge hcount
  have h : (2 : ℝ) ^ p ≤ s * (n : ℝ) ^ a * 2 ^ a := by exact_mod_cast hcount
  have hlog := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hlog
  have ht : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : (n : ℝ) / (8 * L) ≤ (p : ℝ) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (n : ℝ) ≤ 2 * p * L by exact_mod_cast hp]
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * L)).mpr hcost
  apply (le_log_iff_exp_le (by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) a)]

-- There is room to pack and thin the blocks. Here `r = 2^q` and `d = r^2`.
private lemma room_for_blocks (hr : 2 ≤ r) (hL : L ≤ r) (hn : r ^ 16 ≤ n) :
    2 * (r * r * (2 * (L * (L * (r * r))) + 1) * L) ≤ n := by
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ (by omega)
  have hr8 : 6 ≤ r ^ 8 := by
    exact (by decide : 6 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hr 8)
  calc
    _ ≤ 2 * (r * r * (2 * (r * (r * (r * r))) + r ^ 4) * r) := by gcongr
    _ = 6 * r ^ 7 := by ring
    _ ≤ r ^ 8 * r ^ 7 := Nat.mul_le_mul_right _ hr8
    _ = r ^ 15 := by ring
    _ ≤ r ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ n := hn

-- Fixing the size of a clique inside a block makes the required block size only polynomial
-- in `q`, so that even after paying for the marks it is dominated by `2^q`.
private lemma eventually_room (k : ℕ) :
    ∀ᶠ q : ℕ in atTop, 1024 * q ^ (2 * k + 1) ≤ 2 ^ q := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2 * k + 1) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024))] with q hq
  have h' := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).mp hq
  exact_mod_cast (show 1024 * (q : ℝ) ^ (2 * k + 1) ≤ 2 ^ q by linarith)

private lemma graph_bound {k : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.cliqueNum < q * k) (hi : G.indepNum < q * k)
    (hn : 0 < n) (hq : 1 ≤ q) (hk : 2 * k ≤ q)
    (hl : 16 * (q : ℝ) ≤ log n) (hu : log n ≤ 32 * (q : ℝ))
    (hroom : 1024 * q ^ (2 * k + 1) ≤ 2 ^ q) :
    HasManyNonIsomorphicInducedSubgraphs G (exp ((n : ℝ) / (8 * ↑(q ^ (2 * k))))) := by
  classical
  let L := q ^ (2 * k)
  let r := 2 ^ q
  let a := n / r + 1
  have hL : 1 ≤ L := one_le_pow₀ hq
  have hr : 2 ≤ r := Nat.le_self_pow (by omega) 2
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hbound : 1024 * L * q ≤ r := by simpa [L, r, pow_succ, mul_assoc] using hroom
  have hbound' : 1024 * (L : ℝ) * q ≤ r := by exact_mod_cast hbound
  have hLr : L ≤ r := by nlinarith
  have hn' : r ^ 16 ≤ n := by
    have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h : ((2 : ℝ) ^ q) ^ 16 ≤ n := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      norm_num
      linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) q)]
    exact_mod_cast h
  have hd : r * r < n := by
    rw [← sq]
    exact (pow_lt_pow_right₀ (by omega : 1 < r) (by decide : 2 < 16)).trans_le hn'
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (by omega : 0 < r)).trans hd.le
  have har : n ≤ a * r := by
    have hmod := Nat.mod_lt n (by omega : 0 < r)
    have he := Nat.div_add_mod n r
    dsimp [a]
    rw [Nat.succ_mul, mul_comm (n / r)]
    omega
  have har' : (a : ℝ) * r ≤ 2 * n := by
    have : a * r ≤ 2 * n := by
      dsimp [a]
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self n r
      omega
    exact_mod_cast this
  have hcost : (a : ℝ) * (log n + 1) * (8 * L) ≤ n := by
    have hsmall : 16 * (log n + 1) * L ≤ (r : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) L),
        mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) L)]
    linarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) a)]
  have ha : 2 * log n < (a : ℝ) * ↑(r * r) / n := by
    have hrlog : 2 * log n < r := by nlinarith
    rw [Nat.cast_mul, lt_div_iff₀ (by positivity)]
    have hnr : (n : ℝ) ≤ a * (r : ℝ) := by exact_mod_cast har
    linarith [mul_lt_mul_of_pos_right hrlog (by positivity : 0 < (n : ℝ)),
      mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg (α := ℝ) r)]
  have hchoose : (k + q * k).choose k ≤ L := by
    apply (Nat.choose_le_pow _ _).trans
    rw [show L = (q ^ 2) ^ k by rw [← pow_mul]]
    exact Nat.pow_le_pow_left (by nlinarith) k
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, ht⟩ := exists_marks G (marks_estimate hd ha)
  have hp := many_labels G (pattern G t) ht hc hi hchoose (by
    rw [Fintype.card_fin, pow_add]
    exact room_for_blocks hr hLr hn')
  rw [Fintype.card_fin] at hp
  obtain ⟨S, hS, hcnt⟩ := count_patterns G t
  refine ⟨S, hS, ?_⟩
  rw [Set.ncard_coe_finset]
  exact count_estimate hn hL hp hcost hcnt

-- Once `log log n ≥ 2k + 1`, the reciprocal of `8q^(2k)` dominates the requested real power.
private lemma compare_bound {k : ℕ} (hq : 1 ≤ q) (hl : 16 * (q : ℝ) ≤ log n)
    (hll : ((2 * k + 1 : ℕ) : ℝ) ≤ log (log n)) :
    exp ((n : ℝ) * log n ^ (-(1 * log (log n)))) ≤
      exp ((n : ℝ) / (8 * ↑(q ^ (2 * k)))) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 1 ≤ log n := by linarith
  rw [one_mul, Real.rpow_neg (by linarith : 0 ≤ log n), div_eq_mul_inv]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ log n ^ (2 * k + 1) := by
      rw [pow_succ', Nat.cast_pow]
      gcongr <;> linarith
    _ ≤ log n ^ log (log n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog hll

end Estimates

open Real in
/-- For each real $c > 0$ there is a real $C > 0$ such that, for every sufficiently large $n$,
any simple graph on $n$ vertices with clique and independence numbers both at most $c \log n$
has at least $\exp(n (\log n)^{-C \log \log n})$ pairwise non-isomorphic induced subgraphs.
All logarithms are natural.

Sources:
- Alon–Hajnal [AlHa91] (not read; unverified), as credited for Erdős Problems #1036,
  https://www.erdosproblems.com/1036 (not read; unverified).
- Formal Conjectures, record `FC-ErdosProblem1036`, `alon_hajnal` in
  https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean
  (not read; unverified). -/
theorem alonHajnal_holds : alonHajnal := by
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (32 * c)
  refine ⟨1, zero_lt_one, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => ⌊log n / 16⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlog.atTop_div_const (by norm_num : (0 : ℝ) < 16))
  filter_upwards [eventually_gt_atTop 0, hq.eventually_ge_atTop 1,
    hq.eventually_ge_atTop (2 * k), hq.eventually (eventually_room k),
    (tendsto_log_atTop.comp hlog).eventually_ge_atTop (↑(2 * k + 1 : ℕ))]
    with n hn hq1 hqk hr hll G hcG hiG
  let q := ⌊log n / 16⌋₊
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hl : 16 * (q : ℝ) ≤ log n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h : (q : ℝ) ≤ log n / 16 := Nat.floor_le (div_nonneg (log_nonneg hn1) (by norm_num))
    linarith
  have hu : log n ≤ 32 * (q : ℝ) := by
    have h : log n / 16 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hck : c * log n < ↑(q * k) := by
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hu hc.le,
      mul_lt_mul_of_pos_left hk (by linarith : 0 < (q : ℝ))]
  obtain ⟨S, hS, hs⟩ := graph_bound G (q := q) (k := k) (by exact_mod_cast hcG.trans_lt hck)
    (by exact_mod_cast hiG.trans_lt hck) hn hq1 hqk hl hu hr
  exact ⟨S, hS, (compare_bound hq1 hl hll).trans hs⟩

end MathlibExt.GraphTheory.ErdosProblem1036Wanted
