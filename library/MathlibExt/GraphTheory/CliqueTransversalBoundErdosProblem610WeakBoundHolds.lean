/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# A bound on the clique transversal number (Erdős Problem 610, first question)

A clique transversal of a graph `G` is a set of vertices meeting every maximal clique of `G` with at
least two vertices (`IsCliqueTransversal`), and the clique transversal number `τ(G)` is the least
size of such a set (`cliqueTransversalNumber`). This module proves that there is a function
`ω(n) → ∞` such that `τ(G) ≤ n - ω(n) √n` for every graph `G` on `n` vertices
(`cliqueTransversalWeakBound_holds`).

Source: T. F. Bloom, Erdős Problems, Problem #610, https://www.erdosproblems.com/610 (status PROVED
(LEAN)). UnsolvedMath record UM-00002210 (`EP-610`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Maximal cliques are `Maximal G.IsClique`; those with a single vertex (the isolated vertices) are
excluded by `Set.Nontrivial`. Graphs are on `Fin n`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CliqueTransversalBoundErdosProblem610Wanted

/-- `T` is a clique transversal of `G`: it meets every maximal clique of `G` with at least two
vertices (the maximal cliques of size one, the isolated vertices, are not counted). -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ s : Set V, Maximal G.IsClique s → s.Nontrivial → (s ∩ T).Nonempty

/-- The clique transversal number `τ(G)`: the least size of a clique transversal (the whole vertex
set is one). -/
noncomputable def cliqueTransversalNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ T : Finset (Fin n), T.card = k ∧ IsCliqueTransversal G T}

/-- Erdős Problem 610, first question: there is `ω(n) → ∞` with `τ(G) ≤ n - ω(n) √n` for every
graph `G` on `n` vertices. -/
def cliqueTransversalWeakBound : Prop :=
  ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (cliqueTransversalNumber G : ℝ) ≤ n - ω n * Real.sqrt n

open Finset

section GoodSets

variable {V : Type*} {G : SimpleGraph V}

/-- `S` is good: it contains no maximal clique of `G` with at least two vertices. -/
private def Good (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ K : Set V, K ⊆ S → Maximal G.IsClique K → ¬ K.Nontrivial

private lemma Good.mono {S T : Finset V} (hT : Good G T) (h : S ⊆ T) : Good G S :=
  fun K hK => hT K (hK.trans (coe_subset.2 h))

private lemma good_empty : Good G ∅ :=
  fun _ hK _ ⟨_, hx, _⟩ => notMem_empty _ (mem_coe.1 (hK hx))

/-- A set of neighbours of one vertex is good. -/
private lemma good_of_forall_adj {S : Finset V} {v : V} (h : ∀ u ∈ S, G.Adj v u) : Good G S := by
  intro K hK hmax _
  have hvK : v ∈ K := hmax.2 (hmax.1.insert fun u hu _ => h u (hK hu)) (Set.subset_insert v K)
    (Set.mem_insert v K)
  exact G.irrefl (h v (hK hvK))

open scoped Classical in
/-- The neighbours of `v` in `S`. -/
private noncomputable def nbrs (G : SimpleGraph V) (v : V) (S : Finset V) : Finset V :=
  {u ∈ S | G.Adj v u}

private lemma mem_nbrs {v u : V} {S : Finset V} : u ∈ nbrs G v S ↔ u ∈ S ∧ G.Adj v u := by
  simp [nbrs]

variable [DecidableEq V]

private lemma nbrs_insert {v u : V} {S : Finset V} (h : G.Adj v u) :
    nbrs G v (insert u S) = insert u (nbrs G v S) := by
  simp [nbrs, filter_insert, h]

/-- Two nonadjacent vertices that extend `Q` to a good set separately also do so together. -/
private lemma Good.insert_insert {Q : Finset V} {y z : V} (hne : y ≠ z) (hyz : ¬ G.Adj y z)
    (hy : Good G (insert y Q)) (hz : Good G (insert z Q)) : Good G (insert y (insert z Q)) := by
  intro K hK hmax
  by_cases hyK : y ∈ K
  · refine hy K (fun x hx => ?_) hmax
    rcases mem_insert.1 (mem_coe.1 (hK hx)) with rfl | h
    · exact mem_coe.2 (mem_insert_self _ _)
    rcases mem_insert.1 h with rfl | h
    · exact absurd (hmax.1 hyK hx hne) hyz
    · exact mem_coe.2 (mem_insert_of_mem h)
  · refine hz K (fun x hx => ?_) hmax
    rcases mem_insert.1 (mem_coe.1 (hK hx)) with rfl | h
    · exact absurd hx hyK
    · exact mem_coe.2 h

/-- If a good set `S` stops being good when `v` is added, then some neighbour `y ∈ S` of `v`
completes a set `K` of other neighbours of `v` in `S` to a maximal clique through `v`. -/
private lemma exists_of_not_good_insert {S : Finset V} {v : V} (hS : Good G S)
    (h : ¬ Good G (insert v S)) :
    ∃ y ∈ S, G.Adj v y ∧ ∃ K ⊆ nbrs G v (S.erase y),
      Maximal G.IsClique (insert v (insert y (K : Set V))) := by
  classical
  simp only [Good, not_forall, not_not] at h
  obtain ⟨K, hK, hmax, hnt⟩ := h
  have hKS : ∀ x ∈ K, x ≠ v → x ∈ S := fun x hx hxv =>
    (mem_insert.1 (mem_coe.1 (hK hx))).resolve_left hxv
  have hvK : v ∈ K := by
    by_contra hv
    exact hS K (fun x hx => mem_coe.2 (hKS x hx fun h => hv (h ▸ hx))) hmax hnt
  have hadj : ∀ x ∈ K, x ≠ v → G.Adj v x := fun x hx hxv => hmax.1 hvK hx hxv.symm
  obtain ⟨y, hyK, hyv⟩ := hnt.exists_ne v
  refine ⟨y, hKS y hyK hyv, hadj y hyK hyv, {u ∈ nbrs G v (S.erase y) | u ∈ K},
    filter_subset _ _, ?_⟩
  convert hmax using 1
  ext x
  simp only [Set.mem_insert_iff, mem_coe, mem_filter, mem_nbrs, mem_erase]
  constructor
  · rintro (rfl | rfl | h)
    exacts [hvK, hyK, h.2]
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    exact Or.inr (Or.inr ⟨⟨⟨hxy, hKS x hx hxv⟩, hadj x hx hxv⟩, hx⟩)

end GoodSets

section Counting

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- All good sets. -/
private noncomputable def goods (G : SimpleGraph V) : Finset (Finset V) := {S | Good G S}

private lemma mem_goods {S : Finset V} : S ∈ goods G ↔ Good G S := by simp [goods]

variable [DecidableEq V]

/-- The good sets avoiding `v`. -/
private noncomputable def avoid (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  {S ∈ goods G | v ∉ S}

/-- The good sets avoiding `v` that stay good when `v` is added. -/
private noncomputable def extendable (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  {S ∈ avoid G v | insert v S ∈ goods G}

/-- The good sets avoiding `v` that contain exactly `i` neighbours of `v`. -/
private noncomputable def level (G : SimpleGraph V) (v : V) (i : ℕ) : Finset (Finset V) :=
  {S ∈ avoid G v | #(nbrs G v S) = i}

private lemma mem_avoid {v : V} {S : Finset V} : S ∈ avoid G v ↔ Good G S ∧ v ∉ S := by
  simp [avoid, mem_goods]

private lemma mem_extendable {v : V} {S : Finset V} :
    S ∈ extendable G v ↔ S ∈ avoid G v ∧ Good G (insert v S) := by
  simp [extendable, mem_goods]

private lemma mem_level {v : V} {i : ℕ} {S : Finset V} :
    S ∈ level G v i ↔ S ∈ avoid G v ∧ #(nbrs G v S) = i := by
  simp [level]

private lemma level_zero_subset (v : V) : level G v 0 ⊆ extendable G v := by
  intro S hS
  obtain ⟨hS, h0⟩ := mem_level.1 hS
  refine mem_extendable.2 ⟨hS, by_contra fun h => ?_⟩
  obtain ⟨y, hy, hvy, -⟩ := exists_of_not_good_insert (mem_avoid.1 hS).1 h
  exact notMem_empty y (card_eq_zero.1 h0 ▸ mem_nbrs.2 ⟨hy, hvy⟩)

open scoped Classical in
/-- The neighbours of `v` outside `Q` that extend `Q` to a good set and complete `K` to a maximal
clique through `v`. -/
private noncomputable def completing (G : SimpleGraph V) (v : V) (Q K : Finset V) : Finset V :=
  {y | y ∉ Q ∧ G.Adj v y ∧ Good G (insert y Q) ∧
    Maximal G.IsClique (insert v (insert y (K : Set V)))}

open scoped Classical in
/-- The ordered pairs of distinct neighbours of `v` outside `Q` that together extend `Q` to a good
set. -/
private noncomputable def pairs (G : SimpleGraph V) (v : V) (Q : Finset V) : Finset (V × V) :=
  {p | p.1 ≠ p.2 ∧ (p.1 ∉ Q ∧ p.2 ∉ Q) ∧ (G.Adj v p.1 ∧ G.Adj v p.2) ∧
    Good G (insert p.1 (insert p.2 Q))}

/-- The vertices completing `K ⊆ Q` are pairwise nonadjacent, so any two of them extend `Q`. -/
private lemma offDiag_completing_subset {v : V} {Q K : Finset V} (hK : K ⊆ Q) :
    (completing G v Q K).offDiag ⊆ pairs G v Q := by
  rintro ⟨y, z⟩ h
  obtain ⟨hy, hz, hne⟩ := mem_offDiag.1 h
  simp only [completing, mem_filter, mem_univ, true_and] at hy hz
  obtain ⟨hyQ, hvy, hy, hmy⟩ := hy
  obtain ⟨hzQ, hvz, hz, hmz⟩ := hz
  have hyz : ¬ G.Adj y z := by
    intro hyz
    have hcl : G.IsClique (insert z (insert v (insert y (K : Set V)))) := by
      refine hmy.1.insert fun b hb hzb => ?_
      rcases hb with rfl | rfl | hb
      · exact hvz.symm
      · exact hyz.symm
      · exact hmz.1 (by simp) (by simp [hb]) hzb
    rcases hmy.2 hcl (Set.subset_insert _ _) (Set.mem_insert _ _) with rfl | rfl | h
    · exact G.irrefl hvz
    · exact hne rfl
    · exact hzQ (hK h)
  simp only [pairs, mem_filter, mem_univ, true_and]
  exact ⟨hne, ⟨hyQ, hzQ⟩, ⟨hvy, hvz⟩, hy.insert_insert hne hyz hz⟩

/-- Few vertices complete a given `K ⊆ Q`, unless many pairs of vertices extend `Q`. -/
private lemma mul_card_completing_le {v : V} {Q K : Finset V} (hK : K ⊆ Q) (B : ℕ) :
    B * #(completing G v Q K) ≤ B ^ 2 + #(pairs G v Q) := by
  have h := card_le_card (offDiag_completing_subset (G := G) (v := v) hK)
  rw [offDiag_card] at h
  set t := #(completing G v Q K)
  have ht : t ≤ t * t := Nat.le_mul_self t
  zify [ht] at h ⊢
  rcases le_or_gt t B with h1 | h1
  · have : (t : ℤ) ≤ B := by exact_mod_cast h1
    nlinarith [Int.natCast_nonneg t]
  · have : (B : ℤ) + 1 ≤ t := by exact_mod_cast h1
    nlinarith [Int.natCast_nonneg B]

/-- Double counting of the pairs that extend a good set with `i` neighbours of `v`. -/
private lemma sum_card_pairs_le (v : V) (i : ℕ) :
    ∑ Q ∈ level G v i, #(pairs G v Q) ≤ (i + 2) ^ 2 * #(avoid G v) := by
  calc ∑ Q ∈ level G v i, #(pairs G v Q)
      ≤ ∑ S ∈ level G v (i + 2), #(nbrs G v S ×ˢ nbrs G v S) := by
        rw [← card_sigma, ← card_sigma]
        refine card_le_card_of_injOn (fun q => ⟨insert q.2.1 (insert q.2.2 q.1), q.2⟩) ?_ ?_
        · rintro ⟨Q, y, z⟩ h
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, pairs, mem_filter, mem_univ,
            true_and] at h ⊢
          obtain ⟨hQ, hne, ⟨hyQ, hzQ⟩, ⟨hvy, hvz⟩, hg⟩ := h
          obtain ⟨hQ, hi⟩ := mem_level.1 hQ
          refine ⟨mem_level.2 ⟨mem_avoid.2 ⟨hg, ?_⟩, ?_⟩, ?_⟩
          · simp [(mem_avoid.1 hQ).2, hvy.ne, hvz.ne]
          · rw [nbrs_insert hvy, nbrs_insert hvz, card_insert_of_notMem, card_insert_of_notMem, hi]
            · simp [mem_nbrs, hzQ]
            · simp [mem_nbrs, hyQ, hne]
          · simp [mem_nbrs, hvy, hvz]
        · rintro ⟨Q, y, z⟩ h ⟨Q', y', z'⟩ h' heq
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, pairs, mem_filter, mem_univ,
            true_and] at h h'
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
          obtain ⟨heq, rfl, rfl⟩ := heq
          have e (P : Finset V) (hy : y ∉ P) (hz : z ∉ P) :
              ((insert y (insert z P)).erase y).erase z = P := by
            rw [erase_insert (by simp [hy, h.2.1]), erase_insert hz]
          rw [← e Q h.2.2.1.1 h.2.2.1.2, heq, e Q' h'.2.2.1.1 h'.2.2.1.2]
    _ = ∑ S ∈ level G v (i + 2), (i + 2) ^ 2 := sum_congr rfl fun S hS => by
        rw [card_product, (mem_level.1 hS).2, sq]
    _ = (i + 2) ^ 2 * #(level G v (i + 2)) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))

/-- The good sets with `i + 1` neighbours of `v` that stop being good when `v` is added are few,
compared with those with `i` neighbours of `v` and with all good sets avoiding `v`. -/
private lemma mul_card_level_sdiff_le (v : V) (i B : ℕ) :
    B * #(level G v (i + 1) \ extendable G v) ≤
      2 ^ i * (B ^ 2 * #(level G v i) + (i + 2) ^ 2 * #(avoid G v)) := by
  have h1 : #(level G v (i + 1) \ extendable G v) ≤
      ∑ Q ∈ level G v i, ∑ K ∈ (nbrs G v Q).powerset, #(completing G v Q K) := by
    refine (card_le_card (t := (level G v i).biUnion fun Q => (nbrs G v Q).powerset.biUnion
      fun K => (completing G v Q K).image (insert · Q)) fun S hS => ?_).trans <|
      card_biUnion_le.trans <| sum_le_sum fun Q _ => card_biUnion_le.trans <|
      sum_le_sum fun K _ => card_image_le
    obtain ⟨hS, hb⟩ := mem_sdiff.1 hS
    obtain ⟨hS, hi⟩ := mem_level.1 hS
    obtain ⟨hg, hvS⟩ := mem_avoid.1 hS
    obtain ⟨y, hy, hvy, K, hK, hmax⟩ :=
      exists_of_not_good_insert hg fun h => hb (mem_extendable.2 ⟨hS, h⟩)
    have hyS : insert y (S.erase y) = S := insert_erase hy
    simp only [mem_biUnion, mem_image, mem_powerset]
    refine ⟨S.erase y, mem_level.2 ⟨mem_avoid.2 ⟨hg.mono (erase_subset _ _), ?_⟩, ?_⟩, K, hK, y,
      ?_, hyS⟩
    · exact fun h => hvS (mem_of_mem_erase h)
    · rw [← hyS, nbrs_insert hvy, card_insert_of_notMem (by simp [mem_nbrs])] at hi
      exact Nat.succ_injective hi
    · simp only [completing, mem_filter, mem_univ, true_and, hyS]
      exact ⟨notMem_erase _ _, hvy, hg, hmax⟩
  calc B * #(level G v (i + 1) \ extendable G v)
      ≤ ∑ Q ∈ level G v i, ∑ K ∈ (nbrs G v Q).powerset, B * #(completing G v Q K) := by
        simp only [← mul_sum]
        exact Nat.mul_le_mul_left B h1
    _ ≤ ∑ Q ∈ level G v i, ∑ K ∈ (nbrs G v Q).powerset, (B ^ 2 + #(pairs G v Q)) :=
        sum_le_sum fun Q _ => sum_le_sum fun K hK =>
          mul_card_completing_le (fun x hx => (mem_nbrs.1 (mem_powerset.1 hK hx)).1) B
    _ = ∑ Q ∈ level G v i, 2 ^ i * (B ^ 2 + #(pairs G v Q)) := sum_congr rfl fun Q hQ => by
        rw [sum_const, card_powerset, (mem_level.1 hQ).2, smul_eq_mul]
    _ = 2 ^ i * (B ^ 2 * #(level G v i) + ∑ Q ∈ level G v i, #(pairs G v Q)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm (B ^ 2)]
    _ ≤ _ := by
        gcongr
        exact sum_card_pairs_le v i

/-- Every good set avoiding `v` has at least `k` neighbours of `v` or lies in a level below `k`. -/
private lemma mul_card_avoid_le (v : V) (k : ℕ) :
    k * #(avoid G v) ≤ ∑ S ∈ avoid G v, #(nbrs G v S) + k * ∑ i ∈ range k, #(level G v i) := by
  simp only [level, card_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun S _ => ?_
  rcases lt_or_ge #(nbrs G v S) k with h | h
  · rw [sum_ite_eq, ite_eq_left (mem_range.2 h)]
    omega
  · exact h.trans (Nat.le_add_right _ _)

/-- At least half of the good sets avoid `v`. -/
private lemma card_goods_le (v : V) : #(goods G) ≤ 2 * #(avoid G v) := by
  have h : #{S ∈ goods G | v ∈ S} ≤ #(avoid G v) := by
    refine card_le_card_of_injOn (fun S => S.erase v) (fun S hS => ?_) fun S hS T hT h => ?_
    · exact mem_coe.2 (mem_avoid.2 ⟨(mem_goods.1 (mem_filter.1 (mem_coe.1 hS)).1).mono
        (erase_subset _ _), notMem_erase _ _⟩)
    · rw [← insert_erase (mem_filter.1 (mem_coe.1 hS)).2,
        ← insert_erase (mem_filter.1 (mem_coe.1 hT)).2]
      exact congrArg (insert v) h
  rw [← card_filter_add_card_filter_not (s := goods G) (v ∈ ·), two_mul]
  exact Nat.add_le_add_right h _

/-- Adding `v` turns the extendable good sets into distinct good sets containing `v`. -/
private lemma card_extendable_le (v : V) : #(extendable G v) ≤ #{S ∈ goods G | v ∈ S} := by
  refine card_le_card_of_injOn (insert v ·) (fun S hS => ?_) fun S hS T hT h => ?_
  · exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 (mem_coe.1 hS)).2, mem_insert_self _ _⟩)
  · rw [← erase_insert (mem_avoid.1 (mem_extendable.1 (mem_coe.1 hS)).1).2,
      ← erase_insert (mem_avoid.1 (mem_extendable.1 (mem_coe.1 hT)).1).2]
    exact congrArg (erase · v) h

end Counting

/-- For every `E` there is an `A`, the same for all graphs, such that `E` times the number of good
sets avoiding `v` with exactly `i` neighbours of `v` is at most the number of good sets avoiding `v`
plus `A` times the number of those that stay good when `v` is added. -/
private lemma exists_mul_card_level_le (i : ℕ) : ∀ E : ℕ, ∃ A : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
      E * #(level G v i) ≤ A * #(extendable G v) + #(avoid G v) := by
  induction i with
  | zero => exact fun E => ⟨E, fun n G v => (Nat.mul_le_mul_left E
      (card_le_card (level_zero_subset v))).trans (Nat.le_add_right _ _)⟩
  | succ i ih =>
    intro E
    set B := 2 * (E + 1) * 2 ^ i * (i + 2) ^ 2 with hB
    obtain ⟨A, hA⟩ := ih (2 * (E + 1) * 2 ^ i * B)
    refine ⟨E + A, fun n G v => ?_⟩
    have h1 := mul_card_level_sdiff_le (G := G) v i B
    have h2 := hA n G v
    have h3 : #(level G v (i + 1)) ≤ #(level G v (i + 1) \ extendable G v) + #(extendable G v) :=
      card_le_card_sdiff_add_card
    generalize #(level G v (i + 1) \ extendable G v) = c at h1 h3
    generalize #(level G v (i + 1)) = l at h3 ⊢
    generalize #(level G v i) = f at h1 h2
    generalize #(extendable G v) = g at h2 h3 ⊢
    generalize #(avoid G v) = F at h1 h2 ⊢
    have h4 : 2 * (E + 1) * c ≤ A * g + 2 * F := by
      refine Nat.le_of_mul_le_mul_left (c := B) ?_ (by positivity)
      calc B * (2 * (E + 1) * c) = 2 * (E + 1) * (B * c) := by ring
        _ ≤ 2 * (E + 1) * (2 ^ i * (B ^ 2 * f + (i + 2) ^ 2 * F)) := Nat.mul_le_mul_left _ h1
        _ = B * (2 * (E + 1) * 2 ^ i * B * f) + 2 * (E + 1) * 2 ^ i * (i + 2) ^ 2 * F := by ring
        _ = B * (2 * (E + 1) * 2 ^ i * B * f + F) := by rw [← hB]; ring
        _ ≤ B * (A * g + 2 * F) := Nat.mul_le_mul_left _ (by omega)
    calc E * l ≤ E * (c + g) := Nat.mul_le_mul_left _ h3
      _ ≤ (E + A) * g + F := by nlinarith

/-- If every good set has at most `M` elements, then `n k ≤ 4 M² + 2 A M`, where `A` depends only
on `k`. -/
private lemma exists_mul_le (k : ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : ℕ),
    (∀ S, Good G S → #S ≤ M) → n * k ≤ 4 * M ^ 2 + 2 * A * M := by
  classical
  choose A hA using fun i => exists_mul_card_level_le i (2 * k)
  refine ⟨∑ i ∈ range k, A i, fun n G M hM => ?_⟩
  set a := ∑ i ∈ range k, A i
  have h1 (v : Fin n) : k * #(goods G) ≤
      4 * ∑ S ∈ goods G, #(nbrs G v S) + 2 * a * #{S ∈ goods G | v ∈ S} := by
    have h2 : 2 * k * ∑ i ∈ range k, #(level G v i) ≤
        a * #(extendable G v) + k * #(avoid G v) := by
      rw [mul_sum, sum_mul]
      refine (sum_le_sum fun i _ => hA i n G v).trans_eq ?_
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
    have h3 := mul_card_avoid_le (G := G) v k
    have h4 : ∑ S ∈ avoid G v, #(nbrs G v S) ≤ ∑ S ∈ goods G, #(nbrs G v S) :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h5 := Nat.mul_le_mul_left k (card_goods_le (G := G) v)
    have h6 := Nat.mul_le_mul_left a (card_extendable_le (G := G) v)
    nlinarith
  have h2 (S : Finset (Fin n)) (hS : S ∈ goods G) : ∑ v, #(nbrs G v S) ≤ M ^ 2 := by
    simp only [nbrs, card_filter]
    rw [sum_comm]
    calc ∑ u ∈ S, ∑ v, (if G.Adj v u then 1 else 0) ≤ ∑ u ∈ S, M := by
          refine sum_le_sum fun u _ => ?_
          rw [← card_filter]
          exact hM _ (good_of_forall_adj (v := u) fun w hw => (mem_filter.1 hw).2.symm)
      _ ≤ M ^ 2 := by
          rw [sum_const, smul_eq_mul, sq]
          exact Nat.mul_le_mul_right _ (hM S (mem_goods.1 hS))
  refine Nat.le_of_mul_le_mul_right (c := #(goods G)) ?_ (card_pos.2 ⟨∅, mem_goods.2 good_empty⟩)
  calc n * k * #(goods G) = ∑ v : Fin n, k * #(goods G) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    _ ≤ ∑ v : Fin n, (4 * ∑ S ∈ goods G, #(nbrs G v S) + 2 * a * #{S ∈ goods G | v ∈ S}) :=
        sum_le_sum fun v _ => h1 v
    _ = 4 * ∑ S ∈ goods G, ∑ v, #(nbrs G v S) + 2 * a * ∑ S ∈ goods G, #S := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
        simp only [card_filter]
        rw [sum_comm (s := univ)]
        simp
    _ ≤ 4 * ∑ S ∈ goods G, M ^ 2 + 2 * a * ∑ S ∈ goods G, M := by
        gcongr with S hS S hS
        · exact h2 S hS
        · exact hM S (mem_goods.1 hS)
    _ = _ := by
        simp only [sum_const, smul_eq_mul]
        ring

/-- The complement of a good set is a clique transversal, so `τ(G) + |S| ≤ n` for good `S`. -/
private lemma cliqueTransversalNumber_add_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hS : Good G S) : cliqueTransversalNumber G + #S ≤ n := by
  have h : cliqueTransversalNumber G ≤ #Sᶜ := by
    refine Nat.sInf_le ⟨Sᶜ, rfl, fun K hK hnt => ?_⟩
    rw [coe_compl, Set.inter_compl_nonempty_iff]
    exact fun h => hS K h hK hnt
  have := card_add_card_compl S
  rw [Fintype.card_fin] at this
  omega

/-- For every `C`, all graphs on sufficiently many vertices `n` satisfy `C √n ≤ n - τ(G)`. -/
private lemma eventually_mul_sqrt_le (C : ℝ) : ∀ᶠ n : ℕ in Filter.atTop,
    0 < √(n : ℝ) ∧ ∀ G : SimpleGraph (Fin n), C * √n ≤ n - cliqueTransversalNumber G := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * C ^ 2 + 1)
  obtain ⟨A, hA⟩ := exists_mul_le k
  filter_upwards [Filter.eventually_gt_atTop ⌈(2 * A * |C|) ^ 2⌉₊] with n hn
  have hs : 2 * A * |C| < √n :=
    Real.lt_sqrt_of_sq_lt ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn))
  have hs0 : 0 < √(n : ℝ) := lt_of_le_of_lt (by positivity) hs
  refine ⟨hs0, fun G => ?_⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image (goods G) card ⟨∅, mem_goods.2 good_empty⟩
  have h1 : (n : ℝ) * k ≤ 4 * (#S : ℝ) ^ 2 + 2 * A * #S := by
    exact_mod_cast hA n G #S fun T hT => hmax T (mem_goods.2 hT)
  have h2 : (cliqueTransversalNumber G : ℝ) + #S ≤ n := by
    exact_mod_cast cliqueTransversalNumber_add_card_le (mem_goods.1 hS)
  suffices h : C * √n ≤ #S by linarith
  by_contra! h
  have hn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h3 : (#S : ℝ) ^ 2 ≤ C ^ 2 * n := by
    rw [← hn2, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.le 2
  have h4 : 2 * A * (#S : ℝ) ≤ 2 * A * |C| * √n := by
    rw [mul_assoc _ |C|]
    exact mul_le_mul_of_nonneg_left (h.le.trans (by gcongr; exact le_abs_self C)) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) n),
    mul_lt_mul_of_pos_right hs hs0]

/--
Resolved true: the bound `τ(G) ≤ n - c √(n log n)` of the second question, which follows from the
clique colouring theorem of Joret, Micek, Reed and Smid, gives this with `ω(n) = c √(log n)`;
erdosproblems.com/610 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#610, https://www.erdosproblems.com/610 (status PROVED (LEAN)); resolution: G. Joret, P. Micek, B.
Reed and M. Smid, Tight bounds on the clique chromatic number, Electron. J. Combin. (2021), Paper
No. 3.51, erdosproblems.com/610: every n-vertex graph has a vertex colouring with k ≪ (n / log
n)^{1/2} colours in which every maximal clique other than an isolated vertex has two colours; the
union of all colour classes but the largest gives τ(G) ≤ n - c √(n log n),
https://www.erdosproblems.com/610.
-/
public theorem cliqueTransversalWeakBound_holds : cliqueTransversalWeakBound := by
  refine ⟨fun n => ⨅ G : SimpleGraph (Fin n), ((n : ℝ) - cliqueTransversalNumber G) / √n,
    Filter.tendsto_atTop.2 fun C => ?_, fun n G => ?_⟩
  · filter_upwards [eventually_mul_sqrt_le C] with n hn
    exact le_ciInf fun G => (le_div_iff₀ hn.1).2 (hn.2 G)
  · have h0 : (cliqueTransversalNumber G : ℝ) ≤ n := by
      exact_mod_cast cliqueTransversalNumber_add_card_le (G := G) good_empty
    have h1 := mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range fun G : SimpleGraph (Fin n) =>
      ((n : ℝ) - cliqueTransversalNumber G) / √n).bddBelow G) (Real.sqrt_nonneg n)
    rcases eq_or_ne √(n : ℝ) 0 with h | h
    · rwa [h, mul_zero, sub_zero]
    · rw [div_mul_cancel₀ _ h] at h1
      linarith

end MathlibExt.GraphTheory.CliqueTransversalBoundErdosProblem610Wanted
