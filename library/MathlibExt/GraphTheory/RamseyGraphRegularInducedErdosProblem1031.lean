/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Regular induced subgraphs of Ramsey graphs (Erdős Problem 1031)

Erdős Problem 1031 (Erdős, Fajtlowicz and Staton): if `G` is a graph on `n` vertices with no trivial
(empty or complete) induced subgraph on `≥ 10 log n` vertices, must `G` contain an induced
non-trivial regular subgraph on `≫ log n` vertices?

This file states the problem as `ramseyGraphLargeRegularInduced` and proves it in
`ramseyGraphLargeRegularInduced_holds`, with `c = 1 / 64`. The proof is elementary and does not
go through universality. Let `t = ⌈10 log n⌉` and `m = ⌊log n / 64⌋`, so that no clique and no
independent set has `t` vertices.

* By the Erdős–Szekeres bound, every vertex set with at least `(m + t).choose m` vertices contains
  an `m`-clique.
* Let `A` be a clique of maximum size. For each `(m - 1)`-subset `D` of `A`, the vertices outside
  `A` adjacent to all of `A \ D` contain no `m`-clique (it would extend `A \ D` to a clique larger
  than `A`), so they are fewer than `(m + t).choose m`. Every other vertex outside `A` is
  non-adjacent to all of some `m`-subset of `A`. Counting, some `m`-subset `S` of `A` has at least
  `(m + t).choose m` common non-neighbours outside `A` once `t + (m + t).choose m ^ 2 ≤ n`, and they
  contain an `m`-clique `Q`.
* `S ∪ Q` is two disjoint `m`-cliques with no edge between them: it has `2 * m ≥ log n / 64`
  vertices, it induces an `(m - 1)`-regular graph, and it is neither a clique nor an independent
  set since `2 ≤ m`.
* The bound `(m + t).choose m ≤ 4096 ^ m` and `2 ^ (64 * m) ≤ n` give
  `t + (m + t).choose m ^ 2 ≤ n` once `log n ≥ 128`.

## References

* T. F. Bloom, Erdős Problems, Problem #1031, https://www.erdosproblems.com/1031.
* H. J. Prömel and V. Rödl, Non-Ramsey graphs are c log n-universal, J. Combin. Theory Ser. A
  (1999), 379–384.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1031, https://www.erdosproblems.com/1031 (status
PROVED). UnsolvedMath record UM-30007136 (`EP-1031`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`log` is the natural logarithm (another base only rescales the constants). The statement is for all
large `n`: for small `n` every graph satisfies the hypothesis while graphs on at most `3` vertices
have no non-trivial regular induced subgraph. Regular means every vertex of the induced subgraph has
the same number of neighbours in it.
-/

/-- Erdős Problem 1031: there is `c > 0` such that, for all large `n`, every graph on `n` vertices
with no clique and no independent set of size at least `10 log n` has an induced subgraph on at
least `c log n` vertices that is regular and neither complete nor empty. -/
def ramseyGraphLargeRegularInduced : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (∀ s : Finset (Fin n), (G.IsClique (s : Set (Fin n)) ∨ G.IsIndepSet (s : Set (Fin n))) →
      (s.card : ℝ) < 10 * Real.log n) →
    ∃ s : Finset (Fin n), c * Real.log n ≤ s.card ∧
      (∃ d : ℕ, ∀ v ∈ s, (G.neighborSet v ∩ (s : Set (Fin n))).ncard = d) ∧
      ¬ G.IsClique (s : Set (Fin n)) ∧ ¬ G.IsIndepSet (s : Set (Fin n))

section Aux

variable {V : Type*} (G : SimpleGraph V)

/-- Ramsey's theorem with a binomial bound: a vertex set with at least `(p + q).choose p` vertices
contains a `p`-clique or a `q`-independent set. -/
lemma exists_clique_or_indep : ∀ (p q : ℕ) (W : Finset V), (p + q).choose p ≤ W.card →
    (∃ S ⊆ W, S.card = p ∧ G.IsClique (S : Set V)) ∨
      (∃ S ⊆ W, S.card = q ∧ G.IsIndepSet (S : Set V))
  | 0, _, _, _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | _ + 1, 0, _, _ => Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | p + 1, q + 1, W, hW => by
    classical
    have hpos : 0 < W.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    set N := (W.erase v).filter (G.Adj v) with hNdef
    set M := (W.erase v).filter (fun w => ¬ G.Adj v w) with hMdef
    have hNM : N.card + M.card = W.card - 1 := by
      rw [hNdef, hMdef, Finset.card_filter_add_card_filter_not,
        Finset.card_erase_of_mem hv]
    have hrec : (p + 1 + (q + 1)).choose (p + 1) =
        (p + (q + 1)).choose p + (p + 1 + q).choose (p + 1) := by
      rw [show p + 1 + (q + 1) = (p + 1 + q) + 1 by omega, Nat.choose_succ_succ,
        show p + 1 + q = p + (q + 1) by omega]
    have hNW : N ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hMW : M ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    by_cases hN : (p + (q + 1)).choose p ≤ N.card
    · rcases exists_clique_or_indep p (q + 1) N hN with ⟨S, hS, hc, hcl⟩ | ⟨S, hS, hc, hi⟩
      · have hvS : v ∉ S := fun h => by simpa [hNdef] using hS h
        refine Or.inl ⟨insert v S, Finset.insert_subset hv (hS.trans hNW), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvS, hc]
        · rw [Finset.coe_insert]
          exact hcl.insert fun b hb _ => (Finset.mem_filter.mp (hS hb)).2
      · exact Or.inr ⟨S, hS.trans hNW, hc, hi⟩
    · have hM : (p + 1 + q).choose (p + 1) ≤ M.card := by omega
      rcases exists_clique_or_indep (p + 1) q M hM with ⟨S, hS, hc, hcl⟩ | ⟨S, hS, hc, hi⟩
      · exact Or.inl ⟨S, hS.trans hMW, hc, hcl⟩
      · have hvS : v ∉ S := fun h => by simpa [hMdef] using hS h
        refine Or.inr ⟨insert v S, Finset.insert_subset hv (hS.trans hMW), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvS, hc]
        · rw [Finset.coe_insert]
          intro x hx y hy hxy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hS hy)).2
          · exact fun h => (Finset.mem_filter.mp (hS hx)).2 (G.adj_symm h)
          · exact hi hx hy hxy

/-- In a finite graph with no clique and no independent set of size `t`, and at least
`t + (m + t).choose m ^ 2` vertices, there are two disjoint `m`-cliques with no edge between
them. -/
private lemma exists_two_cliques [Fintype V] (m t : ℕ) (hm : 1 ≤ m)
    (hind : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card < t)
    (hcl : ∀ S : Finset V, G.IsClique (S : Set V) → S.card < t)
    (hn : t + ((m + t).choose m) ^ 2 ≤ Fintype.card V) :
    ∃ P Q : Finset V, P.card = m ∧ Q.card = m ∧ Disjoint P Q ∧ G.IsClique (P : Set V) ∧
      G.IsClique (Q : Set V) ∧ ∀ u ∈ P, ∀ w ∈ Q, ¬ G.Adj u w := by
  classical
  set R := (m + t).choose m with hRdef
  have key : ∀ W : Finset V, R ≤ W.card → ∃ S ⊆ W, S.card = m ∧ G.IsClique (S : Set V) := by
    intro W hW
    rcases exists_clique_or_indep G m t W hW with h | ⟨S, -, hc, hi⟩
    · exact h
    · exact absurd (hind S hi) (by omega)
  obtain ⟨A, hA, hAmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset V => G.IsClique (s : Set V)) Finset.card
    ⟨∅, by simp⟩
  have hAcl : G.IsClique (A : Set V) := (Finset.mem_filter.mp hA).2
  have hAmax' : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ A.card :=
    fun s hs => hAmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have hAt : A.card < t := hcl A hAcl
  have hRpos : 1 ≤ R := Nat.choose_pos (by omega)
  have hmA : m ≤ A.card := by
    obtain ⟨S, -, hc, hS⟩ := key Finset.univ (by rw [Finset.card_univ]; nlinarith)
    exact hc ▸ hAmax' S hS
  set X : Finset V → Finset V :=
    fun S => (Finset.univ \ A).filter (fun w => ∀ u ∈ S, ¬ G.Adj u w) with hXdef
  by_cases hX : ∃ S ∈ A.powersetCard m, R ≤ (X S).card
  · obtain ⟨S, hS, hSX⟩ := hX
    obtain ⟨Q, hQ, hQc, hQcl⟩ := key _ hSX
    rw [Finset.mem_powersetCard] at hS
    have hQX : ∀ w ∈ Q, w ∉ A ∧ ∀ u ∈ S, ¬ G.Adj u w := fun w hw => by
      simpa [hXdef] using hQ hw
    refine ⟨S, Q, hS.2, hQc, ?_, hAcl.subset (by exact_mod_cast hS.1), hQcl,
      fun u hu w hw => (hQX w hw).2 u hu⟩
    exact Finset.disjoint_left.mpr fun u hu huQ => (hQX u huQ).1 (hS.1 hu)
  · exfalso
    push Not at hX
    set Y : Finset V → Finset V :=
      fun D => (Finset.univ \ A).filter (fun w => ∀ u ∈ A \ D, G.Adj u w) with hYdef
    have hY : ∀ D ∈ A.powersetCard (m - 1), (Y D).card < R := by
      intro D hD
      by_contra h
      push Not at h
      obtain ⟨B, hB, hBc, hBcl⟩ := key _ h
      rw [Finset.mem_powersetCard] at hD
      have hBY : ∀ w ∈ B, w ∉ A ∧ ∀ u ∈ A \ D, G.Adj u w := fun w hw => by
        simpa [hYdef] using hB hw
      have hdisj : Disjoint (A \ D) B :=
        Finset.disjoint_left.mpr fun u hu huB => (hBY u huB).1 (Finset.mem_sdiff.mp hu).1
      have hcl' : G.IsClique ((A \ D ∪ B : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hAcl (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
        · exact (hBY y hy).2 x hx
        · exact G.adj_symm ((hBY x hx).2 y hy)
        · exact hBcl hx hy hxy
      have hcard : (A \ D ∪ B).card = A.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hD.1, hBc, hD.2]
        omega
      have := hAmax' _ hcl'
      omega
    have hcover : Finset.univ \ A ⊆
        (A.powersetCard (m - 1)).biUnion Y ∪ (A.powersetCard m).biUnion X := by
      intro w hw
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
      by_cases h : m ≤ (A.filter fun u => ¬ G.Adj u w).card
      · obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩)
        · exact Finset.mem_powersetCard.mpr ⟨hS1.trans (Finset.filter_subset _ _), hS2⟩
        · exact Finset.mem_filter.mpr ⟨hw, fun u hu => (Finset.mem_filter.mp (hS1 hu)).2⟩
      · obtain ⟨D, hD1, hD2, hD3⟩ := Finset.exists_subsuperset_card_eq
          (Finset.filter_subset (fun u => ¬ G.Adj u w) A) (n := m - 1) (by omega) (by omega)
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨D, ?_, ?_⟩)
        · exact Finset.mem_powersetCard.mpr ⟨hD2, hD3⟩
        · refine Finset.mem_filter.mpr ⟨hw, fun u hu => ?_⟩
          obtain ⟨huA, huD⟩ := Finset.mem_sdiff.mp hu
          by_contra hadj
          exact huD (hD1 (Finset.mem_filter.mpr ⟨huA, hadj⟩))
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le ((A.powersetCard (m - 1)).biUnion Y)
      ((A.powersetCard m).biUnion X)
    have h3 := Finset.card_biUnion_le_card_mul (A.powersetCard (m - 1)) Y R
      (fun D hD => (hY D hD).le)
    have h4 := Finset.card_biUnion_le_card_mul (A.powersetCard m) X R
      (fun S hS => (hX S hS).le)
    rw [Finset.card_powersetCard] at h3 h4
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
    have h5 : A.card.choose (m - 1) + A.card.choose m ≤ R := by
      have : A.card.choose (m - 1) + A.card.choose m = (A.card + 1).choose m := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp [Nat.choose_succ_succ]
      rw [this, hRdef]
      exact Nat.choose_le_choose m (by omega)
    have h6 : (A.card.choose (m - 1) + A.card.choose m) * R ≤ R * R :=
      Nat.mul_le_mul_right R h5
    have h7 : A.card.choose (m - 1) * R + A.card.choose m * R ≤ R * R := by
      rw [← add_mul]
      exact h6
    rw [sq] at hn
    generalize A.card.choose (m - 1) * R = x at h3 h7
    generalize A.card.choose m * R = y at h4 h7
    generalize R * R = z at hn h7
    omega

/-- Two disjoint `m`-cliques with no edge between them form a vertex set of size `2 * m` that
induces an `(m - 1)`-regular graph which is neither complete nor empty when `2 ≤ m`. -/
private lemma two_cliques_regular (m : ℕ) (hm : 2 ≤ m) (P Q : Finset V) (hPc : P.card = m)
    (hQc : Q.card = m) (hPQd : Disjoint P Q) (hP : G.IsClique (P : Set V))
    (hQ : G.IsClique (Q : Set V)) (hPQ : ∀ u ∈ P, ∀ w ∈ Q, ¬ G.Adj u w) [DecidableEq V] :
    (P ∪ Q).card = 2 * m ∧
      (∃ d : ℕ, ∀ v ∈ P ∪ Q, (G.neighborSet v ∩ ((P ∪ Q : Finset V) : Set V)).ncard = d) ∧
      ¬ G.IsClique ((P ∪ Q : Finset V) : Set V) ∧ ¬ G.IsIndepSet ((P ∪ Q : Finset V) : Set V) := by
  refine ⟨by rw [Finset.card_union_of_disjoint hPQd, hPc, hQc]; ring, ⟨m - 1, ?_⟩, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have : G.neighborSet v ∩ ((P ∪ Q : Finset V) : Set V) = ((P.erase v : Finset V) : Set V) := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.coe_union,
          Set.mem_union, Finset.mem_coe, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hadj, hw | hw⟩
          · exact ⟨hw, (G.ne_of_adj hadj).symm⟩
          · exact absurd hadj (hPQ v hv w hw)
        · rintro ⟨hw, hne⟩
          exact ⟨hP hv hw (Ne.symm hne), Or.inl hw⟩
      rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem hv, hPc]
    · have : G.neighborSet v ∩ ((P ∪ Q : Finset V) : Set V) = ((Q.erase v : Finset V) : Set V) := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.coe_union,
          Set.mem_union, Finset.mem_coe, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hadj, hw | hw⟩
          · exact absurd (G.adj_symm hadj) (hPQ w hw v hv)
          · exact ⟨hw, (G.ne_of_adj hadj).symm⟩
        · rintro ⟨hw, hne⟩
          exact ⟨hQ hv hw (Ne.symm hne), Or.inr hw⟩
      rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem hv, hQc]
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    intro h
    have hne : u ≠ w := fun huw => Finset.disjoint_left.mp hPQd hu (huw ▸ hw)
    exact hPQ u hu w hw (h (by simp [hu]) (by simp [hw]) hne)
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    intro h
    exact h (by simp [ha]) (by simp [hb]) hab (hP ha hb hab)

end Aux

/-- `C(m + t, m) ≤ 4096 ^ m` when `t ≤ 1000 * m`. -/
private lemma choose_le_pow (m t : ℕ) (ht : t ≤ 1000 * m) : (m + t).choose m ≤ 4096 ^ m := by
  have h1 : (m + t).choose m ≤ (1001 * m).choose m := Nat.choose_le_choose m (by omega)
  have h2 : (((1001 * m).choose m : ℕ) : ℝ) ≤ 4096 ^ m := by
    have hhalf : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2))
      rw [Real.exp_neg] at h
      have hpos := Real.exp_pos (1 / 2)
      nlinarith [mul_inv_cancel₀ hpos.ne']
    have hfac : (m : ℝ) ^ m / m.factorial ≤ 4 ^ m := by
      refine (Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m).trans ?_
      rw [show (m : ℝ) = ((2 * m : ℕ) : ℝ) * (1 / 2) by push_cast; ring, Real.exp_nat_mul,
        pow_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2).trans (by norm_num)) m
    calc (((1001 * m).choose m : ℕ) : ℝ) ≤ ((1001 * m : ℕ) : ℝ) ^ m / m.factorial :=
          Nat.choose_le_pow_div m _
      _ = 1001 ^ m * ((m : ℝ) ^ m / m.factorial) := by push_cast; rw [mul_pow]; ring
      _ ≤ 1001 ^ m * 4 ^ m := by gcongr
      _ = 4004 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 4096 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  exact h1.trans (by exact_mod_cast h2)

/--
Resolved true: Prömel and Rödl proved that such a graph contains every graph on `O(log n)` vertices
as an induced subgraph, in particular an induced cycle of length `≫ log n`, which is `2`-regular and
neither empty nor complete; erdosproblems.com/1031 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #1031, https://www.erdosproblems.com/1031 (status PROVED); resolution: H. J.
Prömel and V. Rödl, Non-Ramsey graphs are c log n-universal, J. Combin. Theory Ser. A (1999),
379-384, if G has no trivial subgraph on ≥ c log n vertices then G contains every graph on O_c(log
n) vertices as an induced subgraph (erdosproblems.com/1031), https://www.erdosproblems.com/1031.
-/
public theorem ramseyGraphLargeRegularInduced_holds : ramseyGraphLargeRegularInduced := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 128] with n hn G hG
  classical
  set L := Real.log n with hL
  set m := ⌊L / 64⌋₊ with hmdef
  set t := ⌈10 * L⌉₊ with htdef
  have hm_le : (m : ℝ) ≤ L / 64 := Nat.floor_le (by linarith)
  have hm_gt : L / 64 < m + 1 := Nat.lt_floor_add_one _
  have ht_lt : (t : ℝ) < 10 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have ht_ge : 10 * L ≤ t := Nat.le_ceil _
  have hm2 : 2 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have ht1000 : t ≤ 1000 * m := by
    have : (t : ℝ) ≤ 1000 * m := by linarith
    exact_mod_cast this
  have hR := choose_le_pow m t ht1000
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [hL, this, Real.log_zero] at hn
    linarith
  have hbig : 2 ^ (64 * m) ≤ n := by
    have : (2 : ℝ) ^ (64 * m) ≤ n := by
      calc (2 : ℝ) ^ (64 * m) ≤ Real.exp 1 ^ (64 * m) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp ((64 * m : ℕ) * 1) := (Real.exp_natCast_mul _ 1).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = n := Real.exp_log hnpos
    exact_mod_cast this
  have hneed : t + ((m + t).choose m) ^ 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have e1 : (4096 : ℕ) ^ m = 2 ^ (12 * m) := by rw [pow_mul]; norm_num
    have e2 : 1000 * m ≤ 2 ^ (24 * m) := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      have : 2 ^ (10 + m) ≤ 2 ^ (24 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_add] at this
      omega
    have e3 : 2 ^ (24 * m) + 2 ^ (24 * m) ≤ 2 ^ (64 * m) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : ((m + t).choose m) ^ 2 ≤ 2 ^ (24 * m) := by
      calc ((m + t).choose m) ^ 2 ≤ (4096 ^ m) ^ 2 := Nat.pow_le_pow_left hR 2
        _ = 2 ^ (24 * m) := by rw [e1, ← pow_mul]; ring_nf
    omega
  have hind : ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card < t := by
    intro S hS
    have := hG S (Or.inr hS)
    exact_mod_cast this.trans_le ht_ge
  have hcl : ∀ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) → S.card < t := by
    intro S hS
    have := hG S (Or.inl hS)
    exact_mod_cast this.trans_le ht_ge
  obtain ⟨P, Q, hPc, hQc, hPQd, hP, hQ, hPQ⟩ :=
    exists_two_cliques G m t (by omega) hind hcl hneed
  obtain ⟨hcard, hreg, hnc, hni⟩ := two_cliques_regular G m hm2 P Q hPc hQc hPQd hP hQ hPQ
  refine ⟨P ∪ Q, ?_, hreg, hnc, hni⟩
  rw [hcard]
  push_cast
  linarith

end MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031Wanted
