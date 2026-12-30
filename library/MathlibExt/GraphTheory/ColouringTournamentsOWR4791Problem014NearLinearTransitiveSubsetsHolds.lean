/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FinCases

/-!
# Near-linear transitive subsets of tournaments

This module defines the tournament `Δ(T₂, T₂, T₂)` and containment of digraphs, and proves that for
every `ε > 0` there is `c > 0` such that every nonempty `Δ(T₂, T₂, T₂)`-free tournament on a vertex
set `V` has a transitive subset of size at least `c |V|^{1-ε}`. Tournaments and transitive sets,
`IsTournament` and `IsTransitiveSet`, are defined in
`MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds`.

Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky, J. Fox, M. Loebl, A.
Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach Reports 8 (2011), no.
1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01. UnsolvedMath record
UM-30001657 (`OWR-4791-014`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

As in the source, a tournament is a finite digraph with exactly one edge between any two distinct
vertices (`Digraph`, no loops); `X` is transitive if the subtournament on `X` has no directed cycle
(no closed directed walk inside `X`). In statement 8, `Δ(P, Q, R)` is the tournament with a
trisection `(A, B, C)`, `A ⇒ B ⇒ C ⇒ A`, whose parts induce `P, Q, R`, and `T₂` is the transitive
tournament on two vertices; `G` contains `H` if `H` is isomorphic to a subtournament of `G`.
Statement 8 is stated for nonempty tournaments: for the empty tournament `|V|^{1-ε}` is `0^{1-ε}`,
and at `ε = 1` Lean's `0 ^ 0 = 1` would make the empty tournament a spurious counterexample.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted

/-- The tournament `Δ(T₂, T₂, T₂)` on `Fin 3 × Fin 2`: the parts `{i} × Fin 2` induce the transitive
tournament `T₂` (`(i, 0) → (i, 1)`), and every vertex of part `i` dominates every vertex of part
`i + 1` (mod `3`), so the parts form a trisection `A ⇒ B ⇒ C ⇒ A`. -/
def deltaT2T2T2 : Digraph (Fin 3 × Fin 2) where
  Adj x y := (x.1 = y.1 ∧ x.2 < y.2) ∨ y.1 = x.1 + 1

/-- `G` contains `H`: `H` is isomorphic to a subtournament of `G` (an injective map preserving and
reflecting edges). -/
def Contains {V W : Type*} (G : Digraph V) (H : Digraph W) : Prop :=
  ∃ φ : W → V, Function.Injective φ ∧ ∀ x y, H.Adj x y ↔ G.Adj (φ x) (φ y)

/-- Statement 8 of Seymour's abstract (Oberwolfach Report 1/2011, p. 28): for every `ε > 0` there is
`c > 0` such that every nonempty `Δ(T₂, T₂, T₂)`-free tournament `G` has a transitive subset of size
at least `c |V(G)|^{1-ε}`. -/
def nearLinearTransitiveSubsets : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
    IsTournament G → ¬ Contains G deltaT2T2T2 →
      ∃ X : Finset V, IsTransitiveSet G (X : Set V) ∧ c * (Fintype.card V : ℝ) ^ (1 - ε) ≤ X.card

open Finset

variable {V : Type*} {G : Digraph V}

private theorem not_adj_symm (ht : IsTournament G) {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (ht.2 u v fun e => ht.1 v (e ▸ h)).1 h

/-- Six vertices with `{a, a'} ⇒ {b, b'} ⇒ {c, c'} ⇒ {a, a'}` induce `Δ(T₂, T₂, T₂)`. -/
private theorem contains_of_blowup (ht : IsTournament G) {a a' b b' c c' : V}
    (ha : a ≠ a') (hb : b ≠ b') (hc : c ≠ c')
    (hab : G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b ∧ G.Adj a' b')
    (hbc : G.Adj b c ∧ G.Adj b c' ∧ G.Adj b' c ∧ G.Adj b' c')
    (hca : G.Adj c a ∧ G.Adj c a' ∧ G.Adj c' a ∧ G.Adj c' a') :
    Contains G deltaT2T2T2 := by
  wlog haa : G.Adj a a' generalizing a a'
  · exact this ha.symm (by tauto) (by tauto) ((ht.2 _ _ ha.symm).2 haa)
  wlog hbb : G.Adj b b' generalizing b b'
  · exact this hb.symm (by tauto) (by tauto) ((ht.2 _ _ hb.symm).2 hbb)
  wlog hcc : G.Adj c c' generalizing c c'
  · exact this hc.symm (by tauto) (by tauto) ((ht.2 _ _ hc.symm).2 hcc)
  let φ : Fin 3 × Fin 2 → V := fun x => ![![a, a'], ![b, b'], ![c, c']] x.1 x.2
  have hφ : ∀ x y, deltaT2T2T2.Adj x y ↔ G.Adj (φ x) (φ y) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [deltaT2T2T2, φ, ht.1, not_adj_symm ht, *]
  have hne : ∀ x y : Fin 3 × Fin 2, x ≠ y → deltaT2T2T2.Adj x y ∨ deltaT2T2T2.Adj y x := by
    simp only [deltaT2T2T2]
    decide
  refine ⟨φ, fun x y hxy => ?_, hφ⟩
  by_contra h
  rcases hne x y h with h | h
  · exact ht.1 _ (hxy ▸ (hφ x y).1 h)
  · exact ht.1 _ (hxy ▸ (hφ y x).1 h)

/-- A dense relation between `A` and `X` gives two elements of `A` with many common neighbours. -/
private theorem exists_pair_card_common {α β : Type*} (A : Finset α) (X : Finset β)
    (P : α → β → Prop) [∀ a x, Decidable (P a x)] {ρ : ℝ} (hρ : 0 < ρ) (hA : 2 < ρ ^ 2 * #A)
    (hX : X.Nonempty) (hP : ρ * #A * #X ≤ ∑ a ∈ A, (#{x ∈ X | P a x} : ℝ)) :
    ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ ρ ^ 2 / 2 * #X ≤ #{x ∈ X | P a x ∧ P a' x} := by
  classical
  by_contra! hcon
  have hX' : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hA' : (0 : ℝ) < #A := pos_of_mul_pos_right (zero_lt_two.trans hA) (sq_nonneg ρ)
  let f : α → β → ℝ := fun a x => if P a x then 1 else 0
  have h₁ : ∑ a ∈ A, (#{x ∈ X | P a x} : ℝ) = ∑ x ∈ X, ∑ a ∈ A, f a x := by
    rw [sum_comm]
    simp [f]
  have h₂ : ∑ x ∈ X, (∑ a ∈ A, f a x) ^ 2 =
      ∑ a ∈ A, ∑ a' ∈ A, (#{x ∈ X | P a x ∧ P a' x} : ℝ) := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp [f, ← ite_and, and_comm]
  have h₃ : ∑ a ∈ A, ∑ a' ∈ A, (#{x ∈ X | P a x ∧ P a' x} : ℝ) ≤
      ∑ a ∈ A, ∑ a' ∈ A, (ρ ^ 2 / 2 * #X + if a = a' then (#X : ℝ) else 0) := by
    refine sum_le_sum fun a ha => sum_le_sum fun a' ha' => ?_
    split_ifs with h
    · have : (#{x ∈ X | P a x ∧ P a' x} : ℝ) ≤ #X := by exact_mod_cast card_filter_le _ _
      have : 0 ≤ ρ ^ 2 / 2 * #X := by positivity
      linarith
    · simpa using (hcon a ha a' ha' h).le
  have h₄ : (ρ * #A * #X) ^ 2 ≤ #X * (#A * (#A * (ρ ^ 2 / 2 * #X)) + #A * #X) := by
    calc (ρ * #A * #X) ^ 2 ≤ (∑ x ∈ X, ∑ a ∈ A, f a x) ^ 2 := by
          rw [← h₁]
          gcongr
      _ ≤ #X * ∑ x ∈ X, (∑ a ∈ A, f a x) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
          rw [h₂]
          gcongr
          simpa [sum_add_distrib] using h₃
  linarith [mul_pos (sub_pos.2 hA) (mul_pos hA' (pow_pos hX' 2)), h₄]

/-- The number of cyclic triangles formed by `v` and two vertices of `W`. -/
private def cyc (G : Digraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ :=
  ∑ u ∈ W with G.Adj u v, #{z ∈ W | G.Adj v z ∧ G.Adj z u}

/-- At least half of a `Δ(T₂, T₂, T₂)`-free tournament spans few cyclic triangles at each vertex. -/
private theorem exists_clean_subset [DecidableRel G.Adj] (ht : IsTournament G)
    (hG : ¬ Contains G deltaT2T2T2) (S : Finset V) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : 8 < δ ^ 8 * #S) :
    ∃ W ⊆ S, #S ≤ 2 * #W ∧ ∀ v ∈ W, (cyc G W v : ℝ) ≤ (δ * #S) ^ 2 := by
  classical
  refine ⟨{v ∈ S | (cyc G S v : ℝ) ≤ (δ * #S) ^ 2}, filter_subset _ _, ?_,
    fun v hv => le_trans ?_ (mem_filter.1 hv).2⟩
  swap
  · refine Nat.cast_le.2 ((sum_le_sum fun u _ => card_le_card ?_).trans (sum_le_sum_of_subset ?_))
      <;> exact filter_subset_filter _ (filter_subset _ _)
  by_contra! hlt
  obtain ⟨B, hB⟩ : ∃ B, B = {v ∈ S | ¬ (cyc G S v : ℝ) ≤ (δ * #S) ^ 2} := ⟨_, rfl⟩
  have hSB : (#S : ℝ) < 2 * #B := by
    have h := card_filter_add_card_filter_not (s := S) fun v => (cyc G S v : ℝ) ≤ (δ * #S) ^ 2
    rw [← hB] at h
    exact_mod_cast (by omega : #S < 2 * #B)
  have hn : (0 : ℝ) < #S := pos_of_mul_pos_right (by linarith) (pow_pos hδ 8).le
  have hS0 : S.Nonempty := card_pos.1 (by exact_mod_cast hn)
  have hδ4 : δ ^ 8 * #S ≤ δ ^ 4 * #S := by
    gcongr ?_ * _
    exact pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have hcyc : ∀ v, cyc G S v =
      #{x ∈ S ×ˢ S | G.Adj x.1 v ∧ G.Adj v x.2 ∧ G.Adj x.2 x.1} := fun v => by
    simp only [cyc, card_filter, sum_product, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h <;> simp [h]
  obtain ⟨a, -, a', -, haa, h₁⟩ := exists_pair_card_common B (S ×ˢ S)
    (fun v x => G.Adj x.1 v ∧ G.Adj v x.2 ∧ G.Adj x.2 x.1) (ρ := δ ^ 2) (by positivity)
    (by nlinarith [pow_pos hδ 4]) (hS0.product hS0) (by
      rw [card_product, Nat.cast_mul]
      calc δ ^ 2 * #B * (#S * #S) = ∑ v ∈ B, (δ * #S) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
            ring
        _ ≤ _ := sum_le_sum fun v hv => by
            rw [hB, mem_filter, not_le, hcyc] at hv
            exact hv.2.le)
  obtain ⟨c, -, c', -, hcc, h₂⟩ := exists_pair_card_common S S
    (fun c b => (G.Adj c a ∧ G.Adj a b ∧ G.Adj b c) ∧ G.Adj c a' ∧ G.Adj a' b ∧ G.Adj b c)
    (ρ := δ ^ 4 / 2) (by positivity) (by nlinarith) hS0 (by
      rw [card_product, card_filter, sum_product] at h₁
      simp_rw [card_filter]
      push_cast at h₁ ⊢
      linarith)
  obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1
    (Nat.one_lt_cast.1 (lt_of_lt_of_le (by nlinarith : (1 : ℝ) < (δ ^ 4 / 2) ^ 2 / 2 * #S) h₂))
  simp only [mem_filter] at hb hb'
  exact hG (contains_of_blowup ht haa hbb hcc (by tauto) (by tauto) (by tauto))

/-- The number of in-neighbours of `v` in `W`. -/
private def inDeg (G : Digraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ :=
  #{u ∈ W | G.Adj u v}

/-- For an edge `u → v`, the in-degrees of `u` and `v` compare the paths `u → z → v` and
`v → z → u`. -/
private theorem inDeg_add_le [DecidableRel G.Adj] (ht : IsTournament G) (W : Finset V) {u v : V}
    (huv : G.Adj u v) : inDeg G W u + #{z ∈ W | G.Adj u z ∧ G.Adj z v} ≤
      inDeg G W v + #{z ∈ W | G.Adj v z ∧ G.Adj z u} := by
  simp only [inDeg, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h₁ : G.Adj z u → ¬ G.Adj u z := not_adj_symm ht
  have h₂ : G.Adj z u → ¬ G.Adj z v → G.Adj v z := fun h =>
    (ht.2 v z fun e => not_adj_symm ht huv (e ▸ h)).2
  split_ifs <;> first | omega | (exfalso; tauto)

private theorem sum_inDeg [DecidableRel G.Adj] (D : Finset V) :
    ∑ v ∈ D, inDeg G D v = ∑ v ∈ D, #{u ∈ D | G.Adj v u} :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm

private theorem two_mul_sum_inDeg [DecidableRel G.Adj] (ht : IsTournament G) (D : Finset V) :
    2 * ∑ v ∈ D, inDeg G D v + #D = #D * #D := by
  classical
  have h : ∑ v ∈ D, (inDeg G D v + #{u ∈ D | G.Adj v u} + 1) = ∑ v ∈ D, #D := by
    refine sum_congr rfl fun v hv => ?_
    have h : ∀ u ∈ D, (if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0) +
        (if v = u then 1 else 0) = 1 := fun u _ => by
      rcases eq_or_ne v u with rfl | h
      · simp [ht.1]
      · by_cases h' : G.Adj u v <;> simp [h, h', ht.2 v u h]
    simpa [sum_add_distrib, hv, inDeg] using sum_congr (s₁ := D) rfl h
  simp only [sum_add_distrib, ← sum_inDeg, sum_const, smul_eq_mul, mul_one] at h
  omega

/-- If the vertices of `U ⊆ W` have in-degrees within `w` of each other and lie in few cyclic
triangles, then `U` is small. -/
private theorem card_le_of_inDeg_le [DecidableRel G.Adj] (ht : IsTournament G)
    {W U : Finset V} (hU : U ⊆ W) {w : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ u ∈ U, ∀ v ∈ U, inDeg G W v ≤ inDeg G W u + w)
    (hc : ∀ v ∈ U, (cyc G W v : ℝ) ≤ m ^ 2) : (#U : ℝ) ≤ 8 * w + 4 * m + 5 := by
  rcases U.eq_empty_or_nonempty with rfl | hU0
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨u, hu, hud⟩ : ∃ u ∈ U, #U ≤ 2 * inDeg G U u + 1 := exists_le_of_sum_le hU0 (by
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      two_mul_sum_inDeg ht])
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = {v ∈ U | G.Adj v u} := ⟨_, rfl⟩
  have hsum : ∑ v ∈ D, inDeg G D v ≤ w * #D + cyc G W u := by
    calc ∑ v ∈ D, inDeg G D v ≤ ∑ v ∈ D, (w + #{z ∈ W | G.Adj u z ∧ G.Adj z v}) := by
          rw [sum_inDeg]
          refine sum_le_sum fun v hv => ?_
          obtain ⟨hvU, hvu⟩ := mem_filter.1 (hD ▸ hv)
          have h₁ : #{z ∈ D | G.Adj v z} ≤ #{z ∈ W | G.Adj v z ∧ G.Adj z u} := by
            refine card_le_card fun z hz => ?_
            simp only [hD, mem_filter] at hz ⊢
            exact ⟨hU hz.1.1, hz.2, hz.1.2⟩
          have h₂ := inDeg_add_le ht W hvu
          have h₃ := hw v hvU u hu
          omega
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
          refine Nat.add_le_add_left (sum_le_sum_of_subset ?_) _
          exact hD ▸ filter_subset_filter _ hU
  have hdeg := two_mul_sum_inDeg ht D
  rw [inDeg, ← hD] at hud
  have h₁ : (#D * #D : ℝ) ≤ 2 * (w * #D + cyc G W u) + #D := by exact_mod_cast (by omega)
  have h₂ : (#U : ℝ) ≤ 2 * #D + 1 := by exact_mod_cast hud
  have h₃ := hc u hu
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have h₄ : (#D : ℝ) ≤ 4 * w + 2 * m + 2 := by
    by_contra! hlt
    nlinarith [mul_pos (show (0 : ℝ) < #D by linarith) (sub_pos.2 hlt),
      mul_nonneg hw0 (Nat.cast_nonneg (α := ℝ) #D),
      mul_nonneg hm (show 0 ≤ (#D : ℝ) - 2 * m by linarith)]
  linarith

/-- If the vertices of `W` lie in few cyclic triangles, then few in-neighbours of `v` have in-degree
at least that of `v`. -/
private theorem card_inNeighbours_le [DecidableRel G.Adj] (ht : IsTournament G) {W : Finset V}
    {m : ℝ} (hm : 0 < m) (hc : ∀ v ∈ W, (cyc G W v : ℝ) ≤ m ^ 2) {v : V} (hv : v ∈ W) :
    (#{u ∈ W | G.Adj u v ∧ inDeg G W v ≤ inDeg G W u} : ℝ) ≤ 13 * m + 13 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌈m⌉₊ := ⟨_, rfl⟩
  have hw₁ : m ≤ w := hw ▸ Nat.le_ceil _
  have hw₂ : (w : ℝ) < m + 1 := hw ▸ Nat.ceil_lt_add_one hm.le
  have h₁ := card_le_of_inDeg_le ht (filter_subset
    (fun u => inDeg G W v ≤ inDeg G W u ∧ inDeg G W u ≤ inDeg G W v + w) W) hm.le
    (fun u hu u' hu' => (mem_filter.1 hu').2.2.trans
      (Nat.add_le_add_right (mem_filter.1 hu).2.1 w))
    fun u hu => hc u (mem_filter.1 hu).1
  have h₂ : #{u ∈ W | G.Adj u v ∧ inDeg G W v + w ≤ inDeg G W u} * w ≤ cyc G W v := by
    rw [← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun u hu => ?_).trans
      (sum_le_sum_of_subset (monotone_filter_right W fun u _ hu => hu.1))
    obtain ⟨-, huv, hu⟩ := mem_filter.1 hu
    have := inDeg_add_le ht W huv
    omega
  have h₃ : (#{u ∈ W | G.Adj u v ∧ inDeg G W v + w ≤ inDeg G W u} * w : ℝ) ≤ m ^ 2 :=
    le_trans (by exact_mod_cast h₂) (hc v hv)
  have h₄ : (#{u ∈ W | G.Adj u v ∧ inDeg G W v + w ≤ inDeg G W u} : ℝ) ≤ m :=
    le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hw₁ (Nat.cast_nonneg _)).trans
      (h₃.trans_eq (sq m))) hm
  have h₅ : (#{u ∈ W | G.Adj u v ∧ inDeg G W v ≤ inDeg G W u} : ℝ) ≤
      #{u ∈ W | inDeg G W v ≤ inDeg G W u ∧ inDeg G W u ≤ inDeg G W v + w} +
        #{u ∈ W | G.Adj u v ∧ inDeg G W v + w ≤ inDeg G W u} := by
    refine mod_cast (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union] at hu ⊢
    exact (le_total (inDeg G W u) (inDeg G W v + w)).imp (fun h => ⟨hu.1, hu.2.2, h⟩)
      fun h => ⟨hu.1, hu.2.1, h⟩
  linarith

/-- The pairs `(v, w)` in `W` with `w → v` although `v` has the smaller position. -/
private def backEdges (G : Digraph V) [DecidableRel G.Adj] (W : Finset V) (p : V → ℕ) :
    Finset (V × V) :=
  {x ∈ W ×ˢ W | p x.1 < p x.2 ∧ G.Adj x.2 x.1}

private theorem mem_backEdges [DecidableRel G.Adj] {W : Finset V} {p : V → ℕ} {x : V × V} :
    x ∈ backEdges G W p ↔ (x.1 ∈ W ∧ x.2 ∈ W) ∧ p x.1 < p x.2 ∧ G.Adj x.2 x.1 := by
  rw [backEdges, mem_filter, mem_product]

/-- At least half of a large `Δ(T₂, T₂, T₂)`-free tournament can be put in `K` small classes with
few edges from a later class to an earlier one. -/
private theorem exists_position [DecidableRel G.Adj] (ht : IsTournament G)
    (hG : ¬ Contains G deltaT2T2T2) (S : Finset V) {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    (hδK : 8 * δ * K ≤ 1) (hS : 8 < δ ^ 8 * #S) :
    ∃ W ⊆ S, ∃ p : V → ℕ, #S ≤ 2 * #W ∧ (∀ v, p v < K) ∧
      (∀ j, K * #{v ∈ W | p v = j} ≤ 9 * #S) ∧
      (#(backEdges G W p) : ℝ) ≤ 26 * δ * #S ^ 2 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hδ1 : δ ≤ 1 := by nlinarith
  obtain ⟨W, hWS, hSW, hcyc⟩ := exists_clean_subset ht hG S hδ hδ1 hS
  have hn : 8 < δ * #S := by
    refine hS.trans_le ?_
    gcongr
    exact pow_le_of_le_one hδ.le hδ1 (by norm_num)
  have hnK : 64 * (K : ℝ) ≤ #S := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hδ]
  have hWn : #W ≤ #S := card_le_card hWS
  obtain ⟨p, hp⟩ : ∃ p : V → ℕ, ∀ v, p v = inDeg G W v * K / (#S + 1) := ⟨_, fun _ => rfl⟩
  refine ⟨W, hWS, p, hSW, fun v => ?_, fun j => ?_, ?_⟩
  · rw [hp]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_succ_of_le ((card_filter_le _ _).trans hWn)) hK)
  · have h := card_le_of_inDeg_le ht (filter_subset (fun v => p v = j) W) (w := (#S + 1) / K)
      (m := δ * #S) (by positivity)
      (fun u hu v hv => by
        have h₁ := Nat.div_mul_le_self (inDeg G W u * K) (#S + 1)
        have h₂ := Nat.lt_div_mul_add (show 0 < #S + 1 by omega) (a := inDeg G W v * K)
        rw [← hp, (mem_filter.1 hu).2] at h₁
        rw [← hp, (mem_filter.1 hv).2] at h₂
        rw [← Nat.sub_le_iff_le_add', Nat.le_div_iff_mul_le hK, Nat.sub_mul]
        omega)
      fun v hv => hcyc v (mem_filter.1 hv).1
    have h₁ : (K : ℝ) * ((#S + 1) / K : ℕ) ≤ #S + 1 := by exact_mod_cast Nat.mul_div_le _ _
    have h₂ : (K * #{v ∈ W | p v = j} : ℝ) ≤ 9 * #S := by
      calc (K * #{v ∈ W | p v = j} : ℝ)
          ≤ K * (8 * ((#S + 1) / K : ℕ) + 4 * (δ * #S) + 5) := by gcongr
        _ = 8 * (K * ((#S + 1) / K : ℕ)) + (8 * δ * K) * (#S / 2) + 5 * K := by ring
        _ ≤ 8 * (#S + 1) + 1 * (#S / 2) + 5 * K := by gcongr
        _ ≤ 9 * #S := by linarith
    exact_mod_cast h₂
  · calc (#(backEdges G W p) : ℝ) = ∑ v ∈ W, (#{u ∈ W | p v < p u ∧ G.Adj u v} : ℝ) := by
          rw [← Nat.cast_sum, backEdges, card_filter, sum_product]
          simp only [card_filter]
      _ ≤ ∑ v ∈ W, (13 * (δ * #S) + 13) := sum_le_sum fun v hv => by
          refine le_trans ?_ (card_inNeighbours_le ht (by linarith) hcyc hv)
          refine Nat.cast_le.2 (card_le_card (monotone_filter_right W fun u _ hu => ⟨hu.2, ?_⟩))
          by_contra! h
          refine absurd hu.1 (not_lt.2 ?_)
          rw [hp, hp]
          gcongr
      _ = #W * (13 * (δ * #S) + 13) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #S * (13 * (δ * #S) + 13 * (δ * #S)) := by
          gcongr
          linarith
      _ = 26 * δ * #S ^ 2 := by ring

/-- Two pairs clash if they share an end and their other ends have the same position. -/
private def Clash (p : V → ℕ) (x y : V × V) : Prop :=
  (x.1 = y.1 ∧ p x.2 = p y.2) ∨ (x.2 = y.2 ∧ p x.1 = p y.1)

/-- Some set of pairwise non-clashing pairs in `E` clashes with every pair in `E`. -/
private theorem exists_maximal_not_clash (p : V → ℕ) (E : Finset (V × V)) :
    ∃ F ⊆ E, (∀ x ∈ F, ∀ y ∈ F, Clash p x y → x = y) ∧ ∀ x ∈ E, ∃ y ∈ F, Clash p x y := by
  classical
  obtain ⟨F, hF, hmax⟩ := {F ∈ E.powerset | ∀ x ∈ F, ∀ y ∈ F, Clash p x y → x = y}.exists_maximal
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hF hmax
  refine ⟨F, hF.1, hF.2, fun x hx => ?_⟩
  by_contra! h
  refine h x (hmax (y := insert x F) ⟨insert_subset hx hF.1, fun y hy z hz hyz => ?_⟩
    (subset_insert _ _) (mem_insert_self _ _)) (.inl ⟨rfl, rfl⟩)
  rcases mem_insert.1 hy with rfl | hy' <;> rcases mem_insert.1 hz with rfl | hz'
  · rfl
  · exact absurd hyz (h z hz')
  · exact absurd (hyz.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩) (h y hy')
  · exact hF.2 y hy' z hz' hyz

/-- The pair `x = (v, w)` is spanned if `F` contains pairs `(v, c)`, `(v, c')`, `(b, w)` and
`(b', w)` with `v, b, b', c, c', w` in increasing position. -/
private def Spanned (p : V → ℕ) (F : Finset (V × V)) (x : V × V) : Prop :=
  ∃ b b' c c', ((x.1, c) ∈ F ∧ (x.1, c') ∈ F ∧ (b, x.2) ∈ F ∧ (b', x.2) ∈ F) ∧
    p x.1 < p b ∧ p b < p b' ∧ p b' < p c ∧ p c < p c' ∧ p c' < p x.2

/-- If `X` is large compared with `E`, then some `x, y ∈ X` avoid `E` in all the pairs formed from
three injective images of `x` and three of `y`. -/
private theorem exists_forall_notMem {α β : Type*} {X : Finset β} {E : Finset (α × α)}
    {P Q : Fin 3 → β → α} (hP : ∀ i, Set.InjOn (P i) X) (hQ : ∀ i, Set.InjOn (Q i) X)
    (hE : 18 * #E < #X * #X) :
    ∃ x ∈ X, ∃ y ∈ X, ∀ i j, (P i x, Q j y) ∉ E ∧ (Q j y, P i x) ∉ E := by
  classical
  let bad : Fin 3 × Fin 3 → Finset (β × β) := fun i =>
    {z ∈ X ×ˢ X | (P i.1 z.1, Q i.2 z.2) ∈ E ∪ E.image Prod.swap}
  have hbad : ∀ i ∈ univ, #(bad i) ≤ 2 * #E := fun i _ => by
    refine (card_le_card_of_injOn (fun z : β × β => (P i.1 z.1, Q i.2 z.2))
      (fun z hz => (mem_filter.1 hz).2) fun z hz z' hz' h => ?_).trans ?_
    · have h₁ := mem_product.1 (mem_filter.1 hz).1
      have h₂ := mem_product.1 (mem_filter.1 hz').1
      exact Prod.ext (hP i.1 h₁.1 h₂.1 (congrArg Prod.fst h))
        (hQ i.2 h₁.2 h₂.2 (congrArg Prod.snd h))
    · have h₁ := card_union_le E (E.image Prod.swap)
      have h₂ := card_image_le (s := E) (f := Prod.swap)
      omega
  have hcard := card_biUnion_le_card_mul _ _ _ hbad
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  obtain ⟨z, hz, hgood⟩ := exists_mem_notMem_of_card_lt_card (s := univ.biUnion bad) (t := X ×ˢ X)
    (by rw [card_product]; omega)
  refine ⟨z.1, (mem_product.1 hz).1, z.2, (mem_product.1 hz).2, fun i j => ?_⟩
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    refine hgood (mem_biUnion.2 ⟨(i, j), mem_univ _, mem_filter.2 ⟨hz, mem_union.2 ?_⟩⟩)
  · exact .inl h
  · exact .inr (mem_image.2 ⟨_, h, rfl⟩)

open scoped Classical in
/-- In a `Δ(T₂, T₂, T₂)`-free tournament with few back edges, few pairs are spanned. -/
private theorem card_spanned_le [DecidableRel G.Adj] (ht : IsTournament G)
    (hG : ¬ Contains G deltaT2T2T2) {p : V → ℕ} {W : Finset V} {F : Finset (V × V)} {K m : ℕ}
    (hp : ∀ v, p v < K) (hFE : F ⊆ backEdges G W p)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Clash p x y → x = y)
    (hE : 18 * #(backEdges G W p) < (m + 1) * (m + 1)) :
    #{x ∈ F | Spanned p F x} ≤ m * K ^ 6 := by
  have hFW := fun x (hx : x ∈ F) => mem_backEdges.1 (hFE hx)
  rcases isEmpty_or_nonempty V with _ | _
  · rw [eq_empty_of_isEmpty {x ∈ F | Spanned p F x}]
    exact Nat.zero_le _
  choose! b b' c c' h using fun x (hx : x ∈ {x ∈ F | Spanned p F x}) => (mem_filter.1 hx).2
  let σ : V × V → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun x =>
    (p x.1, p (b x), p (b' x), p (c x), p (c' x), p x.2)
  let R := range K
  have hσ : ∀ x ∈ {x ∈ F | Spanned p F x}, σ x ∈ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R ×ˢ R := fun x _ => by
    simp only [σ, R, mem_product, mem_range, hp, and_self]
  refine (card_le_mul_card_image_of_maps_to hσ m fun τ _ => ?_).trans_eq (by
    simp only [R, card_product, card_range]
    ring)
  by_contra! hlt
  obtain ⟨X, hX⟩ : ∃ X, X = {x ∈ {x ∈ F | Spanned p F x} | σ x = τ} := ⟨_, rfl⟩
  rw [← hX] at hlt
  have hXF : ∀ x ∈ X, x ∈ F ∧ x ∈ {x ∈ F | Spanned p F x} := fun x hx => by
    rw [hX, mem_filter] at hx
    exact ⟨(mem_filter.1 hx.1).1, hx.1⟩
  have hXσ : ∀ x ∈ X, ∀ y ∈ X, p x.1 = p y.1 ∧ p (b x) = p (b y) ∧ p (b' x) = p (b' y) ∧
      p (c x) = p (c y) ∧ p (c' x) = p (c' y) ∧ p x.2 = p y.2 := fun x hx y hy => by
    rw [hX, mem_filter] at hx hy
    simpa only [σ, Prod.mk.injEq] using hx.2.trans hy.2.symm
  have hfst : ∀ x ∈ X, ∀ y ∈ X, x.1 = y.1 → x = y := fun x hx y hy e =>
    hF x (hXF x hx).1 y (hXF y hy).1 (.inl ⟨e, (hXσ x hx y hy).2.2.2.2.2⟩)
  have hsnd : ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y := fun x hx y hy e =>
    hF x (hXF x hx).1 y (hXF y hy).1 (.inr ⟨e, (hXσ x hx y hy).1⟩)
  have hP : ∀ i, Set.InjOn ((![Prod.fst, c, c'] : Fin 3 → V × V → V) i) X := by
    intro i x hx y hy e
    obtain ⟨⟨hx₁, hx₂, -⟩, -⟩ := h x (hXF x hx).2
    obtain ⟨⟨hy₁, hy₂, -⟩, -⟩ := h y (hXF y hy).2
    have hp := (hXσ x hx y hy).1
    fin_cases i
    · exact hfst x hx y hy e
    · exact hfst x hx y hy (Prod.mk.inj (hF _ hx₁ _ hy₁ (.inr ⟨e, hp⟩))).1
    · exact hfst x hx y hy (Prod.mk.inj (hF _ hx₂ _ hy₂ (.inr ⟨e, hp⟩))).1
  have hQ : ∀ i, Set.InjOn ((![Prod.snd, b, b'] : Fin 3 → V × V → V) i) X := by
    intro i x hx y hy e
    obtain ⟨⟨-, -, hx₁, hx₂⟩, -⟩ := h x (hXF x hx).2
    obtain ⟨⟨-, -, hy₁, hy₂⟩, -⟩ := h y (hXF y hy).2
    have hp := (hXσ x hx y hy).2.2.2.2.2
    fin_cases i
    · exact hsnd x hx y hy e
    · exact hsnd x hx y hy (Prod.mk.inj (hF _ hx₁ _ hy₁ (.inl ⟨e, hp⟩))).2
    · exact hsnd x hx y hy (Prod.mk.inj (hF _ hx₂ _ hy₂ (.inl ⟨e, hp⟩))).2
  obtain ⟨x, hx, y, hy, hgood⟩ := exists_forall_notMem hP hQ (hE.trans_le (Nat.mul_le_mul hlt hlt))
  have fwd : ∀ u ∈ W, ∀ v ∈ W, p u < p v → (u, v) ∉ backEdges G W p → G.Adj u v := by
    intro u hu v hv huv hnot
    refine (ht.2 u v fun e => huv.ne (congrArg p e)).2 fun h => hnot ?_
    exact mem_backEdges.2 ⟨⟨hu, hv⟩, huv, h⟩
  obtain ⟨⟨hc, hc', -, -⟩, -, -, -, h₄, h₅⟩ := h x (hXF x hx).2
  obtain ⟨⟨-, -, hb, hb'⟩, h₁, h₂, h₃, -, -⟩ := h y (hXF y hy).2
  have hxy := hXσ x hx y hy
  replace h₁ := hxy.1.trans_lt h₁
  replace h₃ := h₃.trans_eq hxy.2.2.2.1.symm
  replace h₅ := h₅.trans_eq hxy.2.2.2.2.2
  have hxW := (hFW x (hXF x hx).1).1.1
  have hyW := (hFW y (hXF y hy).1).1.2
  obtain ⟨⟨-, hcW⟩, -, hcx⟩ := hFW _ hc
  obtain ⟨⟨-, hcW'⟩, -, hcx'⟩ := hFW _ hc'
  obtain ⟨⟨hbW, -⟩, -, hyb⟩ := hFW _ hb
  obtain ⟨⟨hbW', -⟩, -, hyb'⟩ := hFW _ hb'
  exact hG (contains_of_blowup ht (a := x.1) (a' := y.2)
    (fun e => ((h₁.trans h₂).trans (h₃.trans (h₄.trans h₅))).ne (congrArg p e))
    (fun e => h₂.ne (congrArg p e)) (fun e => h₄.ne (congrArg p e))
    ⟨fwd _ hxW _ hbW h₁ (hgood 0 1).1, fwd _ hxW _ hbW' (h₁.trans h₂) (hgood 0 2).1, hyb, hyb'⟩
    ⟨fwd _ hbW _ hcW (h₂.trans h₃) (hgood 1 1).2,
      fwd _ hbW _ hcW' ((h₂.trans h₃).trans h₄) (hgood 2 1).2,
      fwd _ hbW' _ hcW h₃ (hgood 1 2).2, fwd _ hbW' _ hcW' (h₃.trans h₄) (hgood 2 2).2⟩
    ⟨hcx, fwd _ hcW _ hyW (h₄.trans h₅) (hgood 1 0).1, hcx', fwd _ hcW' _ hyW h₅ (hgood 2 0).1⟩)

/-- If `g` separates each fibre of `f` on `C` and increases on no three of its elements, then `f` is
at most two-to-one on `C`. -/
private theorem card_le_two_mul {β γ : Type*} [LinearOrder γ] {C : Finset β} {t : Finset V}
    (f : β → V) (g : β → γ) (hf : ∀ x ∈ C, f x ∈ t)
    (hfg : ∀ x ∈ C, ∀ y ∈ C, f x = f y → g x = g y → x = y)
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, f y = f x → f z = f x → g y < g z → ¬ g z < g x) :
    #C ≤ 2 * #t := by
  classical
  refine card_le_mul_card_image_of_maps_to hf 2 fun v _ => ?_
  by_contra! hlt
  obtain ⟨x, hx, hmax⟩ := exists_max_image {x ∈ C | f x = v} g (card_pos.1 (by omega))
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.1
    (show 1 < #({x ∈ C | f x = v}.erase x) by rw [card_erase_of_mem hx]; omega)
  obtain ⟨hyx, hy⟩ := mem_erase.1 hy
  obtain ⟨hzx, hz⟩ := mem_erase.1 hz
  rw [mem_filter] at hx hy hz
  have hyx' := hy.2.trans hx.2.symm
  have hzx' := hz.2.trans hx.2.symm
  have hyx'' := (hmax y (mem_filter.2 hy)).lt_of_ne fun e => hyx (hfg y hy.1 x hx.1 hyx' e)
  have hzx'' := (hmax z (mem_filter.2 hz)).lt_of_ne fun e => hzx (hfg z hz.1 x hx.1 hzx' e)
  rcases lt_trichotomy (g y) (g z) with h' | h' | h'
  · exact h x hx.1 y hy.1 z hz.1 hyx' hzx' h' hzx''
  · exact hyz (hfg y hy.1 z hz.1 (hyx'.trans hzx'.symm) h')
  · exact h x hx.1 z hz.1 y hy.1 hzx' hyx' h' hyx''

/-- A set of pairwise non-clashing pairs, none of them spanned, has size at most `4 h |W|` if there
are at most `2 ^ h` positions. -/
private theorem card_le_of_not_spanned {p : V → ℕ} {W : Finset V} {F : Finset (V × V)} {h : ℕ}
    (hp : ∀ v, p v < 2 ^ h) (hFW : ∀ x ∈ F, (x.1 ∈ W ∧ x.2 ∈ W) ∧ p x.1 < p x.2)
    (hF : ∀ x ∈ F, ∀ y ∈ F, Clash p x y → x = y) (hno : ∀ x ∈ F, ¬ Spanned p F x) :
    #F ≤ h * (4 * #W) := by
  classical
  let C : ℕ → Finset (V × V) := fun l =>
    {x ∈ F | p x.1 / 2 ^ l / 2 = p x.2 / 2 ^ l / 2 ∧ p x.1 / 2 ^ l < p x.2 / 2 ^ l}
  have hcover : F ⊆ (range h).biUnion C := fun x hx => by
    have hdiv : ∀ {l}, h ≤ l → p x.1 / 2 ^ l = p x.2 / 2 ^ l := fun hl => by
      rw [Nat.div_eq_of_lt ((hp _).trans_le (Nat.pow_le_pow_right two_pos hl)),
        Nat.div_eq_of_lt ((hp _).trans_le (Nat.pow_le_pow_right two_pos hl))]
    obtain ⟨l, hl, hl'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun l => p x.1 / 2 ^ l = p x.2 / 2 ^ l) (by simpa using (hFW x hx).2.ne)
      ⟨h, hdiv le_rfl⟩
    refine mem_biUnion.2 ⟨l, mem_range.2 (not_le.1 fun hle => hl (hdiv hle)),
      mem_filter.2 ⟨hx, ?_, (Nat.div_le_div_right (hFW x hx).2.le).lt_of_ne hl⟩⟩
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
  refine (card_le_card hcover).trans ((card_biUnion_le_card_mul _ _ _ fun l _ => ?_).trans_eq
    (by rw [card_range]))
  have hC : ∀ {x}, x ∈ C l → x ∈ F ∧ p x.1 / 2 ^ l / 2 = p x.2 / 2 ^ l / 2 ∧
      p x.1 / 2 ^ l < p x.2 / 2 ^ l := fun hx => mem_filter.1 hx
  let A : Finset (V × V) := {x ∈ C l | ∀ y ∈ C l, ∀ z ∈ C l, y.1 = x.1 → z.1 = x.1 →
    p y.2 < p z.2 → ¬ p z.2 < p x.2}
  let B : Finset (V × V) := {x ∈ C l | ∀ y ∈ C l, ∀ z ∈ C l, y.2 = x.2 → z.2 = x.2 →
    p z.1 < p y.1 → ¬ p x.1 < p z.1}
  have hsub : C l ⊆ A ∪ B := fun x hx => by
    by_contra hcon
    simp only [A, B, mem_union, mem_filter, hx, true_and, not_or] at hcon
    push Not at hcon
    obtain ⟨⟨y, hy, z, hz, hyx, hzx, hyz, hzx'⟩, b', hb', b, hb, hbx', hbx, hbb, hxb⟩ := hcon
    refine hno x (hC hx).1 ⟨b.1, b'.1, y.2, z.2, ⟨hyx ▸ (hC hy).1, hzx ▸ (hC hz).1,
      hbx ▸ (hC hb).1, hbx' ▸ (hC hb').1⟩, hxb, hbb, ?_, hyz, hzx'⟩
    have h₁ := (hC hx).2
    have h₂ := (hC hy).2
    have h₃ := (hC hb').2
    rw [hyx] at h₂
    rw [hbx'] at h₃
    by_contra! hle
    have := Nat.div_le_div_right (c := 2 ^ l) hle
    omega
  have hA : #A ≤ 2 * #W := card_le_two_mul Prod.fst (fun x => p x.2)
    (fun x hx => (hFW x (hC (mem_filter.1 hx).1).1).1.1)
    (fun x hx y hy h₁ h₂ => hF x (hC (mem_filter.1 hx).1).1 y (hC (mem_filter.1 hy).1).1
      (.inl ⟨h₁, h₂⟩))
    fun x hx y hy z hz => (mem_filter.1 hx).2 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1
  have hB : #B ≤ 2 * #W := card_le_two_mul Prod.snd (fun x => OrderDual.toDual (p x.1))
    (fun x hx => (hFW x (hC (mem_filter.1 hx).1).1).1.2)
    (fun x hx y hy h₁ h₂ => hF x (hC (mem_filter.1 hx).1).1 y (hC (mem_filter.1 hy).1).1
      (.inr ⟨h₁, h₂⟩))
    fun x hx y hy z hz => (mem_filter.1 hx).2 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- Some colouring of the positions with `q` colours makes at most `1 / q` of the pairs in `F`
monochromatic. -/
private theorem exists_colouring {K q : ℕ} (hq : 0 < q) {p : V → ℕ} (hp : ∀ v, p v < K)
    {F : Finset (V × V)} (hF : ∀ x ∈ F, p x.1 ≠ p x.2) :
    ∃ ψ : V → Fin q, (∀ u v, p u = p v → ψ u = ψ v) ∧ q * #{x ∈ F | ψ x.1 = ψ x.2} ≤ #F := by
  classical
  let P : V → Fin K := fun v => ⟨p v, hp v⟩
  have hcol : ∀ i j : Fin K, i ≠ j →
      q * #{χ : Fin K → Fin q | χ i = χ j} ≤ #(univ : Finset (Fin K → Fin q)) := by
    intro i j hij
    have hcard := card_product (univ : Finset (Fin q)) {χ : Fin K → Fin q | χ i = χ j}
    rw [card_fin] at hcard
    refine hcard.symm.trans_le (card_le_card_of_injOn (fun x => Function.update x.2 i x.1)
      (fun _ _ => mem_univ _) ?_)
    rintro ⟨c, χ⟩ h ⟨c', χ'⟩ h' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at h h' he
    have hχ : ∀ k ≠ i, χ k = χ' k := fun k hk => by simpa [hk] using congrFun he k
    refine Prod.ext (by simpa using congrFun he i) (funext fun k => ?_)
    rcases eq_or_ne k i with rfl | hk
    · exact h.trans ((hχ j hij.symm).trans h'.symm)
    · exact hχ k hk
  have hsum : ∑ χ : Fin K → Fin q, q * #{x ∈ F | χ (P x.1) = χ (P x.2)} ≤
      ∑ _χ : Fin K → Fin q, #F := by
    calc ∑ χ : Fin K → Fin q, q * #{x ∈ F | χ (P x.1) = χ (P x.2)}
        = ∑ x ∈ F, q * #{χ : Fin K → Fin q | χ (P x.1) = χ (P x.2)} := by
          simp_rw [← mul_sum, card_filter]
          rw [sum_comm]
      _ ≤ ∑ x ∈ F, #(univ : Finset (Fin K → Fin q)) :=
          sum_le_sum fun x hx => hcol _ _ fun e => hF x hx (congrArg Fin.val e)
      _ = _ := by rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨χ, -, hχ⟩ := exists_le_of_sum_le ⟨fun _ => ⟨0, hq⟩, mem_univ _⟩ hsum
  exact ⟨fun v => χ (P v), fun u v e => congrArg χ (Fin.ext e), hχ⟩

/-- At least half of a large `Δ(T₂, T₂, T₂)`-free tournament can be put in `2 ^ h` small classes so
that every edge from a later class to an earlier one clashes with one of at most `5 h |S|` pairs. -/
private theorem exists_sparse_pairs {h : ℕ} (hh : 0 < h) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type} {G : Digraph V} [DecidableRel G.Adj], IsTournament G →
      ¬ Contains G deltaT2T2T2 → ∀ S : Finset V, n₀ ≤ #S → ∃ W ⊆ S, ∃ p : V → ℕ, ∃ F,
        #S ≤ 2 * #W ∧ (∀ v, p v < 2 ^ h) ∧ (∀ j, 2 ^ h * #{v ∈ W | p v = j} ≤ 9 * #S) ∧
        (∀ x ∈ F, p x.1 < p x.2) ∧ (∀ x ∈ backEdges G W p, ∃ y ∈ F, Clash p x y) ∧
        #F ≤ 5 * h * #S := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ h := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ Nat.two_pow_pos h
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  obtain ⟨θ, hθ, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * K ^ 6 = 1 :=
    ⟨(K ^ 6 : ℝ)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
  have hθ1 : θ * K ≤ 1 := by
    rw [← hθK]
    gcongr
    exact le_self_pow₀ hK1 (by norm_num)
  have hθ2 : θ ≤ 1 := by nlinarith
  have hδ : 0 < θ ^ 2 / 1000 := by positivity
  rw [← hK]
  refine ⟨⌊8 / (θ ^ 2 / 1000) ^ 8⌋₊ + 1, Nat.succ_pos _, fun {V G} _ ht hG S hS => ?_⟩
  classical
  have hS' : 8 < (θ ^ 2 / 1000) ^ 8 * #S := by
    rw [← div_lt_iff₀' (by positivity)]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hS)
  have hn : (0 : ℝ) < #S := by exact_mod_cast (Nat.succ_pos _).trans_le hS
  obtain ⟨W, hWS, p, hSW, hpK, hfib, hE⟩ := exists_position ht hG S hK0 hδ (by nlinarith) hS'
  obtain ⟨F, hFE, hF, hmax⟩ := exists_maximal_not_clash p (backEdges G W p)
  have hFW : ∀ x ∈ F, (x.1 ∈ W ∧ x.2 ∈ W) ∧ p x.1 < p x.2 := fun x hx =>
    (mem_backEdges.1 (hFE hx)).imp_right And.left
  refine ⟨W, hWS, p, F, hSW, hpK, hfib, fun x hx => (hFW x hx).2, hmax, ?_⟩
  have h₁ : #{x ∈ F | Spanned p F x} ≤ ⌊θ * #S⌋₊ * K ^ 6 := card_spanned_le ht hG hpK hFE hF (by
    have : (18 * #(backEdges G W p) : ℝ) < (⌊θ * #S⌋₊ + 1) * (⌊θ * #S⌋₊ + 1) := by
      calc (18 * #(backEdges G W p) : ℝ) ≤ 18 * (26 * (θ ^ 2 / 1000) * #S ^ 2) := by gcongr
        _ < (θ * #S) * (θ * #S) := by nlinarith [pow_pos (mul_pos hθ hn) 2]
        _ ≤ _ := by gcongr <;> exact (Nat.lt_floor_add_one _).le
    exact_mod_cast this)
  have h₂ : #{x ∈ F | ¬ Spanned p F x} ≤ h * (4 * #W) :=
    card_le_of_not_spanned (hK ▸ hpK) (fun x hx => hFW x (mem_filter.1 hx).1)
      (fun x hx y hy => hF x (mem_filter.1 hx).1 y (mem_filter.1 hy).1)
      fun x hx ⟨b, b', c, c', ⟨h₁, h₂, h₃, h₄⟩, hp⟩ => (mem_filter.1 hx).2 ⟨b, b', c, c',
        ⟨(mem_filter.1 h₁).1, (mem_filter.1 h₂).1, (mem_filter.1 h₃).1, (mem_filter.1 h₄).1⟩, hp⟩
  have h₃ : ⌊θ * #S⌋₊ * K ^ 6 ≤ #S := by
    have : (⌊θ * #S⌋₊ * K ^ 6 : ℝ) ≤ #S := by
      calc _ ≤ θ * #S * K ^ 6 := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = #S := by rw [mul_right_comm, hθK, one_mul]
    exact_mod_cast this
  have h₄ := card_filter_add_card_filter_not (s := F) (Spanned p F)
  nlinarith [card_le_card hWS]

/-- A large `Δ(T₂, T₂, T₂)`-free tournament contains a sequence of small classes, each dominating
the later ones, with at least a fraction `1 / (160 h)` of the vertices in total. -/
private theorem exists_dominating_classes {h : ℕ} (hh : 0 < h) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type} {G : Digraph V}, IsTournament G → ¬ Contains G deltaT2T2T2 →
      ∀ S : Finset V, n₀ ≤ #S → ∃ Z ⊆ S, ∃ p : V → ℕ, #S ≤ 160 * h * #Z ∧
        (∀ j, 2 ^ h * #{v ∈ Z | p v = j} ≤ 9 * #S) ∧
        ∀ u ∈ Z, ∀ v ∈ Z, p u < p v → G.Adj u v := by
  obtain ⟨n₀, hn₀, hpairs⟩ := exists_sparse_pairs hh
  refine ⟨n₀, hn₀, fun {V G} ht hG S hS => ?_⟩
  classical
  obtain ⟨W, hWS, p, F, hSW, hpK, hfib, hFp, hmax, hF⟩ := hpairs ht hG S hS
  obtain ⟨ψ, hψ, hψF⟩ := exists_colouring (q := 40 * h) (by omega) hpK fun x hx => (hFp x hx).ne
  obtain ⟨M, hM⟩ : ∃ M, M = {x ∈ F | ψ x.1 = ψ x.2} := ⟨_, rfl⟩
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = W \ (M.image Prod.fst ∪ M.image Prod.snd) := ⟨_, rfl⟩
  have hSZ : #S ≤ 4 * #Z₀ := by
    have h₁ : 8 * #M ≤ #S := by
      rw [← hM] at hψF
      exact Nat.le_of_mul_le_mul_left (show 5 * h * (8 * #M) ≤ 5 * h * #S by linarith) (by omega)
    have h₂ := le_card_sdiff (M.image Prod.fst ∪ M.image Prod.snd) W
    have h₃ := card_union_le (M.image Prod.fst) (M.image Prod.snd)
    have h₄ := card_image_le (s := M) (f := Prod.fst)
    have h₅ := card_image_le (s := M) (f := Prod.snd)
    rw [← hZ₀] at h₂
    omega
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin (40 * h))))
    ⟨⟨0, by omega⟩, mem_univ _⟩ (f := fun _ => #Z₀) (g := fun i => 40 * h * #{v ∈ Z₀ | ψ v = i}) (by
      rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := ψ) fun _ _ => mem_coe.2 (mem_univ _),
        sum_const, card_fin, smul_eq_mul])
  have hZ : ∀ {v}, v ∈ {v ∈ Z₀ | ψ v = i} →
      (v ∈ W ∧ v ∉ M.image Prod.fst ∪ M.image Prod.snd) ∧ ψ v = i := fun hv => by
    rwa [mem_filter, hZ₀, mem_sdiff] at hv
  refine ⟨{v ∈ Z₀ | ψ v = i}, fun v hv => hWS (hZ hv).1.1, p, by nlinarith, fun j => ?_,
    fun u hu v hv huv => ?_⟩
  · exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      fun v hv => (hZ hv).1.1))).trans (hfib j)
  · obtain ⟨⟨huW, huM⟩, hui⟩ := hZ hu
    obtain ⟨⟨hvW, hvM⟩, hvi⟩ := hZ hv
    by_contra hnot
    have hvu : G.Adj v u := (ht.2 v u fun e => huv.ne (congrArg p e).symm).2 hnot
    obtain ⟨y, hy, ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩⟩ :=
      hmax (u, v) (mem_backEdges.2 ⟨⟨huW, hvW⟩, huv, hvu⟩)
    · refine huM (mem_union_left _ (mem_image.2 ⟨y, ?_, hy₁.symm⟩))
      rw [hM, mem_filter, ← hy₁, ← hψ _ _ hy₂]
      exact ⟨hy, hui.trans hvi.symm⟩
    · refine hvM (mem_union_right _ (mem_image.2 ⟨y, ?_, hy₁.symm⟩))
      rw [hM, mem_filter, ← hy₁, ← hψ _ _ hy₂]
      exact ⟨hy, hui.trans hvi.symm⟩

/-- A set is transitive if it splits into transitive parts, each dominating the later ones. -/
private theorem isTransitiveSet_of_fibers (ht : IsTournament G) {X : Set V} {p : V → ℕ}
    (hp : ∀ u ∈ X, ∀ v ∈ X, p u < p v → G.Adj u v)
    (hX : ∀ j, IsTransitiveSet G {v | v ∈ X ∧ p v = j}) : IsTransitiveSet G X := by
  intro k c hc hadj
  have hle : ∀ i ∈ univ, p (c i) ≤ p (c (finRotate (k + 1) i)) := fun i _ => by
    by_contra! hlt
    exact not_adj_symm ht (hadj i) (hp _ (hc _) _ (hc _) hlt)
  have heq := (sum_eq_sum_iff_of_le hle).1
    (Equiv.sum_comp (finRotate (k + 1)) fun i => p (c i)).symm
  refine hX (p (c 0)) k c (fun i => ⟨hc i, ?_⟩) hadj
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hrot : finRotate (k + 1) i.castSucc = i.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_castSucc, Fin.val_succ]
    exact (hrot ▸ heq i.castSucc (mem_univ _)).symm.trans ih

/-- Transitive subsets of classes that each dominate the later ones combine to a transitive set. -/
private theorem exists_transitive_of_fibers (ht : IsTournament G) {Z : Finset V} {p : V → ℕ}
    (hp : ∀ u ∈ Z, ∀ v ∈ Z, p u < p v → G.Adj u v) {g : ℕ → ℝ}
    (hZ : ∀ j ∈ Z.image p, ∃ X ⊆ {v ∈ Z | p v = j}, IsTransitiveSet G (X : Set V) ∧
      g #{v ∈ Z | p v = j} ≤ #X) :
    ∃ X ⊆ Z, IsTransitiveSet G (X : Set V) ∧ ∑ j ∈ Z.image p, g #{v ∈ Z | p v = j} ≤ #X := by
  classical
  choose! X hXZ hXt hXg using hZ
  have hX : ∀ {j v}, j ∈ Z.image p → v ∈ X j → v ∈ Z ∧ p v = j := fun hj hv =>
    mem_filter.1 (hXZ _ hj hv)
  refine ⟨(Z.image p).biUnion X, biUnion_subset.2 fun j hj v hv => (hX hj hv).1,
    isTransitiveSet_of_fibers ht (p := p) (fun u hu v hv huv => ?_) fun j k c hc => ?_, ?_⟩
  · obtain ⟨i, hi, hu⟩ := mem_biUnion.1 (mem_coe.1 hu)
    obtain ⟨j, hj, hv⟩ := mem_biUnion.1 (mem_coe.1 hv)
    exact hp u (hX hi hu).1 v (hX hj hv).1 huv
  · have hcX : ∀ i, j ∈ Z.image p ∧ c i ∈ X j := fun i => by
      obtain ⟨hci, hpj⟩ := hc i
      obtain ⟨i', hi', hci⟩ := mem_biUnion.1 (mem_coe.1 hci)
      obtain rfl := (hX hi' hci).2.symm.trans hpj
      exact ⟨hi', hci⟩
    exact hXt j (hcX 0).1 k c fun i => (hcX i).2
  · rw [card_biUnion fun i hi j hj hij => disjoint_left.2 fun v hv hv' =>
      hij ((hX hi hv).2.symm.trans (hX hj hv').2), Nat.cast_sum]
    exact sum_le_sum hXg

/-- An exponential in `h` with exponent `ε > 0` exceeds a linear function of `h`. -/
private theorem exists_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, 4 ≤ h ∧ 160 * (h : ℝ) ≤ (2 ^ h / 9 : ℝ) ^ ε := by
  have h₁ : (1 : ℝ) < 2 ^ ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨h, hlt, h4⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 1 h₁).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (160 * 9 ^ ε) by positivity))).and
      (Filter.eventually_ge_atTop 4)).exists
  refine ⟨h, h4, ?_⟩
  have h₂ : ((2 : ℝ) ^ h) ^ ε = (2 ^ ε) ^ h := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [Real.div_rpow (by positivity) (by norm_num), le_div_iff₀ (by positivity), h₂]
  rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  linarith

/--
Resolved true: Choromanski, Chudnovsky and Seymour prove that `Δ(T₂, T₂, T₂)`, their `Δ(2, 2, 2)`,
is a pseudo-hero (Theorem 1.5 with `k = l = 2`); by their 5.1 every `Δ(2, 2, 2)`-free tournament `G`
with `|G| > 1` has a transitive subset of size at least `c |G| / log |G|`, and by 1.7 its
Erdős-Hajnal supremum is `ξ(Δ(2, 2, 2)) = 1`, i.e. every exponent `1 - ε < 1` is attained, which is
statement 8. Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky, J. Fox,
M. Loebl, A. Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach Reports 8
(2011), no. 1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01; resolution: K.
Choromanski, M. Chudnovsky and P. Seymour, Tournaments with near-linear transitive subsets, J.
Combin. Theory Ser. B 109 (2014), 228-249, DOI 10.1016/j.jctb.2014.06.007, Theorem 1.5: a tournament
is a pseudo-hero if and only if it is a pseudo-celebrity (there are c > 0 and d ≥ 0 with α(G) ≥
c|G|/(log|G|)^d for every H-free tournament G with |G| > 1, α(G) the largest transitive subset), and
a strongly-connected tournament with more than one vertex is a pseudo-hero if it equals Δ(2, k, l)
for some k, l ≥ 2 (k standing for T_k); 5.1: for all k, l ≥ 2 there is c > 0 such that every Δ(2, k,
l)-free tournament G with |G| > 1 satisfies α(G) ≥ c|G|/log(|G|); 1.7: a pseudo-hero H satisfies
ξ(H) = 1, where ξ(H) is the supremum of the ε for which some c > 0 gives α(G) ≥ c|G|^ε for every
H-free G; https://doi.org/10.1016/j.jctb.2014.06.007.
-/
public theorem nearLinearTransitiveSubsets_holds : nearLinearTransitiveSubsets := by
  intro ε hε
  obtain ⟨h, h4, hhε⟩ := exists_exponent hε
  obtain ⟨n₀, hn₀, hclass⟩ := exists_dominating_classes (show 0 < h by omega)
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  refine ⟨(n₀ : ℝ)⁻¹, by positivity, fun V _ _ G ht hG => ?_⟩
  suffices H : ∀ (n : ℕ) (S : Finset V), #S = n → S.Nonempty →
      ∃ X ⊆ S, IsTransitiveSet G (X : Set V) ∧ (n₀ : ℝ)⁻¹ * (n : ℝ) ^ (1 - ε) ≤ #X by
    obtain ⟨X, -, hX⟩ := H _ univ rfl univ_nonempty
    exact ⟨X, hX⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hS0
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hS ▸ hS0.card_pos
  rcases lt_or_ge n n₀ with hlt | hge
  · obtain ⟨v, hv⟩ := hS0
    refine ⟨{v}, singleton_subset_iff.2 hv, fun k c hc hadj => ht.1 v ?_, ?_⟩
    · have hcv : ∀ i, c i = v := fun i => by simpa using hc i
      simpa only [hcv] using hadj 0
    · rw [card_singleton, Nat.cast_one, inv_mul_le_iff₀ hn₀', mul_one]
      calc (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn (by linarith)
        _ = n := Real.rpow_one _
        _ ≤ n₀ := by exact_mod_cast hlt.le
  obtain ⟨Z, hZS, p, hcard, hfib, hadj⟩ := hclass ht hG S (hS ▸ hge)
  rw [hS] at hcard hfib
  obtain ⟨X, hXZ, hXt, hX⟩ := exists_transitive_of_fibers ht hadj
    (g := fun m => (n₀ : ℝ)⁻¹ * (m : ℝ) ^ (1 - ε)) fun j hj => by
      refine ih _ ?_ _ rfl (fiber_nonempty_iff_mem_image.2 hj)
      have h₁ : 2 ^ 4 * #{v ∈ Z | p v = j} ≤ 9 * n :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h4)).trans (hfib j)
      have h₂ : 0 < n := hS ▸ hS0.card_pos
      omega
  refine ⟨X, hXZ.trans hZS, hXt, le_trans ?_ hX⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = n / (2 ^ h / 9) := ⟨_, rfl⟩
  have hpart : ∀ j ∈ Z.image p, (#{v ∈ Z | p v = j} : ℝ) * m ^ (-ε) ≤
      (#{v ∈ Z | p v = j} : ℝ) ^ (1 - ε) := by
    intro j hj
    have h₁ : (0 : ℝ) < #{v ∈ Z | p v = j} := by
      exact_mod_cast card_pos.2 (fiber_nonempty_iff_mem_image.2 hj)
    have h₂ : (2 ^ h * #{v ∈ Z | p v = j} : ℝ) ≤ 9 * n := by exact_mod_cast hfib j
    rw [sub_eq_add_neg, Real.rpow_add h₁, Real.rpow_one]
    gcongr ?_ * ?_
    refine Real.rpow_le_rpow_of_nonpos h₁ ?_ (by linarith)
    rw [hm, le_div_iff₀ (by positivity)]
    linarith
  have hmε : (n : ℝ) ^ (-ε) * (160 * h) ≤ m ^ (-ε) := by
    rw [hm, Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 ^ h / 9), div_inv_eq_mul]
    gcongr
  have hcard' : (n : ℝ) ≤ 160 * h * #Z := by exact_mod_cast hcard
  calc (n₀ : ℝ)⁻¹ * (n : ℝ) ^ (1 - ε) = (n₀ : ℝ)⁻¹ * (n * (n : ℝ) ^ (-ε)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ (n₀ : ℝ)⁻¹ * ((160 * h * #Z) * (n : ℝ) ^ (-ε)) := by gcongr
    _ = (n₀ : ℝ)⁻¹ * (#Z * ((n : ℝ) ^ (-ε) * (160 * h))) := by ring
    _ ≤ (n₀ : ℝ)⁻¹ * (#Z * m ^ (-ε)) := by gcongr
    _ = ∑ j ∈ Z.image p, (n₀ : ℝ)⁻¹ * (#{v ∈ Z | p v = j} * m ^ (-ε)) := by
        rw [card_eq_sum_card_image p Z, Nat.cast_sum, sum_mul, mul_sum]
    _ ≤ ∑ j ∈ Z.image p, (n₀ : ℝ)⁻¹ * (#{v ∈ Z | p v = j} : ℝ) ^ (1 - ε) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpart j hj) (by positivity)

end MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted
