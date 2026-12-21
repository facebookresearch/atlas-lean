/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The exponential generating function of tournaments with `d` circular triads

We prove Theorem 10 of Harris and McShane: the exponential generating function
`G_d(x)` of the tournaments with `d` circular triads is a sum over the partitions of
`d`, built from `(1 - x)⁻¹` and the atomic generators `A_i(x)`.

The proof decomposes a tournament on a nonempty set of players by its top component:
the smallest nonempty set `C` of players beating all players outside it. Such a set
is unique, its subtournament is irreducible, and every circular triad lies inside `C`
or inside its complement.
Conversely, an irreducible tournament on a nonempty set `C` and an arbitrary tournament
on its complement glue, with `C` beating the complement, to a tournament whose top
component is `C`. Counting both sides with the product rule
(`egf_mul`) gives `(1 - x) G_d = [d = 0] + ∑_{e=1}^{d} A_e G_{d-e}`, as irreducible
tournaments on at least two players have a circular triad (`atomCount_zero`) and the
single player contributes `x`. The partition formula satisfies the same recursion:
the multinomial coefficient `r!/(r₁! ⋯ r_d!)` of a nonempty partition is the sum, over its
distinct parts `e`, of the coefficients of the partitions left after removing one part
`e` (`countPerms_eq_sum_erase`).

## References

* Ian R. Harris and Ryan P. A. McShane, "Counting Tournaments with a Specified Number of
  Circular Triads", *Journal of Integer Sequences* 27 (2024), Article 24.8.7, Section 3 (the
  decomposition of a tournament into atoms) and Section 4, Theorem 10
  (<https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.html>).
-/

@[expose] public section

open Finset

namespace MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/-- **Atomic generator.** For $d \ge 0$, let $N(n,d)$ count the nontrivial labelled atoms
(irreducible tournaments on $n \ge 2$ labelled players) with exactly $d$ circular triads,
with $N(0,d)=N(1,d)=0$. The atomic generator is $A_d(x)=\sum_{n\ge 0} N(n,d)x^n/n!$.

Source:
Ian R. Harris and Ryan P. A. McShane, [“Counting Tournaments with a Specified Number of Circular
Triads”](https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.pdf), *Journal of Integer
Sequences* 27 (2024), Article 24.8.7, §3, Definition 7. -/
noncomputable def atomicGenerator (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (atomCount n d : ℚ) / n.factorial

variable {n : ℕ} {T : Fin n → Fin n → Bool}

/-! ### Circular triads of a cycle and transitive tournaments -/

private theorem false_of_true (hT : IsTournament T) {i j : Fin n} (h : T i j = true) :
    T j i = false := by
  have hij : i ≠ j := by rintro rfl; simp [hT.1] at h
  have := hT.2 i j hij
  cases hji : T j i <;> simp_all

/-- Three distinct players beating each other cyclically form a circular triad. -/
private theorem isCircularTriad_of_cycle (hT : IsTournament T) {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : T u v = true) (h2 : T v w = true) (h3 : T w u = true) :
    IsCircularTriad T {u, v, w} := by
  have h1' := false_of_true hT h1
  have h2' := false_of_true hT h2
  have h3' := false_of_true hT h3
  have hu := hT.1 u
  have hv := hT.1 v
  have hw := hT.1 w
  refine ⟨card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rw [card_eq_one]
    exact ⟨v, by ext j; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  · rw [card_eq_one]
    exact ⟨w, by ext j; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  · rw [card_eq_one]
    exact ⟨u, by ext j; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩

/-- A tournament on at least two players without circular triads is reducible: a player
of maximal score beats everybody. -/
private theorem isReducible_of_circularTriadCount_eq_zero (hT : IsTournament T)
    (h0 : circularTriadCount T = 0) (hn : 2 ≤ n) : IsReducible T := by
  obtain ⟨v, -, hv⟩ := exists_max_image univ (score T)
    (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  have hbeat : ∀ u, u ≠ v → T v u = true := by
    intro u huv
    by_contra hvu
    have hu : T u v = true := by
      have := hT.2 u v huv
      cases h : T u v <;> simp_all
    have hsub : insert v (univ.filter fun j => T v j) ⊆ univ.filter fun j => T u j := by
      intro w hw
      rw [mem_insert] at hw
      rcases hw with rfl | hw
      · simpa using hu
      have hvw : T v w = true := (mem_filter.1 hw).2
      have hwu : w ≠ u := by rintro rfl; exact hvu hvw
      have hwv : w ≠ v := by rintro rfl; simp [hT.1] at hvw
      refine mem_filter.2 ⟨mem_univ w, ?_⟩
      by_contra huw
      have hwu' : T w u = true := by
        have := hT.2 u w (Ne.symm hwu)
        cases h : T w u <;> simp_all
      have hc : IsCircularTriad T {u, v, w} :=
        isCircularTriad_of_cycle hT huv (Ne.symm hwu) (Ne.symm hwv) hu hvw hwu'
      have hmem : ({u, v, w} : Finset (Fin n)) ∈
          (univ.powersetCard 3).filter (IsCircularTriad T) :=
        mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc.1⟩, hc⟩
      have : 0 < circularTriadCount T := card_pos.2 ⟨_, hmem⟩
      omega
    have hvnot : v ∉ univ.filter fun j => T v j := by simp [hT.1]
    have := card_le_card hsub
    rw [card_insert_of_notMem hvnot] at this
    have := hv u (mem_univ u)
    simp only [score] at *
    omega
  refine ⟨univ.erase v, ?_, fun h => ?_, ?_⟩
  · rw [← card_pos, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    omega
  · have := mem_univ v
    rw [← h] at this
    simp at this
  · intro i hi j hj
    have hjv : j = v := by simpa using hj
    subst hjv
    exact false_of_true hT (hbeat i (ne_of_mem_erase hi))

/-- Irreducible tournaments with no circular triad are trivial: `N(n, 0) = 0`. -/
private theorem atomCount_zero (k : ℕ) : atomCount k 0 = 0 := by
  rw [atomCount, card_eq_zero, filter_eq_empty_iff]
  rintro T - ⟨hT, hI, hk, h0⟩
  exact hI (isReducible_of_circularTriadCount_eq_zero hT h0 hk)

/-! ### Restricting a tournament to a set of players -/

/-- A set `C` of players beating every player outside it. -/
private def Beats (T : Fin n → Fin n → Bool) (C : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∀ j, j ∉ C → T i j = true

/-- The subtournament on `C` is reducible. -/
private def RedOn (T : Fin n → Fin n → Bool) (C : Finset (Fin n)) : Prop :=
  ∃ R ⊆ C, R.Nonempty ∧ R ≠ C ∧ ∀ i ∈ R, ∀ j ∈ C, j ∉ R → T i j = false

/-- `C` is the top component of `T`. -/
private def IsTop (T : Fin n → Fin n → Bool) (C : Finset (Fin n)) : Prop :=
  C.Nonempty ∧ Beats T C ∧ ¬ RedOn T C

private theorem isTournament_restrict {k : ℕ} (hT : IsTournament T) (f : Fin k ↪ Fin n) :
    IsTournament (fun a b => T (f a) (f b)) :=
  ⟨fun a => hT.1 (f a), fun a b hab => hT.2 (f a) (f b) (f.injective.ne hab)⟩

private theorem isReducible_restrict_iff {k : ℕ} (f : Fin k ↪ Fin n) :
    IsReducible (fun a b => T (f a) (f b)) ↔ RedOn T (univ.map f) := by
  constructor
  · rintro ⟨R, hne, hRu, hlose⟩
    refine ⟨R.map f, map_subset_map.2 (subset_univ R), hne.map,
      fun h => hRu (map_injective f h), ?_⟩
    intro i hi j hj hjR
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    obtain ⟨b, -, rfl⟩ := mem_map.1 hj
    exact hlose a ha b fun hb => hjR (mem_map_of_mem f hb)
  · rintro ⟨R, hRC, ⟨i, hi⟩, hRne, hlose⟩
    obtain ⟨j, hjC, hjR⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hRC hRne)
    obtain ⟨a, -, rfl⟩ := mem_map.1 (hRC hi)
    obtain ⟨b, -, rfl⟩ := mem_map.1 hjC
    refine ⟨univ.filter fun a => f a ∈ R, ⟨a, by simpa using hi⟩, fun h => ?_, ?_⟩
    · have := mem_univ b
      rw [← h, mem_filter] at this
      exact hjR this.2
    · intro x hx y hy
      simp only [mem_filter, mem_univ, true_and] at hx hy
      exact hlose (f x) hx (f y) (mem_map_of_mem f (mem_univ y)) hy

private theorem circularTriadCount_restrict {k : ℕ} (f : Fin k ↪ Fin n) :
    circularTriadCount (fun a b => T (f a) (f b)) =
      #{S ∈ (univ.map f).powersetCard 3 | IsCircularTriad T S} := by
  classical
  rw [powersetCard_map, filter_map, card_map, circularTriadCount]
  congr 1
  refine filter_congr fun S _ => ?_
  change _ ↔ IsCircularTriad T (S.map f)
  simp only [IsCircularTriad, card_map, forall_mem_map, filter_map]
  rfl

/-- Every circular triad lies inside a set beating its complement, or outside it. -/
private theorem subset_or_subset_compl (hT : IsTournament T) {C S : Finset (Fin n)}
    (hC : Beats T C) (hS : IsCircularTriad T S) : S ⊆ C ∨ S ⊆ Cᶜ := by
  by_contra h
  simp only [not_or, not_subset, mem_compl, not_not] at h
  obtain ⟨⟨j, hjS, hjC⟩, ⟨i, hiS, hiC⟩⟩ := h
  obtain ⟨k, hk⟩ := card_eq_one.1 (hS.2 j hjS)
  have hkS : k ∈ S ∧ T j k = true := by
    have := mem_singleton_self k
    rw [← hk, mem_filter] at this
    exact this
  have hkC : k ∉ C := fun hkC => by
    have := false_of_true hT hkS.2
    rw [hC k hkC j hjC] at this
    exact Bool.noConfusion this
  have hjk : j ≠ k := by rintro rfl; simp [hT.1] at hkS
  have h2 : ({j, k} : Finset (Fin n)) ⊆ {l ∈ S | T i l} := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_filter.2 ⟨hjS, hC i hiC l hjC⟩
    · exact mem_filter.2 ⟨hkS.1, hC i hiC l hkC⟩
  have := card_le_card h2
  rw [card_pair hjk, hS.2 i hiS] at this
  omega

private theorem circularTriadCount_eq_add (hT : IsTournament T) {C : Finset (Fin n)}
    (hC : Beats T C) :
    circularTriadCount T = #{S ∈ C.powersetCard 3 | IsCircularTriad T S} +
      #{S ∈ Cᶜ.powersetCard 3 | IsCircularTriad T S} := by
  rw [← card_union_of_disjoint, circularTriadCount]
  · congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, mem_union, subset_univ, true_and]
    constructor
    · rintro ⟨h3, hc⟩
      rcases subset_or_subset_compl hT hC hc with h | h
      · exact Or.inl ⟨⟨h, h3⟩, hc⟩
      · exact Or.inr ⟨⟨h, h3⟩, hc⟩
    · rintro (⟨⟨-, h3⟩, hc⟩ | ⟨⟨-, h3⟩, hc⟩) <;> exact ⟨h3, hc⟩
  · refine disjoint_left.2 fun S h1 h2 => ?_
    simp only [mem_filter, mem_powersetCard] at h1 h2
    obtain ⟨x, hx⟩ := card_pos.1 (h1.1.2 ▸ (by norm_num : 0 < 3))
    exact mem_compl.1 (h2.1.1 hx) (h1.1.1 hx)

/-! ### The top component -/

private theorem beats_total (hT : IsTournament T) {C D : Finset (Fin n)}
    (hC : Beats T C) (hD : Beats T D) : C ⊆ D ∨ D ⊆ C := by
  by_contra h
  simp only [not_or, not_subset] at h
  obtain ⟨⟨i, hiC, hiD⟩, ⟨j, hjD, hjC⟩⟩ := h
  have := false_of_true hT (hC i hiC j hjC)
  rw [hD j hjD i hiD] at this
  exact Bool.noConfusion this

private theorem eq_of_beats_of_subset (hT : IsTournament T) {C D : Finset (Fin n)}
    (hC : C.Nonempty) (hCb : Beats T C) (hD : ¬ RedOn T D) (h : C ⊆ D) : C = D := by
  by_contra hne
  obtain ⟨c, hc⟩ := hC
  refine hD ⟨D \ C, sdiff_subset, ?_, fun h' => ?_, ?_⟩
  · obtain ⟨j, hjD, hjC⟩ := exists_of_ssubset (ssubset_of_subset_of_ne h hne)
    exact ⟨j, mem_sdiff.2 ⟨hjD, hjC⟩⟩
  · have : c ∈ D \ C := by rw [h']; exact h hc
    exact (mem_sdiff.1 this).2 hc
  · intro i hi j hjD hj
    have hjC : j ∈ C := by
      by_contra hjC
      exact hj (mem_sdiff.2 ⟨hjD, hjC⟩)
    exact false_of_true hT (hCb j hjC i (mem_sdiff.1 hi).2)

private theorem isTop_unique (hT : IsTournament T) {C D : Finset (Fin n)}
    (hC : IsTop T C) (hD : IsTop T D) : C = D := by
  rcases beats_total hT hC.2.1 hD.2.1 with h | h
  · exact eq_of_beats_of_subset hT hC.1 hC.2.1 hD.2.2 h
  · exact (eq_of_beats_of_subset hT hD.1 hD.2.1 hC.2.2 h).symm

private theorem exists_isTop (hT : IsTournament T) (hn : 0 < n) : ∃ C, IsTop T C := by
  classical
  have huniv : (univ : Finset (Fin n)) ∈ univ.filter fun C => C.Nonempty ∧ Beats T C :=
    mem_filter.2 ⟨mem_univ _, univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩, fun i _ j hj => (hj
      (mem_univ j)).elim⟩
  obtain ⟨C, hCmem, hmin⟩ := exists_min_image _ card ⟨_, huniv⟩
  simp only [mem_filter, mem_univ, true_and] at hCmem hmin
  refine ⟨C, hCmem.1, hCmem.2, ?_⟩
  rintro ⟨R, hRC, hRne, hRC', hlose⟩
  have hD : (C \ R).Nonempty := by
    obtain ⟨j, hjC, hjR⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hRC hRC')
    exact ⟨j, mem_sdiff.2 ⟨hjC, hjR⟩⟩
  have hDb : Beats T (C \ R) := by
    intro i hi j hj
    obtain ⟨hiC, hiR⟩ := mem_sdiff.1 hi
    by_cases hjC : j ∈ C
    · have hjR : j ∈ R := by
        by_contra hjR
        exact hj (mem_sdiff.2 ⟨hjC, hjR⟩)
      have h := hlose j hjR i hiC hiR
      have hij : i ≠ j := by rintro rfl; exact hiR hjR
      have := hT.2 i j hij
      cases h' : T i j <;> simp_all
    · exact hCmem.2 i hiC j hjC
  have := hmin _ ⟨hD, hDb⟩
  have := card_lt_card (sdiff_ssubset hRC hRne)
  omega

/-! ### Gluing tournaments -/

/-- The increasing enumeration of `C`. -/
private noncomputable def emb (C : Finset (Fin n)) : Fin #C ↪ Fin n :=
  (C.orderEmbOfFin rfl).toEmbedding

/-- The position of `i ∈ C` in the increasing enumeration of `C`. -/
private noncomputable def idx (C : Finset (Fin n)) (i : Fin n) (hi : i ∈ C) : Fin #C :=
  (C.orderIsoOfFin rfl).symm ⟨i, hi⟩

private theorem emb_idx (C : Finset (Fin n)) (i : Fin n) (hi : i ∈ C) :
    emb C (idx C i hi) = i := by
  simp only [emb, idx, RelEmbedding.coe_toEmbedding]
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem idx_emb (C : Finset (Fin n)) (a : Fin #C) (h : emb C a ∈ C) :
    idx C (emb C a) h = a := by
  apply (emb C).injective
  rw [emb_idx]

/-- The tournament in which `C` beats its complement, with `T₁` on `C` and `T₂` on the
complement. -/
private noncomputable def glue (C : Finset (Fin n)) (T₁ : Fin #C → Fin #C → Bool)
    (T₂ : Fin #Cᶜ → Fin #Cᶜ → Bool) (i j : Fin n) : Bool :=
  if hi : i ∈ C then
    if hj : j ∈ C then T₁ (idx C i hi) (idx C j hj) else true
  else
    if hj : j ∈ C then false
    else T₂ (idx Cᶜ i (mem_compl.2 hi)) (idx Cᶜ j (mem_compl.2 hj))

private theorem glue_emb_left (C : Finset (Fin n)) (T₁ : Fin #C → Fin #C → Bool)
    (T₂ : Fin #Cᶜ → Fin #Cᶜ → Bool) (a b : Fin #C) :
    glue C T₁ T₂ (emb C a) (emb C b) = T₁ a b := by
  have ha : emb C a ∈ C := C.orderEmbOfFin_mem rfl a
  have hb : emb C b ∈ C := C.orderEmbOfFin_mem rfl b
  simp only [glue, ha, hb, dite_true, idx_emb]

private theorem glue_emb_right (C : Finset (Fin n)) (T₁ : Fin #C → Fin #C → Bool)
    (T₂ : Fin #Cᶜ → Fin #Cᶜ → Bool) (a b : Fin #Cᶜ) :
    glue C T₁ T₂ (emb Cᶜ a) (emb Cᶜ b) = T₂ a b := by
  have ha : emb Cᶜ a ∉ C := mem_compl.1 (Cᶜ.orderEmbOfFin_mem rfl a)
  have hb : emb Cᶜ b ∉ C := mem_compl.1 (Cᶜ.orderEmbOfFin_mem rfl b)
  simp only [glue, ha, hb, dite_false, idx_emb]

private theorem beats_glue (C : Finset (Fin n)) (T₁ : Fin #C → Fin #C → Bool)
    (T₂ : Fin #Cᶜ → Fin #Cᶜ → Bool) : Beats (glue C T₁ T₂) C := by
  intro i hi j hj
  simp [glue, hi, hj]

private theorem isTournament_glue (C : Finset (Fin n)) {T₁ : Fin #C → Fin #C → Bool}
    {T₂ : Fin #Cᶜ → Fin #Cᶜ → Bool} (h₁ : IsTournament T₁) (h₂ : IsTournament T₂) :
    IsTournament (glue C T₁ T₂) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i ∈ C
    · simp [glue, hi, h₁.1]
    · simp [glue, hi, h₂.1]
  · have hne : ∀ (D : Finset (Fin n)) (hi : i ∈ D) (hj : j ∈ D), idx D i hi ≠ idx D j hj :=
      fun D hi hj h => hij (by rw [← emb_idx D i hi, ← emb_idx D j hj, h])
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · simpa [glue, hi, hj] using h₁.2 _ _ (hne C hi hj)
    · simp [glue, hi, hj]
    · simp [glue, hi, hj]
    · simpa [glue, hi, hj] using
        h₂.2 _ _ (hne Cᶜ (mem_compl.2 hi) (mem_compl.2 hj))

private theorem glue_restrict (hT : IsTournament T) {C : Finset (Fin n)} (hC : Beats T C) :
    glue C (fun a b => T (emb C a) (emb C b)) (fun a b => T (emb Cᶜ a) (emb Cᶜ b)) = T := by
  funext i j
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
  · simp [glue, hi, hj, emb_idx]
  · simp [glue, hi, hj, hC i hi j hj]
  · simp [glue, hi, hj, false_of_true hT (hC j hj i hi)]
  · simp [glue, hi, hj, emb_idx]

/-! ### Counting by the top component -/

/-- Tournaments on `Fin k` with `e` circular triads. -/
private def tourSet (k e : ℕ) : Finset (Fin k → Fin k → Bool) :=
  univ.filter fun T => IsTournament T ∧ circularTriadCount T = e

/-- Irreducible tournaments on `Fin k` with `e` circular triads. -/
private def strongSet (k e : ℕ) : Finset (Fin k → Fin k → Bool) :=
  univ.filter fun T => IsTournament T ∧ ¬ IsReducible T ∧ circularTriadCount T = e

/-- The number of irreducible tournaments on `Fin k`, for `k ≥ 1`, with `e` circular
triads: the non-trivial atoms and the single player. -/
private def strongCount (k e : ℕ) : ℕ :=
  atomCount k e + if k = 1 ∧ e = 0 then 1 else 0

private theorem circularTriadCount_eq_zero_of_lt {k : ℕ} (hk : k < 3)
    (T : Fin k → Fin k → Bool) : circularTriadCount T = 0 := by
  rw [circularTriadCount, powersetCard_eq_empty.2 (by simpa using hk), filter_empty,
    card_empty]

private theorem card_strongSet {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    #(strongSet k e) = strongCount k e := by
  rcases Nat.lt_or_ge 1 k with h | h
  · have : ¬ (k = 1 ∧ e = 0) := fun h' => by omega
    rw [strongCount, ite_eq_right this, add_zero, atomCount, strongSet]
    congr 1
    exact filter_congr fun T _ => by simp [h]
  · obtain rfl : k = 1 := by omega
    have h0 : ∀ T : Fin 1 → Fin 1 → Bool, circularTriadCount T = 0 :=
      circularTriadCount_eq_zero_of_lt (by norm_num)
    have ha : atomCount 1 e = 0 := by simp [atomCount]
    rw [strongCount, ha, zero_add]
    by_cases he : e = 0
    · subst he
      rw [ite_eq_left ⟨rfl, rfl⟩, strongSet]
      decide
    · rw [ite_eq_right fun h => he h.2, strongSet, card_eq_zero, filter_eq_empty_iff]
      intro T _ h
      exact he (h.2.2 ▸ h0 T)

open scoped Classical in
/-- Tournaments on `Fin n` with `d` circular triads and top component `C`, in
bijection with pairs of an irreducible tournament on `C` and a tournament on its
complement whose circular triads add up to `d`. -/
private theorem card_filter_isTop (d : ℕ) (C : Finset (Fin n)) (hC : C.Nonempty) :
    #{T ∈ tourSet n d | IsTop T C} =
      #{p ∈ (univ : Finset ((Fin #C → Fin #C → Bool) × (Fin #Cᶜ → Fin #Cᶜ → Bool))) |
        (IsTournament p.1 ∧ ¬ IsReducible p.1) ∧ IsTournament p.2 ∧
          circularTriadCount p.1 + circularTriadCount p.2 = d} := by
  refine card_nbij' (fun T => (fun a b => T (emb C a) (emb C b),
    fun a b => T (emb Cᶜ a) (emb Cᶜ b))) (fun p => glue C p.1 p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [tourSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hT ⊢
    obtain ⟨⟨hT, hd⟩, -, hCb, hCr⟩ := hT
    refine ⟨⟨isTournament_restrict hT _, ?_⟩, isTournament_restrict hT _, ?_⟩
    · rw [isReducible_restrict_iff, emb, C.map_orderEmbOfFin_univ rfl]
      exact hCr
    · rw [circularTriadCount_restrict, circularTriadCount_restrict, emb, emb,
        C.map_orderEmbOfFin_univ rfl, Cᶜ.map_orderEmbOfFin_univ rfl,
        ← circularTriadCount_eq_add hT hCb, hd]
  · intro p hp
    simp only [tourSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨h₁, hr⟩, h₂, hd⟩ := hp
    have hG := isTournament_glue C h₁ h₂
    have e₁ : (fun a b => glue C p.1 p.2 (emb C a) (emb C b)) = p.1 := by
      funext a b
      exact glue_emb_left C p.1 p.2 a b
    have e₂ : (fun a b => glue C p.1 p.2 (emb Cᶜ a) (emb Cᶜ b)) = p.2 := by
      funext a b
      exact glue_emb_right C p.1 p.2 a b
    refine ⟨⟨hG, ?_⟩, hC, beats_glue C p.1 p.2, ?_⟩
    · have c₁ := circularTriadCount_restrict (T := glue C p.1 p.2) (emb C)
      have c₂ := circularTriadCount_restrict (T := glue C p.1 p.2) (emb Cᶜ)
      rw [e₁, emb, C.map_orderEmbOfFin_univ rfl] at c₁
      rw [e₂, emb, Cᶜ.map_orderEmbOfFin_univ rfl] at c₂
      rw [circularTriadCount_eq_add hG (beats_glue C p.1 p.2), ← c₁, ← c₂, hd]
    · have r := isReducible_restrict_iff (T := glue C p.1 p.2) (emb C)
      rw [e₁, emb, C.map_orderEmbOfFin_univ rfl] at r
      exact fun h => hr (r.2 h)
  · intro T hT
    simp only [tourSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hT
    exact glue_restrict hT.1.1 hT.2.2.1
  · intro p _
    refine Prod.ext ?_ ?_
    · funext a b
      exact glue_emb_left C p.1 p.2 a b
    · funext a b
      exact glue_emb_right C p.1 p.2 a b

private theorem card_pairs (d : ℕ) (C : Finset (Fin n)) :
    #{p ∈ (univ : Finset ((Fin #C → Fin #C → Bool) × (Fin #Cᶜ → Fin #Cᶜ → Bool))) |
        (IsTournament p.1 ∧ ¬ IsReducible p.1) ∧ IsTournament p.2 ∧
          circularTriadCount p.1 + circularTriadCount p.2 = d} =
      ∑ e ∈ range (d + 1), #(strongSet #C e) * #(tourSet #Cᶜ (d - e)) := by
  rw [card_eq_sum_card_fiberwise (f := fun p => circularTriadCount p.1)
    (t := range (d + 1))]
  · refine sum_congr rfl fun e he => ?_
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, strongSet, tourSet, mem_product]
    have := mem_range.1 he
    constructor
    · rintro ⟨⟨⟨h₁, hr⟩, h₂, hd⟩, he⟩
      exact ⟨⟨h₁, hr, he⟩, h₂, by omega⟩
    · rintro ⟨⟨h₁, hr, he⟩, h₂, hd⟩
      exact ⟨⟨⟨h₁, hr⟩, h₂, by omega⟩, he⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [coe_range, Set.mem_Iio]
    omega

open scoped Classical in
/-- For `n ≥ 1`, `g_d(n) = ∑_{C ⊆ [n]} ∑_{e ≤ d} s(|C|, e) g_{d-e}(n - |C|)`, where
`s(k, e)` counts the irreducible tournaments on `k` players with `e` circular triads. -/
private theorem tournamentCount_eq_sum (hn : 0 < n) (d : ℕ) :
    tournamentCount n d = ∑ S ∈ (range n).powerset, ∑ e ∈ range (d + 1),
      strongCount #S e * tournamentCount (n - #S) (d - e) := by
  classical
  have hsplit : tourSet n d = univ.biUnion fun C => {T ∈ tourSet n d | IsTop T C} := by
    ext T
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, tourSet]
    constructor
    · intro h
      obtain ⟨C, hC⟩ := exists_isTop h.1 hn
      exact ⟨C, h, hC⟩
    · rintro ⟨C, h, -⟩
      exact h
  have key : tournamentCount n d = ∑ C : Finset (Fin n), ∑ e ∈ range (d + 1),
      strongCount #C e * tournamentCount (n - #C) (d - e) := by
    rw [show tournamentCount n d = #(tourSet n d) from rfl, hsplit, card_biUnion]
    · refine sum_congr rfl fun C _ => ?_
      rcases C.eq_empty_or_nonempty with rfl | hC
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun T _ (h : IsTop T ∅) =>
          Finset.not_nonempty_empty h.1)]
        simp [strongCount, atomCount]
      · rw [card_filter_isTop d C hC, card_pairs]
        refine sum_congr rfl fun e _ => ?_
        rw [card_strongSet (card_pos.2 hC)]
        congr 1
        change tournamentCount #Cᶜ (d - e) = _
        rw [card_compl, Fintype.card_fin]
    · intro C _ D _ hCD
      exact disjoint_filter.2 fun T hT h₁ h₂ =>
        hCD (isTop_unique (mem_filter.1 hT).2.1 h₁ h₂)
  rw [key, ← powerset_univ, sum_powerset_apply_card
    (fun k => ∑ e ∈ range (d + 1), strongCount k e * tournamentCount (n - k) (d - e)),
    sum_powerset_apply_card
    (fun k => ∑ e ∈ range (d + 1), strongCount k e * tournamentCount (n - k) (d - e)),
    card_univ, Fintype.card_fin, card_range]

/-! ### The recursion for the exponential generating functions -/

/-- `G_d(x) = ∑_n g_d(n) xⁿ / n!`. -/
private noncomputable def tournamentEGF (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (tournamentCount n d : ℚ) / n.factorial

private theorem tournamentCount_zero (d : ℕ) :
    tournamentCount 0 d = if d = 0 then 1 else 0 := by
  have h0 : ∀ T : Fin 0 → Fin 0 → Bool, circularTriadCount T = 0 :=
    circularTriadCount_eq_zero_of_lt (by norm_num)
  split_ifs with hd
  · subst hd
    decide
  · rw [tournamentCount, card_eq_zero, filter_eq_empty_iff]
    intro T _ h
    exact hd (h.2 ▸ h0 T)

private theorem atomicGenerator_zero : atomicGenerator 0 = 0 := by
  ext k
  simp [atomicGenerator, atomCount_zero]

private theorem egf_strongCount (e : ℕ) :
    PowerSeries.mk (fun k => (strongCount k e : ℚ) / k.factorial) =
      atomicGenerator e + if e = 0 then PowerSeries.X else 0 := by
  ext k
  rw [PowerSeries.coeff_mk, map_add, atomicGenerator, PowerSeries.coeff_mk, strongCount]
  by_cases he : e = 0 <;> by_cases hk : k = 1 <;> simp [he, hk, PowerSeries.coeff_X]

/-- `G_d = [d = 0] + ∑_{e ≤ d} S_e G_{d-e}`, where `S_e` is the exponential generating
function of the irreducible tournaments with `e` circular triads. -/
private theorem tournamentEGF_eq_add_sum (d : ℕ) :
    tournamentEGF d = PowerSeries.C (if d = 0 then (1 : ℚ) else 0) + ∑ e ∈ range (d + 1),
      PowerSeries.mk (fun k => (strongCount k e : ℚ) / k.factorial) *
        tournamentEGF (d - e) := by
  unfold tournamentEGF
  rw [sum_congr rfl fun e _ => (egf_mul (fun k => strongCount k e)
    (fun m => tournamentCount m (d - e))
    (fun n => ∑ S ∈ (range n).powerset, strongCount #S e * tournamentCount (n - #S) (d - e))
    fun _ => rfl).symm]
  ext n
  rw [map_add, map_sum]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tournamentCount_zero, strongCount, atomCount]
  · have h : (tournamentCount n d : ℚ) = ∑ e ∈ range (d + 1),
        ((∑ S ∈ (range n).powerset, strongCount #S e * tournamentCount (n - #S) (d - e) : ℕ) :
          ℚ) := by
      rw [tournamentCount_eq_sum hn, sum_comm, Nat.cast_sum]
    simp only [hn.ne', ite_false, zero_add, h, sum_div]

/-- `(1 - x) G_d = [d = 0] + ∑_{e=1}^{d} A_e G_{d-e}`. -/
private theorem one_sub_X_mul_tournamentEGF (d : ℕ) :
    (1 - PowerSeries.X) * tournamentEGF d =
      PowerSeries.C (if d = 0 then (1 : ℚ) else 0) +
        ∑ e ∈ Ico 1 (d + 1), atomicGenerator e * tournamentEGF (d - e) := by
  have h := tournamentEGF_eq_add_sum d
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1)] at h
  simp only [egf_strongCount, atomicGenerator_zero, ite_true, zero_add, Nat.sub_zero] at h
  have hs : ∑ e ∈ Ico 1 (d + 1),
      (atomicGenerator e + if e = 0 then PowerSeries.X else 0) * tournamentEGF (d - e) =
        ∑ e ∈ Ico 1 (d + 1), atomicGenerator e * tournamentEGF (d - e) :=
    sum_congr rfl fun e he => by
      rw [ite_eq_right (by have := (mem_Ico.1 he).1; omega), add_zero]
  rw [hs] at h
  linear_combination h

private theorem tournamentEGF_eq_inv_mul (d : ℕ) :
    tournamentEGF d = (1 - PowerSeries.X)⁻¹ *
      (PowerSeries.C (if d = 0 then (1 : ℚ) else 0) +
        ∑ e ∈ Ico 1 (d + 1), atomicGenerator e * tournamentEGF (d - e)) := by
  rw [← one_sub_X_mul_tournamentEGF, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp),
    one_mul]

/-! ### The partition formula -/

private theorem countPerms_rat_eq (m : Multiset ℕ) :
    (m.countPerms : ℚ) =
      (m.card.factorial : ℚ) / ∏ i ∈ m.toFinset, ((m.count i).factorial : ℚ) := by
  have h := Nat.multinomial_spec m.toFinset (fun i ↦ m.count i)
  rw [Multiset.toFinset_sum_count_eq] at h
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity)).2
  rw [mul_comm, ← Nat.cast_prod, ← Nat.cast_mul]
  exact_mod_cast h

private theorem prod_count_erase {m : Multiset ℕ} {e : ℕ} (he : e ∈ m) :
    ∏ i ∈ m.toFinset, ((m.count i).factorial : ℚ) =
      m.count e * ∏ i ∈ (m.erase e).toFinset, (((m.erase e).count i).factorial : ℚ) := by
  have hsub : (m.erase e).toFinset ⊆ m.toFinset :=
    Multiset.toFinset_subset.2 (Multiset.erase_subset e m)
  rw [prod_subset (f := fun i => (((m.erase e).count i).factorial : ℚ)) hsub fun i _ hi' => by
    rw [Multiset.count_eq_zero.2 (by simpa using hi'), Nat.factorial_zero, Nat.cast_one]]
  have he' : e ∈ m.toFinset := Multiset.mem_toFinset.2 he
  rw [← mul_prod_erase _ _ he', ← mul_prod_erase _ _ he', Multiset.count_erase_self,
    ← mul_assoc]
  congr 1
  · rw [← Nat.cast_mul, Nat.mul_factorial_pred (Multiset.count_ne_zero.2 he)]
  · exact prod_congr rfl fun i hi => by rw [Multiset.count_erase_of_ne (ne_of_mem_erase hi)]

/-- Classifying the arrangements of a multiset by their first element:
`r!/(r₁! ⋯ r_d!) = ∑_e (r - 1)!/(r₁! ⋯ (r_e - 1)! ⋯ r_d!)`. -/
private theorem countPerms_eq_sum_erase {m : Multiset ℕ} (hm : m ≠ 0) :
    (m.countPerms : ℚ) = ∑ e ∈ m.toFinset, ((m.erase e).countPerms : ℚ) := by
  have key : ∀ e ∈ m.toFinset, ((m.erase e).countPerms : ℚ) =
      (Multiset.card m - 1).factorial * m.count e /
        ∏ i ∈ m.toFinset, ((m.count i).factorial : ℚ) := by
    intro e he
    have he' := Multiset.mem_toFinset.1 he
    have hc : (m.count e : ℚ) ≠ 0 := by exact_mod_cast Multiset.count_ne_zero.2 he'
    rw [countPerms_rat_eq, prod_count_erase he', Multiset.card_erase_of_mem he',
      Nat.pred_eq_sub_one, mul_comm (m.count e : ℚ), mul_div_mul_right _ _ hc]
  rw [sum_congr rfl key, ← sum_div, ← mul_sum, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq,
    countPerms_rat_eq, mul_comm, ← Nat.cast_mul,
    Nat.mul_factorial_pred (Multiset.card_pos.2 hm).ne']

/-- The right-hand side of Theorem 10. -/
private noncomputable def partitionSum (d : ℕ) : PowerSeries ℚ :=
  ∑ p : Nat.Partition d, (p.parts.countPerms : ℚ) •
    ((1 - PowerSeries.X)⁻¹ ^ (1 + Multiset.card p.parts) * (p.parts.map atomicGenerator).prod)

private theorem parts_ne_zero {d : ℕ} (hd : 0 < d) (p : Nat.Partition d) : p.parts ≠ 0 := by
  intro h
  have := p.parts_sum
  rw [h, Multiset.sum_zero] at this
  omega

private theorem sum_mul_partitionSum {d : ℕ} (hd : 0 < d) :
    ∑ e ∈ Ico 1 (d + 1), atomicGenerator e * partitionSum (d - e) =
      ∑ p : Nat.Partition d, (p.parts.countPerms : ℚ) •
        ((1 - PowerSeries.X)⁻¹ ^ Multiset.card p.parts *
          (p.parts.map atomicGenerator).prod) := by
  have hR : ∑ p : Nat.Partition d, (p.parts.countPerms : ℚ) •
        ((1 - PowerSeries.X)⁻¹ ^ Multiset.card p.parts *
          (p.parts.map atomicGenerator).prod) =
      ∑ p : Nat.Partition d, ∑ e ∈ p.parts.toFinset, ((p.parts.erase e).countPerms : ℚ) •
        ((1 - PowerSeries.X)⁻¹ ^ Multiset.card p.parts *
          (p.parts.map atomicGenerator).prod) :=
    sum_congr rfl fun p _ => by rw [countPerms_eq_sum_erase (parts_ne_zero hd p), sum_smul]
  rw [hR]
  simp only [partitionSum, mul_sum]
  rw [sum_sigma', sum_sigma']
  let E {e : ℕ} (he : e ∈ Ico 1 (d + 1)) :=
    Nat.Partition.partitionWithPartEquiv (mem_Ico.1 he).1 (Nat.le_of_lt_succ (mem_Ico.1 he).2)
  have bounds {p : Nat.Partition d} {e : ℕ} (he : e ∈ p.parts) : e ∈ Ico 1 (d + 1) :=
    mem_Ico.2 ⟨p.parts_pos he, Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts he)⟩
  refine sum_bij' (fun x hx => ⟨((E (mem_sigma.1 hx).1).symm x.2).val, x.1⟩)
    (fun y hy => let he := Multiset.mem_toFinset.1 (mem_sigma.1 hy).2
                 ⟨y.2, E (bounds he) ⟨y.1, he⟩⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_sigma.2 ⟨mem_univ _, Multiset.mem_toFinset.2 ((E (mem_sigma.1 hx).1).symm x.2).2⟩
  · intro y hy
    exact mem_sigma.2 ⟨bounds (Multiset.mem_toFinset.1 (mem_sigma.1 hy).2), mem_univ _⟩
  · intro x hx
    exact Sigma.ext rfl (heq_of_eq ((E (mem_sigma.1 hx).1).apply_symm_apply x.2))
  · intro y hy
    have he := Multiset.mem_toFinset.1 (mem_sigma.1 hy).2
    exact Sigma.ext (congrArg Subtype.val ((E (bounds he)).symm_apply_apply ⟨y.1, he⟩)) HEq.rfl
  · intro x hx
    let e := E (mem_sigma.1 hx).1
    have hb := mem_Ico.1 (mem_sigma.1 hx).1
    have herase : (e.symm x.2).val.parts.erase x.1 = x.2.parts := by
      rw [← Nat.Partition.partitionWithPartEquiv_apply_parts hb.1 (Nat.le_of_lt_succ hb.2)
        (e.symm x.2)]
      exact congrArg Nat.Partition.parts (e.apply_symm_apply x.2)
    rw [herase]
    simp only [E, Nat.Partition.partitionWithPartEquiv_symm_apply_parts,
      Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, mul_smul_comm]
    congr 1
    ring

private theorem partitionSum_eq (d : ℕ) :
    partitionSum d = (1 - PowerSeries.X)⁻¹ *
      (PowerSeries.C (if d = 0 then (1 : ℚ) else 0) +
        ∑ e ∈ Ico 1 (d + 1), atomicGenerator e * partitionSum (d - e)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [partitionSum]
  · rw [ite_eq_right hd.ne', map_zero, zero_add, sum_mul_partitionSum hd, mul_sum, partitionSum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_comm (Multiset.card p.parts) 1]

/-- **Tournament enumeration by circular triads.** For $d \ge 0$, let $g_d(n)$ count labelled
tournaments on $n$ players with exactly $d$ circular triads. Include the empty tournament,
so $g_0(0)=1$ and $g_d(0)=0$ for $d>0$. Then
$\sum_{n\ge 0} g_d(n)x^n/n! = \sum_{p\vdash d} \frac{r!}{r_1!\cdots r_d!}
(1-x)^{-(1+r)}\prod_{i=1}^d A_i(x)^{r_i}$,
where $r_i$ is the multiplicity of part $i$ in $p$, $r=\sum_i r_i$ is its number of parts,
and $A_i(x)$ is the atomic generator for nontrivial labelled atoms with $i$ circular triads.
For $d=0$ the empty partition gives $1/(1-x)$.

Source:
Ian R. Harris and Ryan P. A. McShane, [“Counting Tournaments with a Specified Number of Circular
Triads”](https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.pdf), *Journal of Integer
Sequences* 27 (2024), Article 24.8.7, §4, Theorem 10. -/
theorem tournament_egf (d : ℕ) :
    PowerSeries.mk (fun n => (tournamentCount n d : ℚ) / n.factorial) =
      ∑ p : Nat.Partition d,
        ((p.parts.card.factorial : ℚ) /
            ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : ℚ)) •
          ((1 - PowerSeries.X)⁻¹ ^ (1 + p.parts.card) *
            (p.parts.map atomicGenerator).prod) := by
  simp_rw [← countPerms_rat_eq]
  change tournamentEGF d = partitionSum d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rw [tournamentEGF_eq_inv_mul, partitionSum_eq]
    congr 2
    exact sum_congr rfl fun e he => by rw [ih (d - e) (by have := mem_Ico.1 he; omega)]

end MathlibExt.GraphTheory.TournamentScoreSequenceWanted
