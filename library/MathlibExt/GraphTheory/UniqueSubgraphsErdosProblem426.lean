/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/426.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the definitions `conjecture` and `disprovedForm` and the statement of
`conjecture_refuted`.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SubgraphIsomorphism
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.SetFamily.SunflowerLemma
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Erdős Problem 426 on graphs with many unique subgraphs is false

A unique subgraph of a graph `H` on a finite vertex set is a spanning subgraph of `H` that is
isomorphic to no other spanning subgraph of `H`. Erdős Problem 426 asks whether, for some constant
`c > 0` and infinitely many `n`, some graph on `n` vertices has at least
`c * 2 ^ (n choose 2) / n!` unique subgraphs. This module proves that the answer is no.

## Main declarations

* `conjecture`: the statement of the problem.
* `disprovedForm`: its negation, as a proposition.
* `conjecture_refuted`: the statement of the problem is false.
-/

@[expose] public section

open Filter SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem426Wanted

/-! Source record `FC-ErdosProblem426`, ported from FormalConjectures
`ErdosProblems/426.lean` (`theorem erdos_426`) and checked against
erdosproblems.com/426. `IsUniqueSubgraph` and `uniqueSubgraphCount` are
MathlibExt's (ported from FC's `FormalConjecturesForMathlib`); the FC
`isUniqueSubgraph_bot_bot` sanity check is omitted. Status: resolved
false (Bradač and Christoph [BrCh24]: `f(n) = o(2^C(n,2)/n!)`). The
historical positive proposition is preserved as `conjecture` and its
negation as `disprovedForm`; `conjecture_refuted` proves the negation. -/

/-- **Many unique subgraphs (Erdős Problem 426).** For a graph $H$ on a finite vertex set, let
$u(H)$ be the number of spanning subgraphs of $H$ that are isomorphic to no other spanning
subgraph of $H$ (its unique subgraphs). The statement is that there is a real constant $c > 0$
such that for infinitely many $n$ some graph $H$ on $n$ vertices has
$u(H) \ge c \cdot 2^{\binom{n}{2}} / n!$. -/
def conjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ (n : ℕ) in atTop, ∃ H : SimpleGraph (Fin n),
      c * ((2 : ℝ) ^ n.choose 2 / n.factorial) ≤ (uniqueSubgraphCount H : ℝ)

/-- **Negation of the Erdős Problem 426 statement.** For a graph $H$ on a finite vertex set, let
$u(H)$ be the number of spanning subgraphs of $H$ that are isomorphic to no other spanning
subgraph of $H$. This is the proposition that there is no real constant $c > 0$ such that for
infinitely many $n$ some graph $H$ on $n$ vertices has $u(H) \ge c \cdot 2^{\binom{n}{2}} / n!$.
-/
def disprovedForm : Prop := ¬ conjecture

open Finset
open scoped Pointwise Topology

/-! ### Subsets of a finite type with a group action -/

section Action

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private lemma sum_sq_card_sub_two_mul_card (s : Finset E) :
    ∑ Γ ∈ s.powerset, ((#s : ℝ) - 2 * #Γ) ^ 2 = (#s : ℝ) * 2 ^ #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    have h : ∀ Γ ∈ s.powerset, ((#(insert a s) : ℝ) - 2 * #Γ) ^ 2 +
        ((#(insert a s) : ℝ) - 2 * #(insert a Γ)) ^ 2 = 2 * ((#s : ℝ) - 2 * #Γ) ^ 2 + 2 := by
      intro Γ hΓ
      rw [card_insert_of_notMem ha, card_insert_of_notMem fun h => ha (mem_powerset.mp hΓ h)]
      push_cast; ring
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, ih, card_insert_of_notMem ha]
    simp only [sum_const, card_powerset, nsmul_eq_mul]
    push_cast; ring

/-- The edge boundary of a down-set `D` of the cube of all subsets of `E` has at most
`√|E| * 2 ^ |E|` edges. -/
private lemma sum_boundary_le (D : Finset (Finset E)) (hD : ∀ Γ ∈ D, ∀ Δ ⊆ Γ, Δ ∈ D) :
    ∑ Γ ∈ D, (#{e | e ∉ Γ ∧ insert e Γ ∉ D} : ℝ) ≤
      √(Fintype.card E) * 2 ^ Fintype.card E := by
  have inner : ∑ Γ ∈ D, #{e | e ∉ Γ ∧ insert e Γ ∈ D} = ∑ Γ ∈ D, #Γ := by
    rw [← card_sigma, ← card_sigma]
    refine card_nbij' (fun x => ⟨insert x.2 x.1, x.2⟩) (fun x => ⟨x.1.erase x.2, x.2⟩)
      ?_ ?_ ?_ ?_ <;> rintro ⟨Γ, e⟩ h <;> simp_all [hD Γ _ _ (erase_subset e Γ)]
  have split (Γ : Finset E) : (#{e | e ∉ Γ ∧ insert e Γ ∉ D} : ℝ) =
      Fintype.card E - #Γ - #{e | e ∉ Γ ∧ insert e Γ ∈ D} := by
    have h1 := card_filter_add_card_filter_not (s := Γᶜ) (fun e => insert e Γ ∈ D)
    have h2 := card_add_card_compl Γ
    simp only [← filter_filter, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff]
    rify at h1 h2
    linarith
  have total : ∑ Γ ∈ D, (#{e | e ∉ Γ ∧ insert e Γ ∉ D} : ℝ) =
      ∑ Γ ∈ D, ((Fintype.card E : ℝ) - 2 * #Γ) := by
    have := congrArg (Nat.cast (R := ℝ)) inner
    push_cast at this
    simp only [split, sum_sub_distrib, this, ← mul_sum]
    ring
  rw [total]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∑ Γ ∈ D, ((Fintype.card E : ℝ) - 2 * #Γ)) ^ 2
      ≤ #D * ∑ Γ ∈ D, ((Fintype.card E : ℝ) - 2 * #Γ) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 2 ^ Fintype.card E * (Fintype.card E * 2 ^ Fintype.card E) := by
      gcongr
      · exact_mod_cast (card_le_univ D).trans_eq Fintype.card_finset
      · rw [← card_univ, ← sum_sq_card_sub_two_mul_card, powerset_univ]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = (√(Fintype.card E) * 2 ^ Fintype.card E) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

open scoped Classical in
/-- The sets that meet every member of a family. -/
private noncomputable def meetAll {ι : Type*} (s : Finset ι) (B : ι → Finset E) :
    Finset (Finset E) := {Γ | ∀ i ∈ s, ¬ Disjoint Γ (B i)}

private lemma mem_meetAll {ι : Type*} {s : Finset ι} {B : ι → Finset E} {Γ : Finset E} :
    Γ ∈ meetAll s B ↔ ∀ i ∈ s, ¬ Disjoint Γ (B i) := by simp [meetAll]

/-- For a pairwise disjoint family of sets of size at most `d`, the proportion of the sets that
meet all its members is at most `(1 - (1 / 2) ^ d) ^ #s`. -/
private lemma card_meetAll_le {ι : Type*} (s : Finset ι) (B : ι → Finset E) (d : ℕ)
    (hd : ∀ i ∈ s, #(B i) ≤ d) (hdisj : (s : Set ι).PairwiseDisjoint B) :
    (#(meetAll s B) : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ d) ^ #s * 2 ^ Fintype.card E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [meetAll]
  | insert j s hj ih =>
    have ih := ih (fun i hi => hd i (mem_insert_of_mem hi)) (hdisj.subset (by simp))
    set A := meetAll s B with hA
    have hsplit : meetAll (insert j s) B = A.filter fun Γ => ¬ Disjoint Γ (B j) := by
      ext Γ; simp [hA, mem_meetAll, and_comm]
    -- removing `B j` from the members of `A` gives members that miss `B j`
    have hclear : #A ≤ #{Γ ∈ A | Disjoint Γ (B j)} * 2 ^ d := by
      calc #A ≤ #({Γ ∈ A | Disjoint Γ (B j)} ×ˢ (B j).powerset) := by
            refine card_le_card_of_injOn (fun Γ => (Γ \ B j, Γ ∩ B j)) (fun Γ hΓ => ?_)
              fun Γ _ Δ _ h => ?_
            · simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_coe,
                mem_powerset, hA, mem_meetAll] at hΓ ⊢
              refine ⟨⟨fun i hi h => hΓ i hi ?_, sdiff_disjoint⟩, inter_subset_right⟩
              have hij : Disjoint (B i) (B j) := hdisj (by simp [hi]) (by simp)
                fun h => hj (h ▸ hi)
              rw [Finset.disjoint_left] at h hij ⊢
              exact fun x hx hxi => h (mem_sdiff.mpr ⟨hx, hij hxi⟩) hxi
            · simp only [Prod.mk.injEq] at h
              rw [← sdiff_union_inter Γ (B j), ← sdiff_union_inter Δ (B j), h.1, h.2]
        _ ≤ _ := by
          rw [card_product, card_powerset]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hd j (mem_insert_self _ _)))
    have hcount := card_filter_add_card_filter_not (s := A) fun Γ => Disjoint Γ (B j)
    rw [hsplit, card_insert_of_notMem hj, pow_succ]
    have hpow : (0 : ℝ) < (1 / 2) ^ d := by positivity
    have hmul : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
    have h1 : (#A : ℝ) * (1 / 2) ^ d ≤ #{Γ ∈ A | Disjoint Γ (B j)} := by
      have : (#A : ℝ) ≤ #{Γ ∈ A | Disjoint Γ (B j)} * 2 ^ d := by exact_mod_cast hclear
      nlinarith [mul_le_mul_of_nonneg_right this hpow.le]
    have h2 : (#{Γ ∈ A | ¬ Disjoint Γ (B j)} : ℝ) ≤ (1 - (1 / 2) ^ d) * #A := by
      rify at hcount
      linarith
    have hle1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc _ ≤ (1 - (1 / 2) ^ d) * (#A : ℝ) := h2
      _ ≤ (1 - (1 / 2) ^ d) * ((1 - (1 / 2) ^ d) ^ #s * 2 ^ Fintype.card E) := by gcongr
      _ = _ := by ring

variable {P : Type*} [Group P] [MulAction P E]

/-- For every `p` some set `T`, of at least a third of the points that `p` moves, has all its
points moved out of `T`. -/
private lemma exists_card_moved_le (p : P) :
    ∃ T : Finset E, (∀ e ∈ T, p • e ∉ T) ∧ #{e : E | p • e ≠ e} ≤ 3 * #T := by
  obtain ⟨T, hT, hmax⟩ := exists_max_image (univ.filter fun T : Finset E => ∀ e ∈ T, p • e ∉ T) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmax
  refine ⟨T, hT, ?_⟩
  have hsub : ({e | p • e ≠ e} : Finset E) ⊆ T ∪ (p • T ∪ p⁻¹ • T) := by
    intro e he
    have hne : p • e ≠ e := by simpa using he
    by_contra hcon
    simp only [mem_union, not_or, mem_inv_smul_finset_iff] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have := hmax (insert e T) (by
      simp only [mem_insert, not_or, forall_eq_or_imp]
      exact ⟨⟨hne, h3⟩, fun x hx => ⟨fun h => h2 (h ▸ smul_mem_smul_finset hx), hT x hx⟩⟩)
    rw [card_insert_of_notMem h1] at this
    omega
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [card_smul_finset] at this
  omega

/-- If `p` moves every point of `T` out of `T`, then `p` fixes at most one in `2 ^ #T` sets. -/
private lemma card_fixed_mul_le (p : P) {T : Finset E} (hT : ∀ e ∈ T, p • e ∉ T) :
    #{Γ : Finset E | p • Γ = Γ} * 2 ^ #T ≤ 2 ^ Fintype.card E := by
  have h : #{Γ : Finset E | p • Γ = Γ} ≤ #Tᶜ.powerset := by
    refine card_le_card_of_injOn (· \ T) (fun Γ _ => ?_) fun Γ hΓ Δ hΔ h => ?_
    · simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      exact fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hΓ hΔ
      have key (e : E) (he : e ∉ T) : e ∈ Γ ↔ e ∈ Δ := by
        simpa [he] using congrArg (e ∈ ·) h
      ext e
      by_cases he : e ∈ T
      · rw [← smul_mem_smul_finset_iff p, hΓ, ← smul_mem_smul_finset_iff (s := Δ) p, hΔ]
        exact key _ (hT e he)
      · exact key e he
  rw [card_powerset] at h
  calc _ ≤ 2 ^ #Tᶜ * 2 ^ #T := Nat.mul_le_mul_right _ h
    _ = 2 ^ Fintype.card E := by rw [← pow_add, card_compl_add_card]

variable (P)

open scoped Classical in
/-- The sets `Γ` with `p • Γ ⊆ K` for exactly one `p`. -/
private noncomputable def onceIn (K : Finset E) : Finset (Finset E) :=
  {Γ | ∃! p : P, p • Γ ⊆ K}

private lemma mem_onceIn {K Γ : Finset E} : Γ ∈ onceIn P K ↔ ∃! p : P, p • Γ ⊆ K := by
  simp [onceIn]

open scoped Classical in
/-- The sets inside `K` that are their only translate inside `K`. -/
private noncomputable def uniqueIn (K : Finset E) : Finset (Finset E) :=
  {G | G ⊆ K ∧ ∀ p : P, p • G ⊆ K → p • G = G}

private lemma mem_uniqueIn {K G : Finset E} :
    G ∈ uniqueIn P K ↔ G ⊆ K ∧ ∀ p : P, p • G ⊆ K → p • G = G := by
  simp [uniqueIn]

/-- If `Kᶜ` is large, then `onceIn P K` is small. -/
private lemma card_compl_mul_card_onceIn_le (K : Finset E) :
    (#Kᶜ : ℝ) * #(onceIn P K) ≤ √(Fintype.card E) * 2 ^ Fintype.card E := by
  classical
  set D : Finset (Finset E) := {Γ | ∃ p : P, p • Γ ⊆ K} with hDdef
  have memD (Γ : Finset E) : Γ ∈ D ↔ ∃ p : P, p • Γ ⊆ K := by simp [hDdef]
  refine le_trans ?_ (sum_boundary_le D fun Γ hΓ Δ hΔ => ?_)
  · have hsub : onceIn P K ⊆ D := fun Γ hΓ => (memD Γ).mpr ((mem_onceIn P).mp hΓ).exists
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨p, hp, huniq⟩ := (mem_onceIn P).mp hΓ
    -- adding `p⁻¹ • f`, for `f ∉ K`, leaves no translate inside `K`
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun f => p⁻¹ • f) (fun f hf => ?_)
      (MulAction.injective p⁻¹).injOn)
    have hf : f ∉ K := by simpa using hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h => hf (hp ?_), fun h => hf ?_⟩
    · simpa using smul_mem_smul_finset (a := p) h
    · obtain ⟨q, hq⟩ := (memD _).mp h
      have hqp : q = p := huniq q ((smul_finset_subset_smul_finset (subset_insert _ _)).trans hq)
      subst hqp
      exact hq (by simpa using smul_mem_smul_finset (a := q) (mem_insert_self (q⁻¹ • f) Γ))
  · obtain ⟨p, hp⟩ := (memD Γ).mp hΓ
    exact (memD Δ).mpr ⟨p, (smul_finset_subset_smul_finset hΔ).trans hp⟩

variable [Fintype P]

open scoped Classical in
/-- The pairs of a nontrivial group element and a set it fixes. -/
private noncomputable def fixedPairs (E : Type*) [Fintype E] [DecidableEq E] [MulAction P E] :
    Finset (P × Finset E) :=
  {x | x.1 ≠ 1 ∧ x.1 • x.2 = x.2}

/-- A bound for `uniqueIn P K` in terms of `onceIn P K` and the sets with a nontrivial
stabilizer. -/
private lemma card_mul_card_uniqueIn_le (K : Finset E) :
    Fintype.card P * #(uniqueIn P K) ≤ #(onceIn P K) + 2 * #(fixedPairs P E) := by
  classical
  have h1 : Fintype.card P * #(uniqueIn P K) =
      ∑ Γ : Finset E, #{p : P | p • Γ ∈ uniqueIn P K} := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p _ => ?_
    refine card_nbij' (fun Γ => p⁻¹ • Γ) (fun Γ => p • Γ) ?_ ?_ ?_ ?_ <;> intro Γ hΓ <;> simp_all
  have h2 : #(onceIn P K) + 2 * #(fixedPairs P E) =
      ∑ Γ : Finset E, ((if Γ ∈ onceIn P K then 1 else 0) +
        2 * #{p : P | p ≠ 1 ∧ p • Γ = Γ}) := by
    simp only [fixedPairs, card_filter, Fintype.sum_prod_type_right, sum_add_distrib, ← mul_sum]
    simp
  rw [h1, h2]
  refine sum_le_sum fun Γ _ => ?_
  rcases ({p : P | p • Γ ∈ uniqueIn P K} : Finset P).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · simp [h0]
  have hp₀ : p₀ • Γ ∈ uniqueIn P K := by simpa using hp₀
  obtain ⟨hK₀, huniq⟩ := (mem_uniqueIn P).mp hp₀
  -- the elements moving `Γ` into `K` form a coset of its stabilizer
  have stab (q : P) (hq : q • Γ ⊆ K) : (p₀⁻¹ * q) • Γ = Γ := by
    have := huniq (q * p₀⁻¹) (by simpa [mul_smul] using hq)
    rw [mul_smul, inv_smul_smul] at this
    rw [mul_smul, this, inv_smul_smul]
  have hle : #{p : P | p • Γ ∈ uniqueIn P K} ≤ #{p : P | p ≠ 1 ∧ p • Γ = Γ} + 1 := by
    refine (card_le_card_of_injOn (t := insert 1 ({p : P | p ≠ 1 ∧ p • Γ = Γ} : Finset P))
      (fun q => p₀⁻¹ * q) (fun q hq => ?_) (mul_right_injective _).injOn).trans (card_insert_le _ _)
    have hq : q • Γ ∈ uniqueIn P K := by simpa using hq
    have := stab q ((mem_uniqueIn P).mp hq).1
    by_cases h : p₀⁻¹ * q = 1 <;> simp [h, this]
  rcases Nat.eq_zero_or_pos #{p : P | p ≠ 1 ∧ p • Γ = Γ} with h | h
  · have honce : Γ ∈ onceIn P K := by
      refine (mem_onceIn P).mpr ⟨p₀, hK₀, fun q hq => ?_⟩
      by_contra hne
      have hmem : p₀⁻¹ * q ∈ ({p : P | p ≠ 1 ∧ p • Γ = Γ} : Finset P) := by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h1 => hne (inv_mul_eq_one.mp h1).symm, stab q hq⟩
      rw [card_eq_zero.mp h] at hmem
      simp at hmem
    simp only [honce, ite_true]
    omega
  · omega

end Action

/-! ### The action of the vertex permutations on the pairs of vertices -/

section Slots

variable {V : Type*}

/-- The unordered pairs of distinct vertices, that is, the possible edges of a graph on `V`. -/
private abbrev Slot (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- Permutations of the vertices act on the pairs of distinct vertices. -/
private instance instMulActionPermSlot : MulAction (Equiv.Perm V) (Slot V) where
  smul π e := ⟨e.1.map π, fun h => e.2 ((Sym2.isDiag_map π.injective).mp h)⟩
  one_smul e := Subtype.ext (by
    change Sym2.map (⇑(1 : Equiv.Perm V)) e.1 = e.1
    rw [Equiv.Perm.coe_one, Sym2.map_id, id])
  mul_smul π ρ e := Subtype.ext (by
    change Sym2.map (⇑(π * ρ)) e.1 = Sym2.map π (Sym2.map ρ e.1)
    rw [Sym2.map_map, Equiv.Perm.coe_mul])

private lemma coe_smul_slot (π : Equiv.Perm V) (e : Slot V) :
    ((π • e : Slot V) : Sym2 V) = (e : Sym2 V).map π := rfl

variable [Fintype V] [DecidableEq V]

/-- A permutation moving `k` of the `n` vertices moves at least `k * (n - 2) / 2` pairs. -/
private lemma card_support_mul_le (π : Equiv.Perm V) :
    #π.support * (Fintype.card V - 2) ≤ 2 * #{e : Slot V | π • e ≠ e} := by
  rw [mul_comm 2]
  refine card_mul_le_card_mul (fun x (e : Slot V) => x ∈ (e : Sym2 V)) (fun x hx => ?_)
    fun e _ => ?_
  · have hx : π x ≠ x := Equiv.Perm.mem_support.mp hx
    have h1 : #((univ.erase x).erase (π x)) = Fintype.card V - 2 := by
      rw [card_erase_of_mem (by simp [hx]), card_erase_of_mem (mem_univ _), card_univ]
      omega
    rw [← h1]
    refine card_le_card_of_surjOn (fun e : Slot V =>
      if h : x ∈ (e : Sym2 V) then Sym2.Mem.other h else x) fun y hy => ?_
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hy
    obtain ⟨hyx, hyπ⟩ := hy
    refine ⟨⟨s(x, y), by simpa using Ne.symm hyx⟩, ?_, ?_⟩
    · simp only [mem_coe, mem_bipartiteAbove, mem_filter, mem_univ, true_and,
        Sym2.mem_mk_left, and_true, ne_eq, Subtype.ext_iff, coe_smul_slot, Sym2.map_mk]
      rw [Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hx h
      · exact hyπ h.symm
    · have hmem : x ∈ s(x, y) := Sym2.mem_mk_left x y
      simp only [hmem, dite_true]
      exact Sym2.congr_right.mp (Sym2.other_spec hmem)
  · calc _ ≤ #(e : Sym2 V).toFinset := card_le_card fun x hx => by
          simpa using ((mem_bipartiteBelow _).mp hx).2
      _ = 2 := Sym2.card_toFinset_of_not_isDiag _ e.2

/-- A bound for the permutations of the vertices, weighted by the number of points they move. -/
private lemma sum_pow_card_support_le {r : ℝ} (hr : 0 ≤ r) :
    ∑ π : Equiv.Perm V, r ^ #π.support ≤ (1 + Fintype.card V * r) ^ Fintype.card V := by
  let w (f : V → V) : ℝ := ∏ x, if f x = x then 1 else r
  have hw (π : Equiv.Perm V) : r ^ #π.support = w π := by
    simp only [w, prod_ite, prod_const_one, one_mul, prod_const]
    congr 2
  calc ∑ π : Equiv.Perm V, r ^ #π.support
      = ∑ f ∈ univ.map ⟨fun π : Equiv.Perm V => ⇑π, DFunLike.coe_injective⟩, w f := by
        simp [hw]
    _ ≤ ∑ f : V → V, w f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun f _ _ => prod_nonneg fun x _ => by split_ifs <;> simp [hr]
    _ = ∏ x : V, ∑ y : V, if y = x then 1 else r := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _x : V, (1 + Fintype.card V * r) := by
        gcongr with x
        calc _ ≤ ∑ y : V, ((if y = x then 1 else 0) + r) :=
              sum_le_sum fun y _ => by split_ifs <;> simp [hr]
          _ = _ := by simp [sum_add_distrib]
    _ = _ := by simp

/-- A bound for the pairs of a nontrivial permutation of `V` and a graph on `V` that it fixes. -/
private lemma card_fixedPairs_le {q : ℕ} (hq : 6 * q ≤ Fintype.card V - 2) :
    (#(fixedPairs (Equiv.Perm V) (Slot V)) : ℝ) ≤
      ((1 + Fintype.card V * (1 / 2) ^ q) ^ Fintype.card V - 1) * 2 ^ Fintype.card (Slot V) := by
  classical
  have h (π : Equiv.Perm V) : (#{Γ : Finset (Slot V) | π • Γ = Γ} : ℝ) ≤
      ((1 / 2 : ℝ) ^ q) ^ #π.support * 2 ^ Fintype.card (Slot V) := by
    obtain ⟨T, hT, hcard⟩ := exists_card_moved_le (E := Slot V) π
    have h1 : q * #π.support ≤ #T := by
      have := Nat.mul_le_mul_left #π.support hq
      have := card_support_mul_le π
      nlinarith
    have h2 : (#{Γ : Finset (Slot V) | π • Γ = Γ} : ℝ) * 2 ^ #T ≤ 2 ^ Fintype.card (Slot V) := by
      exact_mod_cast card_fixed_mul_le π hT
    have hmul : (2 : ℝ) ^ #T * (1 / 2) ^ #T = 1 := by rw [← mul_pow]; norm_num
    calc _ = (#{Γ : Finset (Slot V) | π • Γ = Γ} : ℝ) * 2 ^ #T * (1 / 2) ^ #T := by
          rw [mul_assoc, hmul, mul_one]
      _ ≤ 2 ^ Fintype.card (Slot V) * (1 / 2) ^ #T := by gcongr
      _ ≤ 2 ^ Fintype.card (Slot V) * (1 / 2) ^ (q * #π.support) := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      _ = _ := by rw [pow_mul]; ring
  have hcard : #(fixedPairs (Equiv.Perm V) (Slot V)) =
      ∑ π ∈ univ.erase (1 : Equiv.Perm V), #{Γ : Finset (Slot V) | π • Γ = Γ} := by
    simp only [fixedPairs, card_filter, Fintype.sum_prod_type]
    rw [← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm V))]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, sum_const_zero, zero_add]
    exact sum_congr rfl fun π hπ => by simp [ne_of_mem_erase hπ]
  have hsum := sum_pow_card_support_le (V := V) (r := (1 / 2) ^ q) (by positivity)
  rw [← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm V))] at hsum
  simp only [Equiv.Perm.support_one, card_empty, pow_zero] at hsum
  rw [hcard]
  push_cast
  calc _ ≤ ∑ π ∈ univ.erase (1 : Equiv.Perm V),
        ((1 / 2 : ℝ) ^ q) ^ #π.support * 2 ^ Fintype.card (Slot V) := sum_le_sum fun π _ => h π
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      linarith

open scoped Classical in
/-- The edges of a graph, as a set of pairs of distinct vertices. -/
private noncomputable def slots (H : SimpleGraph V) : Finset (Slot V) :=
  {e | (e : Sym2 V) ∈ H.edgeSet}

private lemma mem_slots {H : SimpleGraph V} {e : Slot V} :
    e ∈ slots H ↔ (e : Sym2 V) ∈ H.edgeSet := by simp [slots]

private lemma slots_subset_slots {G H : SimpleGraph V} : slots G ⊆ slots H ↔ G ≤ H := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  refine ⟨fun h e he => ?_, fun h e he => mem_slots.mpr (h (mem_slots.mp he))⟩
  exact mem_slots.mp (h (mem_slots (e := ⟨e, G.not_isDiag_of_mem_edgeSet he⟩).mpr he))

private lemma slots_map (π : Equiv.Perm V) (G : SimpleGraph V) :
    slots (G.map π) = π • slots G := by
  ext e
  rw [← inv_smul_mem_iff, mem_slots, mem_slots, coe_smul_slot]
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have := (SimpleGraph.Iso.map π G).map_adj_iff (v := π⁻¹ a) (w := π⁻¹ b)
    simpa using this

private lemma card_compl_slots (H : SimpleGraph V) [DecidableRel H.Adj] :
    #(slots H)ᶜ = #Hᶜ.edgeFinset := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b => simp [mem_slots, and_comm]

private lemma uniqueSubgraphCount_le (H : SimpleGraph V) :
    H.uniqueSubgraphCount ≤ #(uniqueIn (Equiv.Perm V) (slots H)) := by
  rw [SimpleGraph.uniqueSubgraphCount, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn slots (fun G hG => ?_) fun G _ G' _ h =>
    le_antisymm (slots_subset_slots.mp h.subset) (slots_subset_slots.mp h.superset)
  obtain ⟨hGH, huniq⟩ := hG
  refine (mem_uniqueIn _).mpr ⟨slots_subset_slots.mpr hGH, fun π hπ => ?_⟩
  rw [← slots_map] at hπ ⊢
  exact congrArg slots (huniq.unique ⟨slots_subset_slots.mp hπ, ⟨SimpleGraph.Iso.map π G⟩⟩
    ⟨hGH, ⟨SimpleGraph.Iso.refl⟩⟩)

/-! ### Graphs with a sparse complement -/

/-- A sparse graph on many vertices has two vertices with the same neighbours, or `p` vertices of
bounded degree, pairwise not adjacent, whose neighbourhoods form a sunflower. -/
private lemma exists_twins_or_petals (J : SimpleGraph V) [DecidableRel J.Adj] {K p : ℕ}
    (hJ : #J.edgeFinset ≤ K * Fintype.card V) (hp : 2 ≤ p)
    (hcard : 2 * (4 * K + 1) ^ 2 * ((4 * K).factorial * (p - 1) ^ (4 * K)) < Fintype.card V) :
    (∃ u v, u ≠ v ∧ J.neighborFinset u = J.neighborFinset v) ∨
    ∃ A Y : Finset V, #A = p ∧ (∀ u ∈ A, #(J.neighborFinset u) ≤ 4 * K) ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ J.Adj u v) ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → J.neighborFinset u ∩ J.neighborFinset v = Y := by
  set D := 4 * K with hD
  -- at least half of the vertices have degree at most `D`
  set L : Finset V := univ.filter fun v => J.degree v ≤ D with hL
  have hLcard : Fintype.card V ≤ 2 * #L := by
    have h1 : #Lᶜ * (D + 1) ≤ 2 * #J.edgeFinset := by
      rw [← J.sum_degrees_eq_twice_card_edges]
      calc #Lᶜ * (D + 1) ≤ ∑ v ∈ Lᶜ, J.degree v := by
            rw [← smul_eq_mul]
            refine card_nsmul_le_sum _ _ _ fun v hv => ?_
            simpa [hL] using hv
        _ ≤ ∑ v, J.degree v := sum_le_sum_of_subset (subset_univ _)
    have h2 := card_add_card_compl L
    nlinarith
  -- `I` is a largest independent set of such vertices
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (L.powerset.filter fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hI hmax
  obtain ⟨hIL, hind⟩ := hI
  have hLI : #L ≤ #I * (D + 1) := by
    have hcover : L ⊆ I.biUnion fun u => insert u (J.neighborFinset u) := by
      intro v hv
      by_contra hcon
      simp only [mem_biUnion, mem_insert, mem_neighborFinset, not_exists, not_and, not_or] at hcon
      have hvI : v ∉ I := fun h => (hcon v h).1 rfl
      have := hmax (insert v I) ⟨insert_subset hv hIL, by
        simp only [mem_insert, forall_eq_or_imp, SimpleGraph.irrefl, not_false_eq_true, true_and]
        exact ⟨fun u hu h => (hcon u hu).2 h.symm, fun u hu => ⟨(hcon u hu).2, hind u hu⟩⟩⟩
      rw [card_insert_of_notMem hvI] at this
      omega
    exact (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun u hu =>
      (card_insert_le _ _).trans (by simpa using (mem_filter.mp (hIL hu)).2))
  -- many vertices of `I` have the same degree `w`
  obtain ⟨w, hw, hcardw⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := I) (t := range (D + 1)) (f := fun u => J.degree u) (n := D.factorial * (p - 1) ^ D)
    (fun u hu => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (hIL hu)).2))
    (by rw [card_range]; nlinarith)
  set M := I.filter fun u => J.degree u = w with hM
  let N (u : V) : Finset V := J.neighborFinset u
  by_cases hinj : Set.InjOn N M
  · right
    have hwD : w ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hw)
    obtain ⟨S, hS, hScard, Y, hY⟩ :=
      MathlibExt.Combinatorics.SetFamily.SunflowerLemma.exists_isDeltaSystem w p
        (M.image N) (fun s hs => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
          exact (J.card_neighborFinset_eq_degree u).trans (mem_filter.mp hu).2) (by
          rw [card_image_of_injOn hinj]
          exact (Nat.mul_le_mul (Nat.factorial_le hwD)
            (Nat.pow_le_pow_right (by omega) hwD)).trans_lt hcardw)
    obtain ⟨A, hAM, rfl⟩ := subset_image_iff.mp hS
    have hinj := hinj.mono hAM
    refine ⟨A, Y, ?_, fun u hu => ?_, fun u hu v hv => ?_, fun u hu v hv huv => ?_⟩
    · rw [← hScard, card_image_of_injOn hinj]
    · rw [card_neighborFinset_eq_degree, (mem_filter.mp (hAM hu)).2]; exact hwD
    · exact hind u (mem_filter.mp (hAM hu)).1 v (mem_filter.mp (hAM hv)).1
    · exact hY _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv) fun h => huv (hinj hu hv h)
  · left
    simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨u, _, v, _, h, huv⟩ := hinj
    exact ⟨u, v, huv, h⟩

open scoped Classical in
/-- The pairs `{v, y}` with `y` adjacent to `u` but not to `v`, and the same with `u` and `v`
exchanged. -/
private noncomputable def swapSlots (J : SimpleGraph V) (u v : V) : Finset (Slot V) :=
  {e | (∃ y, J.Adj u y ∧ ¬ J.Adj v y ∧ (e : Sym2 V) = s(v, y)) ∨
    ∃ y, J.Adj v y ∧ ¬ J.Adj u y ∧ (e : Sym2 V) = s(u, y)}

private lemma mem_swapSlots {J : SimpleGraph V} {u v : V} {e : Slot V} :
    e ∈ swapSlots J u v ↔ (∃ y, J.Adj u y ∧ ¬ J.Adj v y ∧ (e : Sym2 V) = s(v, y)) ∨
      ∃ y, J.Adj v y ∧ ¬ J.Adj u y ∧ (e : Sym2 V) = s(u, y) := by simp [swapSlots]

/-- If `π • Γ` is the only translate of `Γ` inside `slots H`, then it meets `swapSlots Hᶜ u v`. -/
private lemma not_disjoint_swapSlots {H : SimpleGraph V} {Γ : Finset (Slot V)}
    {π : Equiv.Perm V} (hπ : π • Γ ⊆ slots H) (huniq : ∀ ρ : Equiv.Perm V, ρ • Γ ⊆ slots H → ρ = π)
    {u v : V} (huv : u ≠ v) : ¬ Disjoint (π • Γ) (swapSlots Hᶜ u v) := by
  have hne : ¬ (Equiv.swap u v * π) • Γ ⊆ slots H := fun h => by
    have := huniq _ h
    rw [mul_eq_right] at this
    exact huv (Equiv.swap_eq_one_iff.mp this)
  rw [mul_smul, smul_finset_subset_iff] at hne
  obtain ⟨e, he, hnot⟩ := not_subset.mp hne
  rw [mem_inv_smul_finset_iff, mem_slots, coe_smul_slot] at hnot
  have hH := mem_slots.mp (hπ he)
  rw [not_disjoint_iff]
  refine ⟨e, he, mem_swapSlots.mpr ?_⟩
  obtain ⟨e, hdiag⟩ := e
  have key : ∀ a b : V, H.Adj a b → ¬ H.Adj (Equiv.swap u v a) (Equiv.swap u v b) → a = u ∨ a = v →
      (∃ y, Hᶜ.Adj u y ∧ ¬ Hᶜ.Adj v y ∧ s(a, b) = s(v, y)) ∨
        ∃ y, Hᶜ.Adj v y ∧ ¬ Hᶜ.Adj u y ∧ s(a, b) = s(u, y) := by
    rintro a b hab hswap (rfl | rfl)
    · rw [Equiv.swap_apply_left] at hswap
      have hbv : b ≠ v := by
        rintro rfl; rw [Equiv.swap_apply_right] at hswap; exact hswap hab.symm
      rw [Equiv.swap_apply_of_ne_of_ne hab.ne' hbv] at hswap
      exact .inr ⟨b, (compl_adj _ _ _).mpr ⟨hbv.symm, hswap⟩,
        fun h => ((compl_adj _ _ _).mp h).2 hab, rfl⟩
    · rw [Equiv.swap_apply_right] at hswap
      have hbu : b ≠ u := by
        rintro rfl; rw [Equiv.swap_apply_left] at hswap; exact hswap hab.symm
      rw [Equiv.swap_apply_of_ne_of_ne hbu hab.ne'] at hswap
      exact .inl ⟨b, (compl_adj _ _ _).mpr ⟨hbu.symm, hswap⟩,
        fun h => ((compl_adj _ _ _).mp h).2 hab, rfl⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at hH
    rw [Sym2.map_mk, mem_edgeSet] at hnot
    by_cases ha : a = u ∨ a = v
    · exact key a b hH hnot ha
    by_cases hb : b = u ∨ b = v
    · simpa only [Sym2.eq_swap (a := a) (b := b)] using key b a hH.symm (fun h => hnot h.symm) hb
    · push Not at ha hb
      rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2] at hnot
      exact absurd hH hnot

private lemma card_swapSlots_le (J : SimpleGraph V) [DecidableRel J.Adj] {u v : V} {D : ℕ}
    (hu : #(J.neighborFinset u) ≤ D) (hv : #(J.neighborFinset v) ≤ D) :
    #(swapSlots J u v) ≤ 2 * D := by
  rw [← card_map (Function.Embedding.subtype _)]
  calc _ ≤ #((J.neighborFinset u).image (fun y => s(v, y)) ∪
        (J.neighborFinset v).image (fun y => s(u, y))) := by
        refine card_le_card fun e he => ?_
        obtain ⟨e, he', rfl⟩ := mem_map.mp he
        simp only [mem_union, mem_image, mem_neighborFinset]
        rcases mem_swapSlots.mp he' with ⟨y, h, _, hy⟩ | ⟨y, h, _, hy⟩
        · exact .inl ⟨y, h, hy.symm⟩
        · exact .inr ⟨y, h, hy.symm⟩
    _ ≤ #(J.neighborFinset u) + #(J.neighborFinset v) :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    _ ≤ 2 * D := by omega

/-- For pairwise non-adjacent vertices whose neighbourhoods form a sunflower, the sets `swapSlots`
of different pairs are disjoint. -/
private lemma pairwiseDisjoint_swapSlots (J : SimpleGraph V) [DecidableRel J.Adj]
    {A₁ A₂ Y : Finset V} (hA : Disjoint A₁ A₂)
    (hind : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ A₁ ∪ A₂, ¬ J.Adj u v)
    (hY : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ A₁ ∪ A₂, u ≠ v → J.neighborFinset u ∩ J.neighborFinset v = Y) :
    ((A₁ ×ˢ A₂ : Finset (V × V)) : Set (V × V)).PairwiseDisjoint
      fun x => swapSlots J x.1 x.2 := by
  have petal {u v u' y : V} (hu : u ∈ A₁ ∪ A₂) (hv : v ∈ A₁ ∪ A₂) (hu' : u' ∈ A₁ ∪ A₂)
      (huv : u ≠ v) (h : J.Adj u y) (h' : J.Adj u' y) (hn : ¬ J.Adj v y) : u = u' := by
    by_contra hne
    have h1 : y ∈ Y := by rw [← hY u hu u' hu' hne]; simp [h, h']
    rw [← hY u hu v hv huv] at h1
    simp [hn] at h1
  have centre {u v v' y y' : V} (hu : u ∈ A₁ ∪ A₂) (hv' : v' ∈ A₁ ∪ A₂) (h : J.Adj u y)
      (he : s(v, y) = s(v', y')) : v = v' ∧ y = y' := by
    rcases Sym2.eq_iff.mp he with h1 | ⟨_, rfl⟩
    · exact h1
    · exact absurd h (hind u hu y hv')
  rintro ⟨u, v⟩ hx ⟨u', v'⟩ hx' hne
  simp only [coe_product, Set.mem_prod, mem_coe] at hx hx'
  obtain ⟨hu, hv⟩ := hx
  obtain ⟨hu', hv'⟩ := hx'
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hA hu (h ▸ hv)
  have mu := mem_union_left A₂ hu
  have mu' := mem_union_left A₂ hu'
  have mv := mem_union_right A₁ hv
  have mv' := mem_union_right A₁ hv'
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  rcases mem_swapSlots.mp he with ⟨y, h, hn, hy⟩ | ⟨y, h, hn, hy⟩ <;>
    rcases mem_swapSlots.mp he' with ⟨y', h', hn', hy'⟩ | ⟨y', h', hn', hy'⟩ <;>
    rw [hy] at hy'
  · obtain ⟨rfl, rfl⟩ := centre mu mv' h hy'
    exact hne (by rw [petal mu mv mu' huv h h' hn])
  · obtain ⟨rfl, rfl⟩ := centre mu mu' h hy'
    exact Finset.disjoint_left.mp hA hu' hv
  · obtain ⟨rfl, rfl⟩ := centre mv mv' h hy'
    exact Finset.disjoint_left.mp hA hu hv'
  · obtain ⟨rfl, rfl⟩ := centre mv mu' h hy'
    exact hne (by rw [petal mv mu mv' huv.symm h h' hn])

/-- If `Hᶜ` is sparse, then `onceIn (Equiv.Perm V) (slots H)` is small. -/
private lemma card_onceIn_slots_le (H : SimpleGraph V) [DecidableRel H.Adj] {K l : ℕ}
    (hH : #Hᶜ.edgeFinset ≤ K * Fintype.card V) (hl : 1 ≤ l)
    (hcard : 2 * (4 * K + 1) ^ 2 * ((4 * K).factorial * (2 * l - 1) ^ (4 * K)) <
      Fintype.card V) :
    (#(onceIn (Equiv.Perm V) (slots H)) : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * l * (4 * K + 1)) *
      ((1 - (1 / 2 : ℝ) ^ (2 * (4 * K))) ^ (l * l) * 2 ^ Fintype.card (Slot V)) := by
  classical
  have hρ : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 * (4 * K)) :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  rcases exists_twins_or_petals Hᶜ hH (p := 2 * l) (by omega) hcard with
    ⟨u, v, huv, htwin⟩ | ⟨A, Y, hAcard, hdeg, hind, hY⟩
  · -- vertices with the same neighbours can always be exchanged
    have h0 : onceIn (Equiv.Perm V) (slots H) = ∅ := by
      refine eq_empty_of_forall_notMem fun Γ hΓ => ?_
      obtain ⟨π, hπ, huniq⟩ := (mem_onceIn _).mp hΓ
      refine not_disjoint_swapSlots hπ huniq huv (Finset.disjoint_left.mpr fun e _ he => ?_)
      have h (y : V) : Hᶜ.Adj u y ↔ Hᶜ.Adj v y := by
        rw [← mem_neighborFinset, htwin, mem_neighborFinset]
      rcases mem_swapSlots.mp he with ⟨y, h1, h2, _⟩ | ⟨y, h1, h2, _⟩
      · exact h2 ((h y).mp h1)
      · exact h2 ((h y).mpr h1)
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨A₁, hA₁, hcard₁⟩ := exists_subset_card_eq (s := A) (n := l) (by omega)
  set A₂ := A \ A₁ with hA₂
  have hcard₂ : #A₂ = l := by rw [hA₂, card_sdiff_of_subset hA₁]; omega
  have hunion : A₁ ∪ A₂ = A := union_sdiff_of_subset hA₁
  have hdisj : Disjoint A₁ A₂ := disjoint_sdiff
  -- `bad θ` consists of the sets meeting the image under `θ` of every `swapSlots`
  let B (x : V × V) : Finset (Slot V) := swapSlots Hᶜ x.1 x.2
  let bad (θ : Equiv.Perm V) : Finset (Finset (Slot V)) := meetAll (A₁ ×ˢ A₂) fun x => θ • B x
  have hbad (θ : Equiv.Perm V) : (#(bad θ) : ℝ) ≤
      (1 - (1 / 2 : ℝ) ^ (2 * (4 * K))) ^ (l * l) * 2 ^ Fintype.card (Slot V) := by
    have := card_meetAll_le (A₁ ×ˢ A₂) (fun x => θ • B x) (2 * (4 * K)) (fun x hx => ?_)
      fun x hx y hy hxy => ?_
    · simpa only [card_product, hcard₁, hcard₂] using this
    · obtain ⟨h1, h2⟩ := mem_product.mp hx
      rw [card_smul_finset]
      exact card_swapSlots_le _ (hdeg _ (hunion ▸ mem_union_left _ h1))
        (hdeg _ (hunion ▸ mem_union_right _ h2))
    · exact (disjoint_image (MulAction.injective θ)).mpr
        (pairwiseDisjoint_swapSlots Hᶜ hdisj (hunion.symm ▸ hind) (hunion.symm ▸ hY) hx hy hxy)
  -- `bad θ` depends only on `θ` on the set `W` of the vertices in `A` and their neighbours
  let W : Finset V := A.biUnion fun u => insert u (Hᶜ.neighborFinset u)
  have hW : #W ≤ 2 * l * (4 * K + 1) := by
    rw [← hAcard]
    exact card_biUnion_le_card_mul _ _ _ fun u hu => (card_insert_le _ _).trans
      (Nat.add_le_add_right (hdeg u hu) 1)
  have hself {u : V} (hu : u ∈ A) : u ∈ W := mem_biUnion.mpr ⟨u, hu, mem_insert_self _ _⟩
  have hnbr {u y : V} (hu : u ∈ A) (h : Hᶜ.Adj u y) : y ∈ W :=
    mem_biUnion.mpr ⟨u, hu, mem_insert_of_mem (by simpa using h)⟩
  have hfac : Function.FactorsThrough bad fun θ : Equiv.Perm V => fun w : W => θ w := by
    intro θ θ' h
    have h (w : V) (hw : w ∈ W) : θ w = θ' w := congrFun h ⟨w, hw⟩
    have hB : ∀ x ∈ A₁ ×ˢ A₂, θ • B x = θ' • B x := fun x hx => by
      have h1 : x.1 ∈ A := hA₁ (mem_product.mp hx).1
      have h2 : x.2 ∈ A := (mem_sdiff.mp (mem_product.mp hx).2).1
      refine image_congr fun e he => Subtype.ext ?_
      change (e : Sym2 V).map θ = (e : Sym2 V).map θ'
      rcases mem_swapSlots.mp he with ⟨y, hy, _, he⟩ | ⟨y, hy, _, he⟩
      · rw [he, Sym2.map_mk, Sym2.map_mk, h _ (hself h2), h _ (hnbr h1 hy)]
      · rw [he, Sym2.map_mk, Sym2.map_mk, h _ (hself h1), h _ (hnbr h2 hy)]
    ext Γ
    simp only [bad, mem_meetAll]
    exact forall₂_congr fun x hx => by rw [hB x hx]
  have hcover : onceIn (Equiv.Perm V) (slots H) ⊆ (univ.image bad).biUnion id := by
    intro Γ hΓ
    obtain ⟨π, hπ, huniq⟩ := (mem_onceIn _).mp hΓ
    refine mem_biUnion.mpr ⟨bad π⁻¹, mem_image_of_mem _ (mem_univ _), ?_⟩
    refine mem_meetAll.mpr fun x hx h => ?_
    have hne : x.1 ≠ x.2 := fun h => Finset.disjoint_left.mp hdisj (mem_product.mp hx).1
      (h ▸ (mem_product.mp hx).2)
    refine not_disjoint_swapSlots hπ huniq hne ?_
    have := (disjoint_image (MulAction.injective π)).mpr h
    change Disjoint (π • Γ) (π • π⁻¹ • B x) at this
    rwa [smul_inv_smul] at this
  have himage : #(univ.image bad) ≤ Fintype.card V ^ #W := by
    calc #(univ.image bad)
        ≤ #((univ : Finset (W → V)).image
            (Function.extend (fun θ : Equiv.Perm V => fun w : W => θ w) bad fun _ => ∅)) := by
          refine card_le_card (image_subset_iff.mpr fun θ _ => mem_image.mpr ⟨_, mem_univ _,
            hfac.extend_apply _ θ⟩)
      _ ≤ Fintype.card (W → V) := card_image_le
      _ = _ := by simp
  have hVpos : 0 < Fintype.card V := by omega
  calc (#(onceIn (Equiv.Perm V) (slots H)) : ℝ)
      ≤ #((univ.image bad).biUnion id) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ S ∈ univ.image bad, (#S : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ #(univ.image bad) • ((1 - (1 / 2 : ℝ) ^ (2 * (4 * K))) ^ (l * l) *
          2 ^ Fintype.card (Slot V)) := sum_le_card_nsmul _ _ _ fun S hS => by
        obtain ⟨θ, _, rfl⟩ := mem_image.mp hS
        exact hbad θ
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast himage.trans (Nat.pow_le_pow_right hVpos hW)

end Slots

/-! ### Large numbers of vertices -/

private lemma eventually_symmetric_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (1 + n * (1 / 2 : ℝ) ^ ((n - 2) / 6)) ^ n - 1 ≤ ε := by
  have h1 : Tendsto (fun q : ℕ => 169 * ((q : ℝ) ^ 2 * (1 / 2) ^ q)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (r := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])).const_mul 169
  have h2 : Tendsto (fun n : ℕ => (n - 2) / 6) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by norm_num)).comp (tendsto_sub_atTop_nat 2)
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * (n * (1 / 2) ^ ((n - 2) / 6))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ (h1.comp h2)
    filter_upwards [h2.eventually_ge_atTop 1] with n hq
    have hn : (n : ℝ) ≤ 13 * ((n - 2) / 6 : ℕ) := by
      exact_mod_cast (by omega : n ≤ 13 * ((n - 2) / 6))
    calc (n : ℝ) * (n * (1 / 2) ^ ((n - 2) / 6))
        ≤ 13 * ((n - 2) / 6 : ℕ) * (13 * ((n - 2) / 6 : ℕ) * (1 / 2) ^ ((n - 2) / 6)) := by gcongr
      _ = _ := by simp only [Function.comp]; ring
  have h4 := Real.tendsto_one_add_pow_exp_of_tendsto h3
  rw [Real.exp_zero] at h4
  filter_upwards [h4.eventually_le_const (by linarith : (1 : ℝ) < 1 + ε)] with n hn
  linarith

private lemma eventually_sparse_le (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ l, 1 ≤ l ∧
    2 * (D + 1) ^ 2 * (D.factorial * (2 * l - 1) ^ D) < n ∧
      (n : ℝ) ^ (2 * l * (D + 1)) * (1 - (1 / 2 : ℝ) ^ (2 * D)) ^ (l * l) ≤ ε := by
  set ρ : ℝ := 1 - (1 / 2 : ℝ) ^ (2 * D) with hρ
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hρ1 : ρ < 1 := sub_lt_self _ (by positivity)
  -- take `l = L ^ 2`, where `L` is the binary logarithm of `n`, rounded down
  have h1 : Tendsto (fun L : ℕ => (2 * (D + 1) ^ 2 * (D.factorial * 2 ^ D) : ℝ) *
      ((L : ℝ) ^ (2 * D) * (1 / 2) ^ L)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * D)
      (r := (1 / 2 : ℝ)) (by norm_num [abs_of_pos])).const_mul _
  have h2 : Tendsto (fun L : ℕ => (2 : ℝ) ^ (4 * (D + 1)) * ρ ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul _
  have h3 : Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (2 ^ b)).mono fun n hn =>
      Nat.le_log_of_pow_le (by norm_num) hn
  filter_upwards [hlog.eventually (h1.eventually_lt_const one_pos),
    hlog.eventually (h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog.eventually (h3.eventually_le_const hε), hlog.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h1 h2 h3 hL hn
  set L := Nat.log 2 n with hLdef
  have hlow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhigh : n ≤ 2 ^ (2 * L) :=
    (Nat.lt_pow_succ_log_self (by norm_num) n).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨L ^ 2, Nat.one_le_pow _ _ hL, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hlow
    have h4 : (2 * (D + 1) ^ 2 * (D.factorial * 2 ^ D) : ℝ) * (L : ℝ) ^ (2 * D) < 2 ^ L := by
      have hmul : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
      calc _ = (2 * (D + 1) ^ 2 * (D.factorial * 2 ^ D) : ℝ) *
          ((L : ℝ) ^ (2 * D) * (1 / 2) ^ L) * 2 ^ L := by
            rw [mul_assoc _ _ ((2 : ℝ) ^ L), mul_assoc _ _ ((2 : ℝ) ^ L), hmul, mul_one]
        _ < 1 * 2 ^ L := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = _ := one_mul _
    have h5 : 2 * (D + 1) ^ 2 * (D.factorial * 2 ^ D) * L ^ (2 * D) < 2 ^ L := by exact_mod_cast h4
    refine lt_of_le_of_lt ?_ h5
    calc 2 * (D + 1) ^ 2 * (D.factorial * (2 * L ^ 2 - 1) ^ D)
        ≤ 2 * (D + 1) ^ 2 * (D.factorial * (2 * L ^ 2) ^ D) := by gcongr; omega
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  · calc (n : ℝ) ^ (2 * L ^ 2 * (D + 1)) * ρ ^ (L ^ 2 * L ^ 2)
        ≤ ((2 : ℝ) ^ (2 * L)) ^ (2 * L ^ 2 * (D + 1)) * ρ ^ (L ^ 2 * L ^ 2) := by
          gcongr
          exact_mod_cast hhigh
      _ = ((2 : ℝ) ^ (4 * (D + 1)) * ρ ^ L) ^ (L ^ 3) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
      _ ≤ (1 / 2) ^ (L ^ 3) := by gcongr
      _ ≤ (1 / 2) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_self_pow (by norm_num) L)
      _ ≤ ε := h3

/-- For large `n`, every graph on `n` vertices has at most `3 * ε * 2 ^ (n.choose 2) / n!` unique
subgraphs. -/
private theorem eventually_uniqueSubgraphCount_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n),
      (n.factorial : ℝ) * uniqueSubgraphCount H ≤ 3 * ε * 2 ^ n.choose 2 := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / ε)
  filter_upwards [eventually_symmetric_le hε, eventually_sparse_le (4 * K) hε,
    eventually_gt_atTop 0] with n hsym hsparse hn H
  have hslot : Fintype.card (Slot (Fin n)) = n.choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have honce : (#(onceIn (Equiv.Perm (Fin n)) (slots H)) : ℝ) ≤ ε * 2 ^ n.choose 2 := by
    rcases le_or_gt #Hᶜ.edgeFinset (K * n) with hle | hlt
    · obtain ⟨l, hl, hcard, hbound⟩ := hsparse
      have := card_onceIn_slots_le H (K := K) (l := l) (by simpa using hle) hl
        (by simpa using hcard)
      rw [hslot, Fintype.card_fin, ← mul_assoc] at this
      exact this.trans (by gcongr)
    · have h1 := card_compl_mul_card_onceIn_le (Equiv.Perm (Fin n)) (slots H)
      rw [card_compl_slots, hslot] at h1
      have hsqrt : √(n.choose 2 : ℝ) ≤ n := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
        exact_mod_cast Nat.choose_le_pow n 2
      have hKn : (K * n : ℝ) ≤ #Hᶜ.edgeFinset := by exact_mod_cast hlt.le
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hKε : 1 ≤ ε * K := by rw [div_le_iff₀ hε] at hK; linarith
      have h2 : (K * n : ℝ) * #(onceIn (Equiv.Perm (Fin n)) (slots H)) ≤ n * 2 ^ n.choose 2 :=
        (mul_le_mul_of_nonneg_right hKn (Nat.cast_nonneg _)).trans (h1.trans (by gcongr))
      have h3 : (K : ℝ) * #(onceIn (Equiv.Perm (Fin n)) (slots H)) ≤ 2 ^ n.choose 2 :=
        le_of_mul_le_mul_left (by linarith) hn0
      calc (#(onceIn (Equiv.Perm (Fin n)) (slots H)) : ℝ)
          ≤ ε * K * #(onceIn (Equiv.Perm (Fin n)) (slots H)) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hKε
        _ ≤ ε * 2 ^ n.choose 2 := by rw [mul_assoc]; gcongr
  have hfix := card_fixedPairs_le (V := Fin n) (q := (n - 2) / 6) (by
    rw [Fintype.card_fin]; omega)
  rw [hslot, Fintype.card_fin] at hfix
  have hfix := hfix.trans (mul_le_mul_of_nonneg_right hsym (by positivity))
  have hcount := card_mul_card_uniqueIn_le (Equiv.Perm (Fin n)) (slots H)
  rw [Fintype.card_perm, Fintype.card_fin] at hcount
  have hcount : (n.factorial : ℝ) * uniqueSubgraphCount H ≤
      #(onceIn (Equiv.Perm (Fin n)) (slots H)) +
        2 * #(fixedPairs (Equiv.Perm (Fin n)) (Slot (Fin n))) := by
    exact_mod_cast (Nat.mul_le_mul_left _ (uniqueSubgraphCount_le H)).trans hcount
  linarith

/-- **Erdős Problem 426 is false (Bradač–Christoph).** For a graph $H$ on a finite vertex set, let
$u(H)$ be the number of spanning subgraphs of $H$ that are isomorphic to no other spanning
subgraph of $H$ (its unique subgraphs). There is no real constant $c > 0$ such that for infinitely
many $n$ some graph $H$ on $n$ vertices has $u(H) \ge c \cdot 2^{\binom{n}{2}} / n!$.

Source:
Bradač and Christoph [BrCh24] (f(n) = o(2^C(n,2)/n!)), per erdosproblems.com/426,
https://www.erdosproblems.com/426. Moved from `OpenConjectures/GraphTheory/ErdosProblem426`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  rintro ⟨c, hc, hfreq⟩
  refine hfreq ?_
  filter_upwards [eventually_uniqueSubgraphCount_le (show 0 < c / 6 by positivity)]
    with n hn ⟨H, hH⟩
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 := mul_le_mul_of_nonneg_left hH hfac.le
  have h2 : (n.factorial : ℝ) * (c * (2 ^ n.choose 2 / n.factorial)) = c * 2 ^ n.choose 2 := by
    field_simp
  have h3 : 0 < c * (2 : ℝ) ^ n.choose 2 := by positivity
  linarith [hn H]

end MathlibExt.GraphTheory.ErdosProblem426Wanted
