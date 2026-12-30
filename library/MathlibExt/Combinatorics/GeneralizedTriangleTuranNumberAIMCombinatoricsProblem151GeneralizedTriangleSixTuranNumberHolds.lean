/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.SetFamily.UniformHypergraph
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.Design
import Mathlib

/-!
# The Turán number of the generalized triangle of rank six

For `r = 6` the generalized triangle `𝒯₆` (the book `B_{6,2}`) consists of three edges
`D₁, D₂, D₃` with `|D₁ ∩ D₂| = 5`, `D₁ △ D₂ ⊆ D₃` and `D₃` disjoint from `D₁ ∩ D₂`. This module
proves that for all large `n` its Turán number is the largest size of an `n`-vertex blow-up of a
Steiner system `S(5, 6, 12)`.

After a cleaning step removes low-codegree pairs to pass from `𝒯₆`-freeness to the stronger
condition `SigmaFree`, the proof bounds the weight over all probability weightings of the vertices,
shows that a nearly maximal `SigmaFree` family is close to a blow-up of a Steiner system, compares
it with a nearby blow-up, and removes vertices of small degree one at a time.
The Steiner system is given by an explicit list of blocks.

## Main results

* `generalizedTriangleSixTuranNumber_holds` (in namespace
  `MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted`): the
  Norin–Yepremyan theorem for `𝒯₆`.

Source: proof derived here for the rank-six case of AimPL Problem 2.1
(S. Norin and L. Yepremyan, "Turán number of generalized triangles", J. Combin. Theory Ser. A
146 (2017), 312–343, arXiv:1501.01913, Theorem 1.1 (not read; unverified); AimPL: Hypergraph
Turán problem, Problem 2.1 (Frankl–Füredi), UnsolvedMath record UM-20001026
`AIM-COMBINATORICS-0151`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified)).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

/-- **Turán number of $\mathcal{T}_6$ via blow-ups of $S(5, 6, 12)$.** There exist a Steiner system
$D$ of type $S(5, 6, 12)$ on $\{0, \dots, 11\}$ and an $n_0 \in \mathbb{N}$ such that for every
$n \ge n_0$, the Turán number $\mathrm{ex}(n, \mathcal{T}_6)$ of the generalized triangle
$\mathcal{T}_6$ (the book $B_{6,2}$) equals the largest number of edges of a $6$-uniform blow-up
of $D$ along a map $\{0, \dots, n-1\} \to \{0, \dots, 11\}$.

Source: AimPL Problem 2.1 (Hypergraph Turán problem), case `k = 6`. -/
def generalizedTriangleSixTuranNumber : Prop :=
  ∃ D : Finset (Finset (Fin 12)), IsSteinerSystem 5 6 12 D ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, generalizedTriangleTuranNumber 6 n = maxBlowUpSize D 6 n

section Proof

open Finset

section Weights

variable {V : Type*}

/-- Weight of a set family: the sum over its members of the product of the vertex weights. -/
private def wt (w : V → ℝ) (F : Finset (Finset V)) : ℝ := ∑ e ∈ F, ∏ v ∈ e, w v

/-- Weight of the vertices that extend `T` to a member of `F`. -/
private def extWt [Fintype V] [DecidableEq V] (w : V → ℝ) (F : Finset (Finset V))
    (T : Finset V) : ℝ :=
  ∑ u with u ∉ T ∧ insert u T ∈ F, w u

private lemma wt_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (F : Finset (Finset V)) : 0 ≤ wt w F :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

private lemma wt_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {F G : Finset (Finset V)} (h : F ⊆ G) :
    wt w F ≤ wt w G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => prod_nonneg fun _ _ => hw _

private lemma wt_congr {w w' : V → ℝ} {F : Finset (Finset V)} (h : ∀ e ∈ F, ∀ v ∈ e, w v = w' v) :
    wt w F = wt w' F :=
  sum_congr rfl fun e he => prod_congr rfl fun v hv => h e he v hv

private lemma wt_filter_add (w : V → ℝ) (F : Finset (Finset V)) (p : Finset V → Prop)
    [DecidablePred p] : wt w (F.filter p) + wt w (F.filter fun e => ¬ p e) = wt w F :=
  sum_filter_add_sum_filter_not _ _ _

variable [DecidableEq V]

private lemma wt_sdiff_add_inter (w : V → ℝ) (F G : Finset (Finset V)) :
    wt w (F \ G) + wt w (F ∩ G) = wt w F := by
  unfold wt
  rw [add_comm]
  exact sum_inter_add_sum_sdiff F G _

private lemma wt_union_le {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (F G : Finset (Finset V)) :
    wt w (F ∪ G) ≤ wt w F + wt w G := by
  unfold wt
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (wt_nonneg hw _)

private lemma mul_wt_member (w : V → ℝ) (F : Finset (Finset V)) (a : V) :
    w a * wt w (F.memberSubfamily a) = ∑ e ∈ F with a ∈ e, ∏ v ∈ e, w v := by
  unfold wt memberSubfamily
  rw [sum_image, mul_sum]
  · refine sum_congr rfl fun e he => ?_
    exact mul_prod_erase e w (mem_filter.1 he).2
  · intro x hx y hy hxy
    have hx' := (mem_filter.1 (mem_coe.1 hx)).2
    have hy' := (mem_filter.1 (mem_coe.1 hy)).2
    rw [← insert_erase hx', ← insert_erase hy']
    exact congrArg (insert a) hxy

private lemma wt_split (w : V → ℝ) (F : Finset (Finset V)) (a : V) :
    wt w F = w a * wt w (F.memberSubfamily a) + wt w (F.nonMemberSubfamily a) := by
  rw [mul_wt_member]
  unfold wt nonMemberSubfamily
  exact (sum_filter_add_sum_filter_not _ _ _).symm

private lemma member_card {F : Finset (Finset V)} {k : ℕ} (hF : ∀ e ∈ F, e.card = k + 1) (a : V) :
    ∀ e ∈ F.memberSubfamily a, e.card = k := by
  intro e he
  rw [mem_memberSubfamily] at he
  have := hF _ he.1
  rw [card_insert_of_notMem he.2] at this
  omega

variable [Fintype V]

private lemma sum_mul_wt_member (w : V → ℝ) {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ e ∈ F, e.card = k) : ∑ a, w a * wt w (F.memberSubfamily a) = k * wt w F := by
  simp_rw [mul_wt_member, sum_filter]
  rw [sum_comm]
  unfold wt
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hF e he, filter_univ_mem]

private lemma sum_wt_extWt (w : V → ℝ) {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ e ∈ F, e.card = k + 1) :
    ∑ T ∈ univ.powersetCard k, (∏ v ∈ T, w v) * extWt w F T = (k + 1) * wt w F := by
  have h1 := sum_mul_wt_member w hF
  push_cast at h1
  rw [← h1]
  unfold extWt
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  unfold wt
  rw [mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun T _ => mul_comm _ _
  ext T
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_memberSubfamily]
  constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩
    exact ⟨member_card hF a T (mem_memberSubfamily.2 ⟨h3, h2⟩), h2, h3⟩

omit [DecidableEq V] in
private lemma wt_le_one {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v, w v = 1) (k : ℕ) :
    ∀ F : Finset (Finset V), (∀ e ∈ F, e.card = k) → wt w F ≤ 1 := by
  classical
  induction k with
  | zero =>
    intro F hF
    have : F ⊆ {∅} := fun e he => mem_singleton.2 (card_eq_zero.1 (hF e he))
    refine (wt_mono hw this).trans ?_
    simp [wt]
  | succ k ih =>
    intro F hF
    have h2 := sum_mul_wt_member w hF
    have h3 : ∑ a, w a * wt w (F.memberSubfamily a) ≤ ∑ a, w a * 1 :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _ (member_card hF a)) (hw a)
    simp only [mul_one, h1] at h3
    push_cast at h2
    have h4 := wt_nonneg hw F
    have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

end Weights

section BlowUps

variable {n m : ℕ}

private lemma mem_blowUp {D : Finset (Finset (Fin m))} {r : ℕ} {φ : Fin n → Fin m}
    {e : Finset (Fin n)} :
    e ∈ blowUp D r φ ↔ e.card = r ∧ (e.image φ).card = r ∧ e.image φ ∈ D := by
  simp [blowUp, mem_powersetCard]

private lemma member_blowUp (D : Finset (Finset (Fin m))) (r : ℕ) (φ : Fin n → Fin m) (a : Fin n) :
    (blowUp D (r + 1) φ).memberSubfamily a = blowUp (D.memberSubfamily (φ a)) r φ := by
  ext T
  rw [mem_memberSubfamily, mem_blowUp, mem_blowUp, mem_memberSubfamily, image_insert]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ha⟩
    rw [card_insert_of_notMem ha] at h1
    have hT : (T.image φ).card ≤ T.card := card_image_le
    have h4 : φ a ∉ T.image φ := by
      intro h
      rw [insert_eq_of_mem h] at h2
      omega
    rw [card_insert_of_notMem h4] at h2
    exact ⟨by omega, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have ha : a ∉ T := fun h => h4 (mem_image_of_mem φ h)
    refine ⟨⟨?_, ?_, h3⟩, ha⟩
    · rw [card_insert_of_notMem ha, h1]
    · rw [card_insert_of_notMem h4, h2]

/-- Total weight of the part of `φ` with label `i`. -/
private def partWt (w : Fin n → ℝ) (φ : Fin n → Fin m) (i : Fin m) : ℝ := ∑ v with φ v = i, w v

private lemma sum_partWt_mul (w : Fin n → ℝ) (φ : Fin n → Fin m) (g : Fin m → ℝ) :
    ∑ i, partWt w φ i * g i = ∑ v, w v * g (φ v) := by
  rw [← sum_fiberwise univ φ]
  refine sum_congr rfl fun i _ => ?_
  unfold partWt
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.1 hv).2]

private lemma sum_partWt (w : Fin n → ℝ) (φ : Fin n → Fin m) : ∑ i, partWt w φ i = ∑ v, w v := by
  simpa using sum_partWt_mul w φ fun _ => 1

private lemma partWt_nonneg {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) (φ : Fin n → Fin m) (i : Fin m) :
    0 ≤ partWt w φ i := sum_nonneg fun _ _ => hw _

private lemma wt_blowUp (w : Fin n → ℝ) (φ : Fin n → Fin m) (r : ℕ) :
    ∀ D : Finset (Finset (Fin m)), (∀ B ∈ D, B.card = r) →
      wt w (blowUp D r φ) = wt (partWt w φ) D := by
  induction r with
  | zero =>
    intro D hD
    have h : D ⊆ {∅} := fun e he => mem_singleton.2 (card_eq_zero.1 (hD e he))
    rcases subset_singleton_iff.1 h with rfl | rfl
    · simp [wt, blowUp]
    · have : blowUp ({∅} : Finset (Finset (Fin m))) 0 φ = {∅} := by
        ext e
        rw [mem_blowUp]
        constructor
        · rintro ⟨h1, -⟩
          simpa using h1
        · intro h1
          rw [mem_singleton.1 h1]
          simp
      rw [this]
      simp [wt]
  | succ r ih =>
    intro D hD
    have h1 := sum_mul_wt_member w (F := blowUp D (r + 1) φ) (k := r + 1)
      fun e he => (mem_blowUp.1 he).1
    have h2 := sum_mul_wt_member (partWt w φ) hD
    have h3 : ∑ a, w a * wt w ((blowUp D (r + 1) φ).memberSubfamily a) =
        ∑ i, partWt w φ i * wt (partWt w φ) (D.memberSubfamily i) := by
      rw [sum_partWt_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [member_blowUp, ih _ (member_card hD _)]
    have h4 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h4 (h1.symm.trans (h3.trans h2))

end BlowUps

section Counting

variable {α : Type*} [DecidableEq α]

private lemma card_filter_superset {A X : Finset α} (hAX : A ⊆ X) {k : ℕ} (hk : A.card ≤ k) :
    ((X.powersetCard k).filter (A ⊆ ·)).card = (X.card - A.card).choose (k - A.card) := by
  rw [← card_sdiff_of_subset hAX, ← card_powersetCard]
  refine card_nbij' (· \ A) (· ∪ A) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hT)
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    refine mem_coe.2 (mem_powersetCard.2 ⟨sdiff_subset_sdiff h3 subset_rfl, ?_⟩)
    rw [card_sdiff_of_subset h2, h4]
  · intro T hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (mem_coe.1 hT)
    have h5 : Disjoint T A := disjoint_of_subset_left h3 sdiff_disjoint
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset (h3.trans sdiff_subset) hAX,
      ?_⟩, subset_union_right⟩)
    rw [card_union_of_disjoint h5, h4]
    omega
  · intro T hT
    exact sdiff_union_of_subset (mem_filter.1 (mem_coe.1 hT)).2
  · intro T hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (mem_coe.1 hT)
    have h5 : Disjoint T A := disjoint_of_subset_left h3 sdiff_disjoint
    exact union_sdiff_cancel_right h5

/-- Double counting of the pairs `T ⊆ B` with `A ⊆ T` in a family where each such `5`-set `T`
lies in exactly one block. -/
private lemma count_superset {P : Finset (Finset α)} {s A : Finset α}
    (hP : ∀ B ∈ P, B ⊆ s ∧ B.card = 6) (hAs : A ⊆ s) (hA : A.card ≤ 5)
    (hex : ∀ T ⊆ s, T.card = 5 → A ⊆ T → ∃! B, B ∈ P ∧ T ⊆ B) :
    (6 - A.card) * (P.filter (A ⊆ ·)).card = (s.card - A.card).choose (5 - A.card) := by
  have h := card_mul_eq_card_mul (s := (s.powersetCard 5).filter (A ⊆ ·))
    (t := P.filter (A ⊆ ·)) (fun T B => T ⊆ B) (m := 1) (n := 6 - A.card) ?_ ?_
  · rw [mul_one, card_filter_superset hAs hA] at h
    rw [h, mul_comm]
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    obtain ⟨B, ⟨hB1, hB2⟩, hB3⟩ := hex T h3 h4 h2
    refine card_eq_one.2 ⟨B, ?_⟩
    ext B'
    simp only [bipartiteAbove, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨h5, -⟩, h6⟩
      exact hB3 B' ⟨h5, h6⟩
    · rintro rfl
      exact ⟨⟨hB1, h2.trans hB2⟩, hB2⟩
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_filter.1 hB
    have h3 : bipartiteBelow (fun T B => T ⊆ B) ((s.powersetCard 5).filter (A ⊆ ·)) B =
        (B.powersetCard 5).filter (A ⊆ ·) := by
      ext T
      simp only [bipartiteBelow, mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨-, h5⟩, h6⟩, h7⟩
        exact ⟨⟨h7, h5⟩, h6⟩
      · rintro ⟨⟨h7, h5⟩, h6⟩
        exact ⟨⟨⟨h7.trans (hP B h1).1, h5⟩, h6⟩, h7⟩
    rw [h3, card_filter_superset h2 hA, (hP B h1).2]
    obtain ⟨j, hj⟩ : ∃ j, 5 - A.card = j := ⟨_, rfl⟩
    have h4 : 6 - A.card = j + 1 := by omega
    rw [hj, h4, Nat.choose_succ_self_right]

private lemma steiner_count {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {A : Finset (Fin 12)} (hA : A.card ≤ 5) :
    (6 - A.card) * (D.filter (A ⊆ ·)).card = (12 - A.card).choose (5 - A.card) := by
  have h := count_superset (P := D) (s := univ) (A := A) (fun B hB => ⟨subset_univ _, hD.1 B hB⟩)
    (subset_univ _) hA (fun T _ hT _ => hD.2 T hT)
  simpa using h

private lemma card_member (F : Finset (Finset α)) (a : α) :
    (F.memberSubfamily a).card = (F.filter (a ∈ ·)).card := by
  have h := mul_wt_member (fun _ => (1 : ℝ)) F a
  simp only [wt, prod_const_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h

private lemma steiner_card {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D) :
    D.card = 132 := by
  have h := steiner_count hD (A := ∅) (by simp)
  simp only [card_empty, empty_subset, filter_true] at h
  have : Nat.choose 12 5 = 792 := by decide
  norm_num [this] at h
  omega

private lemma steiner_card_member {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (i : Fin 12) : (D.memberSubfamily i).card = 66 := by
  have h := steiner_count hD (A := {i}) (by simp)
  simp only [card_singleton, singleton_subset_iff] at h
  rw [card_member]
  have : Nat.choose 11 4 = 330 := by decide
  norm_num [this] at h
  omega

private lemma steiner_card_member_member {D : Finset (Finset (Fin 12))}
    (hD : IsSteinerSystem 5 6 12 D)
    {i j : Fin 12} (hij : i ≠ j) : ((D.memberSubfamily i).memberSubfamily j).card = 30 := by
  have h := steiner_count hD (A := {i, j}) (by rw [card_pair hij]; norm_num)
  rw [card_pair hij] at h
  have h2 : (D.memberSubfamily i).filter (j ∈ ·) = (D.filter (j ∈ ·)).memberSubfamily i := by
    ext T
    simp only [mem_memberSubfamily, mem_filter, mem_insert, hij.symm, false_or]
    tauto
  have h3 : (D.filter (j ∈ ·)).filter (i ∈ ·) = D.filter ({i, j} ⊆ ·) := by
    ext T
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
    tauto
  rw [card_member, h2, card_member, h3]
  have : Nat.choose 10 3 = 120 := by decide
  norm_num [this] at h
  omega

omit [DecidableEq α] in
private lemma le_wt_of_le {x : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ v, c ≤ x v)
    {F : Finset (Finset α)}
    {k : ℕ} (hF : ∀ e ∈ F, e.card = k) : F.card * c ^ k ≤ wt x F := by
  unfold wt
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun e he => ?_
  rw [← hF e he, ← prod_const]
  gcongr with v _
  exact hx v

omit [DecidableEq α] in
private lemma wt_le_of_le {x : α → ℝ} {c : ℝ} (h0 : ∀ v, 0 ≤ x v) (hx : ∀ v, x v ≤ c)
    {F : Finset (Finset α)} {k : ℕ} (hF : ∀ e ∈ F, e.card = k) : wt x F ≤ F.card * c ^ k := by
  unfold wt
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e he => ?_
  rw [← hF e he, ← prod_const]
  gcongr with v _
  · exact fun v _ => h0 v
  · exact hx _

end Counting

section Maclaurin

variable {V : Type*}

private lemma wt_powersetCard_one (w : V → ℝ) (s : Finset V) :
    wt w (s.powersetCard 1) = ∑ v ∈ s, w v := by
  simp [wt, powersetCard_one]

variable [DecidableEq V]

private lemma member_powersetCard {s : Finset V} {a : V} (ha : a ∈ s) (k : ℕ) :
    (s.powersetCard (k + 1)).memberSubfamily a = (s.erase a).powersetCard k := by
  ext T
  rw [mem_memberSubfamily, mem_powersetCard, mem_powersetCard, subset_erase, insert_subset_iff]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
    rw [card_insert_of_notMem h3] at h2
    exact ⟨⟨h1, h3⟩, by omega⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨⟨ha, h1⟩, by rw [card_insert_of_notMem h3, h2]⟩, h3⟩

private lemma nonMember_powersetCard (s : Finset V) (a : V) (k : ℕ) :
    (s.powersetCard k).nonMemberSubfamily a = (s.erase a).powersetCard k := by
  ext T
  rw [mem_nonMemberSubfamily, mem_powersetCard, mem_powersetCard, subset_erase]
  tauto

private lemma member_powersetCard_erase {s : Finset V} {i j : V} (hi : i ∈ s) (hj : j ∈ s) (k : ℕ) :
    ((s.erase j).powersetCard k).memberSubfamily i =
      ((s.erase i).powersetCard k).memberSubfamily j := by
  ext T
  simp only [mem_memberSubfamily, mem_powersetCard, subset_erase, insert_subset_iff, mem_insert,
    not_or]
  constructor
  · rintro ⟨⟨⟨⟨-, h1⟩, h2, h3⟩, h4⟩, h5⟩
    rw [card_insert_of_notMem h5] at h4
    exact ⟨⟨⟨⟨hj, h1⟩, Ne.symm h2, h5⟩, by rw [card_insert_of_notMem h3, h4]⟩, h3⟩
  · rintro ⟨⟨⟨⟨-, h1⟩, h2, h3⟩, h4⟩, h5⟩
    rw [card_insert_of_notMem h5] at h4
    exact ⟨⟨⟨⟨hi, h1⟩, Ne.symm h2, h5⟩, by rw [card_insert_of_notMem h3, h4]⟩, h3⟩

omit [DecidableEq V] in
/-- One step of Maclaurin's inequality for elementary symmetric sums, in the form
`n (k + 1) e_{k + 1} ≤ (n - k) e_1 e_k`. -/
private lemma wt_powersetCard_succ_le [Finite V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (s : Finset V)
    (k : ℕ) :
    (s.card : ℝ) * (k + 1) * wt w (s.powersetCard (k + 1)) ≤
      (s.card - k) * (∑ v ∈ s, w v) * wt w (s.powersetCard k) := by
  classical
  have := Fintype.ofFinite V
  set N : V → ℝ := fun i => w i * wt w ((s.powersetCard k).memberSubfamily i) with hN
  have hsupp : ∀ (j : ℕ) (i : V), i ∉ s → (s.powersetCard j).memberSubfamily i = ∅ := by
    intro j i hi
    refine eq_empty_of_forall_notMem fun T hT => hi ?_
    rw [mem_memberSubfamily, mem_powersetCard] at hT
    exact hT.1.1 (mem_insert_self _ _)
  have hres : ∀ j : ℕ, ∑ i ∈ s, w i * wt w ((s.powersetCard j).memberSubfamily i) =
      j * wt w (s.powersetCard j) := by
    intro j
    rw [← sum_mul_wt_member w fun e he => (mem_powersetCard.1 he).2]
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    rw [hsupp j i hi]
    simp [wt]
  have h1 : ∑ i ∈ s, N i = k * wt w (s.powersetCard k) := hres k
  have hsplit : ∀ i, wt w ((s.erase i).powersetCard k) = wt w (s.powersetCard k) - N i := by
    intro i
    rw [wt_split w (s.powersetCard k) i, nonMember_powersetCard]
    simp only [hN]
    ring
  have h2 : ((k : ℝ) + 1) * wt w (s.powersetCard (k + 1)) =
      (∑ v ∈ s, w v) * wt w (s.powersetCard k) - ∑ i ∈ s, N i * w i := by
    have := hres (k + 1)
    push_cast at this
    rw [← this, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [member_powersetCard hi, hsplit]
    ring
  have h3 : MonovaryOn N w s := by
    intro i hi j hj hij
    have h4 := hsplit i
    have h5 := hsplit j
    have h6 := wt_split w ((s.erase j).powersetCard k) i
    have h7 := wt_split w ((s.erase i).powersetCard k) j
    rw [nonMember_powersetCard] at h6 h7
    rw [member_powersetCard_erase (mem_coe.1 hi) (mem_coe.1 hj), erase_right_comm] at h6
    have h8 := wt_nonneg hw (((s.erase i).powersetCard k).memberSubfamily j)
    nlinarith
  have h4 := h3.sum_mul_sum_le_card_mul_sum
  rw [h1] at h4
  have h5 : (s.card : ℝ) * (k + 1) * wt w (s.powersetCard (k + 1)) =
      s.card * ((k + 1) * wt w (s.powersetCard (k + 1))) := by ring
  rw [h5, h2]
  linarith

end Maclaurin

section Lagrangian

open Filter Topology

variable {n : ℕ}

private lemma continuous_wt (F : Finset (Finset (Fin n))) :
    Continuous fun w : Fin n → ℝ => wt w F := by
  unfold wt
  fun_prop

/-- Probability weightings of the vertex set. -/
private def simplex (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

private lemma isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have h0 : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h0.of_isClosed_subset ?_ fun w hw v _ => ⟨hw.1 v, ?_⟩
  · have h1 : IsClosed {w : Fin n → ℝ | ∀ v, 0 ≤ w v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hw.2]
    exact single_le_sum (fun u _ => hw.1 u) (mem_univ v)

/-- Move the mass `t` from the vertex `b` to the vertex `a`. -/
private def shift (w : Fin n → ℝ) (a b : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun v => w v + t * ((if v = a then 1 else 0) - (if v = b then 1 else 0))

private lemma shift_left (w : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) (t : ℝ) :
    shift w a b t a = w a + t := by simp [shift, hab]

private lemma shift_right (w : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) (t : ℝ) :
    shift w a b t b = w b - t := by simp [shift, hab.symm, sub_eq_add_neg]

private lemma shift_other (w : Fin n → ℝ) {a b v : Fin n} (ha : v ≠ a) (hb : v ≠ b) (t : ℝ) :
    shift w a b t v = w v := by simp [shift, ha, hb]

private lemma continuous_shift (w : Fin n → ℝ) (a b : Fin n) : Continuous (shift w a b) := by
  unfold shift
  fun_prop

private lemma shift_zero (w : Fin n → ℝ) (a b : Fin n) : shift w a b 0 = w := by
  ext v; simp [shift]

private lemma shift_mem {w : Fin n → ℝ} (hw : w ∈ simplex n) {a b : Fin n} (hab : a ≠ b)
    {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ w b) : shift w a b t ∈ simplex n := by
  refine ⟨fun v => ?_, ?_⟩
  · rcases eq_or_ne v a with rfl | ha
    · rw [shift_left w hab]; linarith [hw.1 v]
    · rcases eq_or_ne v b with rfl | hb
      · rw [shift_right w hab]; linarith
      · rw [shift_other w ha hb]; exact hw.1 v
  · unfold shift
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    simp [hw.2]

private lemma wt_shift (w : Fin n → ℝ) (F : Finset (Finset (Fin n))) {a b : Fin n} (hab : a ≠ b)
    (t : ℝ) : wt (shift w a b t) F = wt w F +
      t * (wt w (F.memberSubfamily a) - wt w (F.memberSubfamily b)) -
      t ^ 2 * wt w ((F.memberSubfamily a).memberSubfamily b) := by
  have e1 : (F.memberSubfamily b).memberSubfamily a =
      (F.memberSubfamily a).memberSubfamily b := by
    ext T
    simp only [mem_memberSubfamily, mem_insert, insert_comm a b, hab, hab.symm, false_or]
    tauto
  have e2 : (F.memberSubfamily b).nonMemberSubfamily a =
      (F.nonMemberSubfamily a).memberSubfamily b := by
    ext T
    simp only [mem_memberSubfamily, mem_nonMemberSubfamily, mem_insert, hab, false_or]
    tauto
  have key : ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, a ∉ e ∧ b ∉ e) →
      wt (shift w a b t) G = wt w G := by
    intro G hG
    refine wt_congr fun e he v hv => shift_other w ?_ ?_ t
    · rintro rfl; exact (hG e he).1 hv
    · rintro rfl; exact (hG e he).2 hv
  have k1 := key ((F.memberSubfamily a).memberSubfamily b) (by
    intro e he
    simp only [mem_memberSubfamily, mem_insert, not_or] at he
    exact ⟨he.1.2.2, he.2⟩)
  have k2 := key ((F.memberSubfamily a).nonMemberSubfamily b) (by
    intro e he
    simp only [mem_memberSubfamily, mem_nonMemberSubfamily] at he
    exact ⟨he.1.2, he.2⟩)
  have k3 := key ((F.nonMemberSubfamily a).memberSubfamily b) (by
    intro e he
    simp only [mem_memberSubfamily, mem_nonMemberSubfamily, mem_insert, not_or] at he
    exact ⟨he.1.2.2, he.2⟩)
  have k4 := key ((F.nonMemberSubfamily a).nonMemberSubfamily b) (by
    intro e he
    simp only [mem_nonMemberSubfamily] at he
    exact ⟨he.1.2, he.2⟩)
  have a1 := wt_split (shift w a b t) F a
  have a2 := wt_split (shift w a b t) (F.memberSubfamily a) b
  have a3 := wt_split (shift w a b t) (F.nonMemberSubfamily a) b
  have b1 := wt_split w F a
  have b2 := wt_split w (F.memberSubfamily a) b
  have b3 := wt_split w (F.nonMemberSubfamily a) b
  have b4 := wt_split w (F.memberSubfamily b) a
  rw [e1, e2] at b4
  rw [k1, k2, shift_right w hab] at a2
  rw [k3, k4, shift_right w hab] at a3
  rw [a2, a3, shift_left w hab] at a1
  rw [a1, b1, b2, b3, b4]
  ring

/-- First-order condition at a local maximum of the edge weight on the simplex. -/
private lemma kkt {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) {w : Fin n → ℝ}
    (hw : w ∈ simplex n)
    (hloc : ∀ᶠ w' in 𝓝 w, w' ∈ simplex n → wt w' H ≤ wt w H) {a : Fin n}
    (ha : 0 < w a) : wt w (H.memberSubfamily a) = 6 * wt w H := by
  have step : ∀ a b : Fin n, 0 < w a → 0 < w b →
      wt w (H.memberSubfamily a) ≤ wt w (H.memberSubfamily b) := by
    intro a b ha hb
    rcases eq_or_ne a b with rfl | hab
    · exact le_rfl
    by_contra hlt
    push Not at hlt
    set g := wt w (H.memberSubfamily a) - wt w (H.memberSubfamily b) with hg
    set C := wt w ((H.memberSubfamily a).memberSubfamily b) with hC
    have hC0 : 0 ≤ C := wt_nonneg hw.1 _
    have hg0 : 0 < g := sub_pos.2 hlt
    have hcont : Tendsto (shift w a b) (𝓝 0) (𝓝 w) := by
      have := (continuous_shift w a b).tendsto 0
      rwa [shift_zero] at this
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), shift w a b t ∈ simplex n →
        wt (shift w a b t) H ≤ wt w H :=
      (hcont.eventually hloc).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (min (w b) (g / (C + 1))) :=
      Ioo_mem_nhdsGT (lt_min hb (by positivity))
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and h2).exists
    have h3 := ht1 (shift_mem hw hab ht2.le (ht3.le.trans (min_le_left _ _)))
    rw [wt_shift w H hab, ← hg, ← hC] at h3
    have h4 : t * (C + 1) < g := by
      have := ht3.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have h1 := sum_mul_wt_member w hH
  have h2 : ∀ v, w v * wt w (H.memberSubfamily v) = w v * wt w (H.memberSubfamily a) := by
    intro v
    rcases (hw.1 v).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [le_antisymm (step v a h ha) (step a v ha h)]
  rw [sum_congr rfl fun v _ => h2 v, ← sum_mul, hw.2, one_mul] at h1
  exact_mod_cast h1

/-- Maximum principle: a nonempty closed set of weightings that is stable under small moves not
decreasing the edge weight contains a maximiser that satisfies the first-order conditions and whose
support is pairwise covered. -/
private lemma exists_clique_max {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6)
    {Z : Set (Fin n → ℝ)} (hZc : IsClosed Z) (hZ : Z ⊆ simplex n) (hne : Z.Nonempty)
    (hup : ∀ w ∈ Z, ∀ᶠ w' in 𝓝 w, w' ∈ simplex n → wt w H ≤ wt w' H → w' ∈ Z) :
    ∃ w ∈ Z, (∀ w' ∈ Z, wt w' H ≤ wt w H) ∧
      (∀ a, 0 < w a → wt w (H.memberSubfamily a) = 6 * wt w H) ∧
      ∀ a b, a ≠ b → 0 < w a → 0 < w b → ∃ e ∈ H, a ∈ e ∧ b ∈ e := by
  obtain ⟨w0, hw0, hmax0⟩ := ((isCompact_simplex n).of_isClosed_subset hZc
    hZ).exists_isMaxOn hne (continuous_wt H).continuousOn
  set S : Set (Fin n → ℝ) := {w | w ∈ Z ∧ ∀ w' ∈ Z, wt w' H ≤ wt w H} with hS
  have hSne : S.Nonempty := ⟨w0, hw0, fun w' hw' => hmax0 hw'⟩
  set supp : (Fin n → ℝ) → ℕ := fun w => (univ.filter fun v => 0 < w v).card with hsupp
  obtain ⟨w, ⟨hwZ, hwmax⟩, hmin⟩ := (measure supp).wf.has_min S hSne
  have hloc : ∀ᶠ w' in 𝓝 w, w' ∈ simplex n → wt w' H ≤ wt w H := by
    filter_upwards [hup w hwZ] with w' h1 h2
    by_contra h3
    push Not at h3
    exact absurd (hwmax w' (h1 h2 h3.le)) (not_le.2 h3)
  have hk : ∀ a, 0 < w a → wt w (H.memberSubfamily a) = 6 * wt w H :=
    fun a ha => kkt hH (hZ hwZ) hloc ha
  refine ⟨w, hwZ, hwmax, hk, fun a b hab ha hb => ?_⟩
  by_contra hno
  push Not at hno
  have hconst : ∀ t, wt (shift w a b t) H = wt w H := by
    intro t
    have hempty : (H.memberSubfamily a).memberSubfamily b = ∅ := by
      refine eq_empty_of_forall_notMem fun T hT => ?_
      simp only [mem_memberSubfamily] at hT
      exact hno _ hT.1.1 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    rw [wt_shift w H hab, hk a ha, hk b hb, hempty]
    simp [wt]
  have hsub : Set.Icc 0 (w b) ⊆ {t | shift w a b t ∈ Z} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((hZc.preimage (continuous_shift w a b)).inter isClosed_Icc) ?_ ?_
    · change shift w a b 0 ∈ Z
      rwa [shift_zero]
    · rintro t ⟨ht1, ht2, ht3⟩
      have h1 : ∀ᶠ r in 𝓝[>] t, shift w a b r ∈ simplex n →
          wt (shift w a b t) H ≤ wt (shift w a b r) H → shift w a b r ∈ Z :=
        (((continuous_shift w a b).tendsto t).eventually (hup _ ht1)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h1, Ioo_mem_nhdsGT ht3] with r hr1 hr2
      exact hr1 (shift_mem (hZ hwZ) hab (ht2.trans hr2.1.le) hr2.2.le) (by rw [hconst, hconst])
  have h1 : shift w a b (w b) ∈ Z := hsub ⟨hb.le, le_rfl⟩
  refine hmin (shift w a b (w b)) ⟨h1, fun w' hw' => by rw [hconst]; exact hwmax w' hw'⟩ ?_
  change supp (shift w a b (w b)) < supp w
  refine card_lt_card ⟨fun v hv => ?_, fun hle => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rcases eq_or_ne v a with rfl | hva
    · exact ha
    · rcases eq_or_ne v b with rfl | hvb
      · exact hb
      · rwa [shift_other w hva hvb] at hv
  · have := hle (mem_filter.2 ⟨mem_univ b, hb⟩)
    simp only [mem_filter, mem_univ, true_and, shift_right w hab, sub_self, lt_irrefl] at this

/-- Uncovered `5`-subsets of `s`. -/
private def uncov (H : Finset (Finset (Fin n))) (s : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (s.powersetCard 5).filter fun T => ∀ a ∈ s, a ∉ T → insert a T ∉ H

private lemma kkt_count {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) {w : Fin n → ℝ}
    (hw : ∀ v, 0 ≤ w v) {s : Finset (Fin n)} (hs : ∀ v, v ∈ s ↔ 0 < w v)
    (hk : ∀ a, 0 < w a → wt w (H.memberSubfamily a) = 6 * wt w H)
    (hpart : ∀ T ⊆ s, ∀ a ∈ s, ∀ b ∈ s, a ∉ T → b ∉ T → insert a T ∈ H → insert b T ∈ H → a = b) :
    6 * wt w H * s.card + wt w (uncov H s) = wt w (s.powersetCard 5) := by
  have h1 : 6 * wt w H * s.card = ∑ a ∈ s, wt w (H.memberSubfamily a) := by
    rw [sum_congr rfl fun a ha => hk a ((hs a).1 ha), sum_const, nsmul_eq_mul]
    ring
  have h2 : ∀ a ∈ s, wt w (H.memberSubfamily a) =
      ∑ T ∈ s.powersetCard 5, if a ∉ T ∧ insert a T ∈ H then ∏ v ∈ T, w v else 0 := by
    intro a ha
    rw [← sum_filter]
    unfold wt
    symm
    refine sum_subset (fun T hT => ?_) fun T hT hT' => ?_
    · rw [mem_filter] at hT
      exact mem_memberSubfamily.2 ⟨hT.2.2, hT.2.1⟩
    · have h3 := member_card hH a T hT
      rw [mem_memberSubfamily] at hT
      have h4 : ¬ T ⊆ s := fun h => hT' (mem_filter.2 ⟨mem_powersetCard.2 ⟨h, h3⟩, hT.2, hT.1⟩)
      obtain ⟨v, hv1, hv2⟩ := not_subset.1 h4
      refine prod_eq_zero hv1 (le_antisymm (not_lt.1 fun h => hv2 ((hs v).2 h)) (hw v))
  rw [h1, sum_congr rfl h2, sum_comm, ← wt_filter_add w (s.powersetCard 5)
    (fun T => ∀ a ∈ s, a ∉ T → insert a T ∉ H), add_comm]
  congr 1
  unfold wt
  rw [sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have hTs := (mem_powersetCard.1 hT).1
  split_ifs with h
  · refine sum_eq_zero fun a ha => ite_eq_right ?_
    rintro ⟨h5, h6⟩
    exact h a ha h5 h6
  · push Not at h
    obtain ⟨a, ha1, ha2, ha3⟩ := h
    rw [sum_eq_single a]
    · rw [ite_eq_left ⟨ha2, ha3⟩]
    · intro b hb hba
      rw [ite_eq_right]
      rintro ⟨h5, h6⟩
      exact hba (hpart T hTs b hb a ha1 h5 ha2 h6 ha3)
    · exact fun h => absurd ha1 h

end Lagrangian

section CliqueAnalysis

variable {n : ℕ}

/-- No two members `insert a T, insert b T ∈ H` obtained by inserting distinct vertices `a, b ∉ T`
into a common set `T` have both `a` and `b` in a common member of `H`. -/
private def SigmaFree (H : Finset (Finset (Fin n))) : Prop :=
  ∀ T a b e, a ≠ b → a ∉ T → b ∉ T → insert a T ∈ H → insert b T ∈ H → e ∈ H → a ∈ e → b ∉ e

/-- If the divisibility condition for a design fails, every `j`-set lies in an uncovered
`5`-set. -/
private lemma exists_uncov {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6)
    {s : Finset (Fin n)}
    (hpart : ∀ T ⊆ s, ∀ a ∈ s, ∀ b ∈ s, a ∉ T → b ∉ T → insert a T ∈ H → insert b T ∈ H → a = b)
    {A : Finset (Fin n)} (hAs : A ⊆ s) (hA : A.card ≤ 5)
    (hdvd : ¬ (6 - A.card) ∣ (s.card - A.card).choose (5 - A.card)) :
    ∃ T ∈ uncov H s, A ⊆ T := by
  by_contra hno
  push Not at hno
  refine hdvd ⟨((H.filter (· ⊆ s)).filter (A ⊆ ·)).card, ?_⟩
  refine (count_superset (fun B hB => ⟨(mem_filter.1 hB).2, hH B (mem_filter.1 hB).1⟩) hAs hA
    fun T hTs hT hAT => ?_).symm
  have h1 : T ∉ uncov H s := fun h => hno T h hAT
  simp only [uncov, mem_filter, mem_powersetCard, not_and, not_forall, not_not] at h1
  obtain ⟨a, ha1, ha2, ha3⟩ := h1 ⟨hTs, hT⟩
  refine ⟨insert a T, ⟨mem_filter.2 ⟨ha3, insert_subset ha1 hTs⟩, subset_insert _ _⟩, ?_⟩
  rintro B ⟨hB1, hB2⟩
  obtain ⟨hB3, hB4⟩ := mem_filter.1 hB1
  obtain ⟨b, hb⟩ : ∃ b, B \ T = {b} := card_eq_one.1 (by
    rw [card_sdiff_of_subset hB2, hH B hB3, hT])
  have hb1 : b ∈ B \ T := hb ▸ mem_singleton_self b
  have hB : B = insert b T := by
    rw [← sdiff_union_of_subset hB2, hb, insert_eq]
  rw [mem_sdiff] at hb1
  rw [hB] at hB3
  rw [hB, hpart T hTs b (hB4 hb1.1) a ha1 hb1.2 ha2 hB3 ha3]

private lemma uncov_lower {H : Finset (Finset (Fin n))} {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    {s : Finset (Fin n)} {z : ℝ} (hz : 0 ≤ z) (hzs : ∀ v ∈ s, z ≤ w v) {j : ℕ}
    (hun : ∀ A ⊆ s, A.card = j → ∃ T ∈ uncov H s, A ⊆ T) :
    z ^ (5 - j) * wt w (s.powersetCard j) ≤ (Nat.choose 5 j : ℝ) * wt w (uncov H s) := by
  have hunc : ∀ T ∈ uncov H s, T ⊆ s ∧ T.card = 5 := fun T hT =>
    mem_powersetCard.1 (mem_filter.1 hT).1
  calc z ^ (5 - j) * wt w (s.powersetCard j)
      ≤ ∑ A ∈ s.powersetCard j, ∑ T ∈ uncov H s, if A ⊆ T then ∏ v ∈ T, w v else 0 := by
        unfold wt
        rw [mul_sum]
        refine sum_le_sum fun A hA => ?_
        obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
        obtain ⟨T, hT1, hT2⟩ := hun A hA1 hA2
        refine le_trans ?_ (single_le_sum (fun T _ => ?_) hT1)
        · rw [ite_eq_left hT2, ← prod_sdiff hT2]
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun v _ => hw v)
          have h5 : (T \ A).card = 5 - j := by
            rw [card_sdiff_of_subset hT2, (hunc T hT1).2, hA2]
          rw [← h5, ← prod_const]
          gcongr with v hv
          exact hzs v ((hunc T hT1).1 (mem_sdiff.1 hv).1)
        · split_ifs
          · exact prod_nonneg fun v _ => hw v
          · exact le_rfl
    _ = (Nat.choose 5 j : ℝ) * wt w (uncov H s) := by
        rw [sum_comm]
        unfold wt
        rw [mul_sum]
        refine sum_congr rfl fun T hT => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 2
        rw [← (hunc T hT).2, ← card_powersetCard]
        congr 1
        ext A
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hunc T hT).1, h.2⟩, h.1⟩⟩

private lemma wt_powersetCard_split (w : Fin n → ℝ) {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s)
    (k : ℕ) : wt w (s.powersetCard (k + 1)) =
      w a * wt w ((s.erase a).powersetCard k) + wt w ((s.erase a).powersetCard (k + 1)) := by
  rw [wt_split w _ a, member_powersetCard ha, nonMember_powersetCard]

/-- Numerical form of the exclusion of thirteen points. -/
private lemma thirteen_aux {z E4 E5 U p : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h4 : E4 ≤ 495 / 12 ^ 4 * (1 - z) ^ 4) (h5 : E5 ≤ 792 / 12 ^ 5 * (1 - z) ^ 5)
    (hU : z * E4 ≤ 5 * U) (hp : 78 * p + U = z * E4 + E5) : p < 11 / 12 ^ 5 - 1 / 10 ^ 7 := by
  obtain ⟨u, rfl⟩ : ∃ u, z = 1 - u := ⟨1 - z, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h6 := mul_le_mul_of_nonneg_left h4 hz0
  have k0 := sq_nonneg (u - 24 / 25)
  have k1 := mul_nonneg hu k0
  have k2 := mul_nonneg hu k1
  have k3 := mul_nonneg hu k2
  norm_num at h4 h5 h6 ⊢
  nlinarith

/-- Numerical form of the exclusion of fourteen points. -/
private lemma fourteen_aux {z E3 E4 E5 U p : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h34 : 26 * E4 ≤ 5 * E3) (h4 : E4 ≤ 715 / 13 ^ 4 * (1 - z) ^ 4)
    (h5 : E5 ≤ 1287 / 13 ^ 5 * (1 - z) ^ 5)
    (hU : z ^ 2 * E3 ≤ 10 * U) (hp : 84 * p + U = z * E4 + E5) :
    p < 11 / 12 ^ 5 - 1 / 10 ^ 7 := by
  obtain ⟨u, rfl⟩ : ∃ u, z = 1 - u := ⟨1 - z, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have h7 : (1 - u) ^ 2 * (26 * E4) ≤ 50 * U := by
    have := mul_le_mul_of_nonneg_left h34 (sq_nonneg (1 - u))
    linarith
  have h8 : 0 ≤ (1 - u) * (1 - 13 / 25 * (1 - u)) := mul_nonneg hz0 (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 h8
  have k0 := sq_nonneg (u - 47 / 50)
  have k1 := mul_nonneg hu k0
  have k2 := mul_nonneg hu k1
  have k3 := mul_nonneg hu k2
  have k4 := mul_nonneg hu k3
  norm_num at h4 h5 h6 h7 ⊢
  nlinarith

end CliqueAnalysis

section Density

open Filter Topology

variable {n : ℕ}

/-- Maclaurin bounds for the fourth and fifth elementary symmetric sums. -/
private lemma mac_bound {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {s : Finset (Fin n)} {m σ : ℝ}
    (hm : (s.card : ℝ) = m) (hm5 : 5 ≤ m) (hσ : ∑ v ∈ s, w v = σ) :
    wt w (s.powersetCard 4) ≤ (m - 1) * (m - 2) * (m - 3) / (24 * m ^ 3) * σ ^ 4 ∧
    wt w (s.powersetCard 5) ≤
      (m - 1) * (m - 2) * (m - 3) * (m - 4) / (120 * m ^ 4) * σ ^ 5 := by
  have h0 : 0 ≤ σ := hσ ▸ sum_nonneg fun v _ => hw v
  have hm0 : 0 < m := by linarith
  have hstep : ∀ (k : ℕ) (c : ℝ), (k : ℝ) ≤ m → wt w (s.powersetCard k) ≤ c →
      wt w (s.powersetCard (k + 1)) ≤ (m - k) / (m * (k + 1)) * σ * c := by
    intro k c hk hc
    have h1 := wt_powersetCard_succ_le hw s k
    rw [hm, hσ] at h1
    have h2 : (m - k) * σ * wt w (s.powersetCard k) ≤ (m - k) * σ * c :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) h0)
    have h3 : (0 : ℝ) < m * (k + 1) := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3]
    linarith
  have e1 : wt w (s.powersetCard 1) ≤ σ := by rw [wt_powersetCard_one, hσ]
  have e2 := hstep 1 _ (by norm_num; linarith) e1
  have e3 := hstep 2 _ (by norm_num; linarith) e2
  have e4 := hstep 3 _ (by norm_num; linarith) e3
  have e5 := hstep 4 _ (by norm_num; linarith) e4
  constructor
  · refine e4.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · refine e5.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

/-- Numerical form of the exclusion of supports with other sizes. -/
private lemma other_aux {m : ℕ} (h5 : 5 ≤ m) (h12 : m ≠ 12) (h13 : m ≠ 13) (h14 : m ≠ 14)
    {p E U : ℝ}
    (hU : 0 ≤ U) (hE : E ≤ ((m : ℝ) - 1) * (m - 2) * (m - 3) * (m - 4) / (120 * m ^ 4))
    (hp : 6 * p * m + U = E) : p < 11 / 12 ^ 5 - 1 / 10 ^ 7 := by
  have h1 : 6 * p * m ≤ ((m : ℝ) - 1) * (m - 2) * (m - 3) * (m - 4) / (120 * m ^ 4) := by
    linarith
  rcases lt_or_ge m 15 with h | h
  · interval_cases m
    all_goals first
      | (exfalso; omega)
      | (norm_num at h1 ⊢; linarith)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 15 + k := ⟨m - 15, by omega⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm : (m : ℝ) = 15 + k := by rw [hk]; push_cast; ring
    rw [hm] at h1
    by_contra hcon
    push Not at hcon
    have h2 : (0 : ℝ) < 120 * (15 + k) ^ 4 := by positivity
    rw [le_div_iff₀ h2] at h1
    have h3 : (11 / 12 ^ 5 - 1 / 10 ^ 7) * (720 * (15 + (k : ℝ)) ^ 5) ≤
        p * (720 * (15 + (k : ℝ)) ^ 5) := mul_le_mul_of_nonneg_right hcon (by positivity)
    have q2 := pow_nonneg hk0 2
    have q3 := pow_nonneg hk0 3
    have q4 := pow_nonneg hk0 4
    have q5 := pow_nonneg hk0 5
    norm_num at h3
    nlinarith

/-- Finite analysis of a pairwise covered support satisfying the first-order conditions. -/
private lemma clique_analysis {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6)
    (hS : SigmaFree H) {w : Fin n → ℝ} (hw : w ∈ simplex n) {s : Finset (Fin n)}
    (hs : ∀ v, v ∈ s ↔ 0 < w v) (hk : ∀ a, 0 < w a → wt w (H.memberSubfamily a) = 6 * wt w H)
    (hcl : ∀ a b, a ≠ b → 0 < w a → 0 < w b → ∃ e ∈ H, a ∈ e ∧ b ∈ e) :
    wt w H ≤ 11 / 12 ^ 5 ∧ (11 / 12 ^ 5 - 1 / 10 ^ 13 ≤ wt w H →
      s.card = 12 ∧ uncov H s = ∅ ∧ 72 * wt w H ≤ wt w (s.powersetCard 5)) := by
  have hpart : ∀ T ⊆ s, ∀ a ∈ s, ∀ b ∈ s, a ∉ T → b ∉ T → insert a T ∈ H → insert b T ∈ H →
      a = b := by
    intro T _ a ha b hb haT hbT h1 h2
    by_contra hab
    obtain ⟨e, he, hae, hbe⟩ := hcl a b hab ((hs a).1 ha) ((hs b).1 hb)
    exact hS T a b e hab haT hbT h1 h2 he hae hbe
  have hcount := kkt_count hH hw.1 hs hk hpart
  have hσ : ∑ v ∈ s, w v = 1 := by
    rw [← hw.2]
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    exact le_antisymm (not_lt.1 fun h => hv ((hs v).2 h)) (hw.1 v)
  have hU := wt_nonneg hw.1 (uncov H s)
  have hne : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hσ
  have hm1 : 1 ≤ s.card := hne.card_pos
  have hsplit : ∀ a ∈ s, ∑ v ∈ s.erase a, w v = 1 - w a := by
    intro a ha
    rw [← hσ, ← add_sum_erase s w ha]
    ring
  have hcard : ∀ a ∈ s, ((s.erase a).card : ℝ) = s.card - 1 := by
    intro a ha
    rw [card_erase_of_mem ha, Nat.cast_sub hm1, Nat.cast_one]
  have hle1 : ∀ a ∈ s, w a ≤ 1 := by
    intro a ha
    rw [← hσ]
    exact single_le_sum (fun v _ => hw.1 v) ha
  have hlt : s.card ≠ 12 → wt w H < 11 / 12 ^ 5 - 1 / 10 ^ 7 := by
    intro h12
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image w hne
    have hmono : ∀ k, wt w ((s.erase a).powersetCard k) ≤ wt w (s.powersetCard k) := fun k =>
      wt_mono hw.1 (powersetCard_mono (erase_subset _ _))
    by_cases h13 : s.card = 13
    · have hun := uncov_lower hw.1 (hw.1 a) hmin (j := 4)
        fun A hA hA4 => exists_uncov hH hpart hA (by omega) (by rw [hA4, h13]; decide)
      have hcard' := hcard a ha
      rw [h13] at hcard' hcount
      obtain ⟨m4, m5⟩ := mac_bound hw.1 hcard' (by norm_num) (hsplit a ha)
      rw [wt_powersetCard_split w ha] at hcount
      have h4 := mul_le_mul_of_nonneg_left (hmono 4) (hw.1 a)
      refine thirteen_aux (hw.1 a) (hle1 a ha) (m4.trans (le_of_eq (by norm_num)))
        (m5.trans (le_of_eq (by norm_num))) (U := wt w (uncov H s)) ?_ ?_
      · have : Nat.choose 5 4 = 5 := by decide
        rw [this] at hun
        norm_num at hun
        linarith
      · rw [← hcount]; push_cast; ring
    by_cases h14 : s.card = 14
    · have hun := uncov_lower hw.1 (hw.1 a) hmin (j := 3)
        fun A hA hA3 => exists_uncov hH hpart hA (by omega) (by rw [hA3, h14]; decide)
      have hcard' := hcard a ha
      have mac3 := wt_powersetCard_succ_le hw.1 (s.erase a) 3
      rw [hsplit a ha] at mac3
      rw [h14] at hcard' hcount
      rw [hcard'] at mac3
      obtain ⟨m4, m5⟩ := mac_bound hw.1 hcard' (by norm_num) (hsplit a ha)
      rw [wt_powersetCard_split w ha] at hcount
      have h4 := mul_le_mul_of_nonneg_left (hmono 3) (sq_nonneg (w a))
      have h5 := wt_nonneg hw.1 ((s.erase a).powersetCard 3)
      have h6 := mul_nonneg (hw.1 a) h5
      refine fourteen_aux (hw.1 a) (hle1 a ha) ?_
        (m4.trans (le_of_eq (by norm_num)))
        (m5.trans (le_of_eq (by norm_num))) (U := wt w (uncov H s))
        (E3 := wt w ((s.erase a).powersetCard 3)) ?_ ?_
      · norm_num at mac3
        nlinarith
      · have : Nat.choose 5 3 = 10 := by decide
        rw [this] at hun
        norm_num at hun
        linarith
      · rw [← hcount]; push_cast; ring
    rcases lt_or_ge s.card 5 with h5 | h5
    · have h6 : s.powersetCard 5 = ∅ := powersetCard_eq_empty.2 h5
      have h7 : wt w (s.powersetCard 5) = 0 := by rw [h6]; simp [wt]
      rw [h7] at hcount
      have h8 : (1 : ℝ) ≤ s.card := by exact_mod_cast hm1
      have h9 : wt w H ≤ 0 := by nlinarith [wt_nonneg hw.1 H]
      norm_num
      linarith
    · obtain ⟨-, m5⟩ := mac_bound hw.1 (rfl : (s.card : ℝ) = s.card) (by exact_mod_cast h5) hσ
      rw [one_pow, mul_one] at m5
      exact other_aux h5 h12 h13 h14 hU m5 hcount
  by_cases h12 : s.card = 12
  · obtain ⟨-, m5⟩ := mac_bound hw.1 (m := 12) (by rw [h12]; norm_num) (by norm_num) hσ
    rw [h12] at hcount
    norm_num at m5 hcount ⊢
    refine ⟨by linarith, fun hP => ⟨h12, ?_, by linarith⟩⟩
    refine eq_empty_of_forall_notMem fun T hT => ?_
    obtain ⟨hT1, hT2⟩ := mem_powersetCard.1 (mem_filter.1 hT).1
    have h1 : ∀ v ∈ T, 1 / 100 ≤ w v := by
      intro v hv
      have hvs := hT1 hv
      have hcard' := hcard v hvs
      rw [h12] at hcard'
      obtain ⟨n4, n5⟩ := mac_bound hw.1 hcard' (by norm_num) (hsplit v hvs)
      rw [wt_powersetCard_split w hvs] at hcount
      have h2 : (1 - w v) ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hle1 v hvs]) (by linarith [hw.1 v])
      have h3 : (1 - w v) ^ 5 ≤ 1 := pow_le_one₀ (by linarith [hle1 v hvs]) (by linarith [hw.1 v])
      norm_num at n4 n5
      have n4' : wt w ((s.erase v).powersetCard 4) ≤ 30 / 1331 := by linarith
      have h4 := mul_le_mul_of_nonneg_left n4' (hw.1 v)
      linarith
    have h2 : (1 / 100 : ℝ) ^ 5 ≤ ∏ v ∈ T, w v := by
      rw [← hT2, ← prod_const]
      gcongr with v hv
      exact h1 v hv
    have h3 : ∏ v ∈ T, w v ≤ wt w (uncov H s) :=
      single_le_sum (f := fun T => ∏ v ∈ T, w v)
        (fun T _ => prod_nonneg fun v _ => hw.1 v) hT
    norm_num at h2
    linarith
  · have h1 := hlt h12
    norm_num at h1 ⊢
    exact ⟨by linarith, fun h => by linarith⟩

/-- Density bound for families without a generalized triangle in the strong sense. -/
private lemma wt_le_of_sigmaFree {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6)
    (hS : SigmaFree H) {w : Fin n → ℝ} (hw : w ∈ simplex n) : wt w H ≤ 11 / 12 ^ 5 := by
  obtain ⟨w', hw', hmax, hk, hcl⟩ := exists_clique_max hH (isCompact_simplex n).isClosed
    subset_rfl ⟨w, hw⟩ fun _ _ => Eventually.of_forall fun _ h _ => h
  exact (hmax w hw).trans
    (clique_analysis hH hS hw' (s := univ.filter fun v => 0 < w' v) (by simp) hk hcl).1

end Density

section SteinerStability

open Filter Topology

private lemma steiner_ext_unique {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {A : Finset (Fin 12)} {i j : Fin 12} (hi : i ∉ A) (h1 : insert i A ∈ D)
    (h2 : insert j A ∈ D) : i = j := by
  have hA : A.card = 5 := by
    have := hD.1 _ h1
    rw [card_insert_of_notMem hi] at this
    omega
  obtain ⟨B, -, hB⟩ := hD.2 A hA
  have h3 := (hB _ ⟨h1, subset_insert _ _⟩).trans (hB _ ⟨h2, subset_insert _ _⟩).symm
  have h4 : i ∈ insert j A := h3 ▸ mem_insert_self i A
  exact (mem_insert.1 h4).resolve_right hi

private lemma steiner_ext {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {A : Finset (Fin 12)} (hA : A.card = 5) : ∃ i, i ∉ A ∧ insert i A ∈ D := by
  obtain ⟨B, ⟨hB1, hB2⟩, -⟩ := hD.2 A hA
  obtain ⟨i, hi⟩ : ∃ i, B \ A = {i} := card_eq_one.1 (by
    rw [card_sdiff_of_subset hB2, hD.1 B hB1, hA])
  have h1 : i ∈ B \ A := hi ▸ mem_singleton_self i
  refine ⟨i, (mem_sdiff.1 h1).2, ?_⟩
  rwa [insert_eq, ← hi, sdiff_union_of_subset hB2]

private lemma steiner_sigmaFree {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D) :
    SigmaFree D := by
  intro T a b e hab ha hb h1 h2 _ _ _
  exact hab (steiner_ext_unique hD ha h1 h2)

private lemma steiner_max_uniform {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {x : Fin 12 → ℝ} (hx : x ∈ simplex 12) (h : 11 / 12 ^ 5 ≤ wt x D) (i : Fin 12) :
    x i = 1 / 12 := by
  have hloc : ∀ᶠ w' in 𝓝 x, w' ∈ simplex 12 → wt w' D ≤ wt x D :=
    Eventually.of_forall fun w' hw' =>
      (wt_le_of_sigmaFree hD.1 (steiner_sigmaFree hD) hw').trans h
  have hcl : ∀ a b, a ≠ b → 0 < x a → 0 < x b → ∃ e ∈ D, a ∈ e ∧ b ∈ e := by
    intro a b hab _ _
    obtain ⟨T, hT1, hT2⟩ := exists_superset_card_eq (s := {a, b}) (n := 5)
      (by rw [card_pair hab]; norm_num) (by simp)
    obtain ⟨B, ⟨hB1, hB2⟩, -⟩ := hD.2 T hT2
    exact ⟨B, hB1, hB2 (hT1 (by simp)), hB2 (hT1 (by simp))⟩
  obtain ⟨-, h2⟩ := clique_analysis hD.1 (steiner_sigmaFree hD) hx
    (s := univ.filter fun v => 0 < x v) (by simp) (fun a ha => kkt hD.1 hx hloc ha) hcl
  obtain ⟨h3, -, h4⟩ := h2 (by norm_num at h ⊢; linarith)
  have hs : (univ.filter fun v => 0 < x v) = univ :=
    (card_eq_iff_eq_univ _).1 (by rw [h3]; simp)
  rw [hs] at h4
  have m2 := wt_powersetCard_succ_le hx.1 univ 2
  have m3 := wt_powersetCard_succ_le hx.1 univ 3
  have m4 := wt_powersetCard_succ_le hx.1 univ 4
  rw [hx.2] at m2 m3 m4
  norm_num at m2 m3 m4 h
  have e2 : 2 * wt x ((univ : Finset (Fin 12)).powersetCard 2) = 1 - ∑ v, x v ^ 2 := by
    have h5 := sum_mul_wt_member x (F := (univ : Finset (Fin 12)).powersetCard 2) (k := 2)
      fun e he => (mem_powersetCard.1 he).2
    have h6 : ∀ a, x a * wt x (((univ : Finset (Fin 12)).powersetCard 2).memberSubfamily a) =
        x a - x a ^ 2 := by
      intro a
      rw [member_powersetCard (mem_univ a) 1, wt_powersetCard_one]
      have h7 := add_sum_erase univ x (mem_univ a)
      rw [hx.2] at h7
      have h8 : ∑ v ∈ univ.erase a, x v = 1 - x a := by linarith
      rw [h8]
      ring
    rw [sum_congr rfl fun a _ => h6 a, sum_sub_distrib, hx.2] at h5
    push_cast at h5
    linarith
  have h9 : ∑ v, (x v - 1 / 12) ^ 2 = ∑ v, x v ^ 2 - 1 / 12 := by
    have : ∀ v, (x v - 1 / 12) ^ 2 = x v ^ 2 - 1 / 6 * x v + 1 / 144 := fun v => by ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx.2]
    simp
    norm_num
    ring
  have h10 : (x i - 1 / 12) ^ 2 ≤ ∑ v, (x v - 1 / 12) ^ 2 :=
    single_le_sum (f := fun v => (x v - 1 / 12) ^ 2) (fun v _ => sq_nonneg _) (mem_univ i)
  have h11 : (x i - 1 / 12) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h12 := pow_eq_zero_iff (two_ne_zero) |>.1 h11
  linarith

/-- Weightings of a Steiner system with nearly maximal block weight are nearly uniform. -/
private lemma steiner_stability {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ D : Finset (Finset (Fin 12)),
    IsSteinerSystem 5 6 12 D → ∀ x ∈ simplex 12, 11 / 12 ^ 5 - η ≤ wt x D →
      ∀ i, |x i - 1 / 12| ≤ δ := by
  have key : ∀ D : Finset (Finset (Fin 12)), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsSteinerSystem 5 6 12 D → ∀ x ∈ simplex 12, 11 / 12 ^ 5 - η ≤ wt x D →
        ∀ i, |x i - 1 / 12| ≤ δ := by
    intro D
    by_cases hD : IsSteinerSystem 5 6 12 D
    swap
    · exact Eventually.of_forall fun _ h => absurd h hD
    set Z : Set (Fin 12 → ℝ) := simplex 12 ∩ ⋃ i, {x | δ ≤ |x i - 1 / 12|} with hZ
    have hZc : IsCompact Z := by
      refine (isCompact_simplex 12).inter_right (isClosed_iUnion_of_finite fun i => ?_)
      exact isClosed_le continuous_const (by fun_prop)
    rcases Z.eq_empty_or_nonempty with hZe | hZne
    · refine Eventually.of_forall fun η _ x hx _ i => ?_
      by_contra hcon
      push Not at hcon
      have : x ∈ Z := ⟨hx, Set.mem_iUnion.2 ⟨i, hcon.le⟩⟩
      rw [hZe] at this
      exact this
    · obtain ⟨y, hy, hymax⟩ := hZc.exists_isMaxOn hZne (continuous_wt D).continuousOn
      have h1 : wt y D < 11 / 12 ^ 5 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy.2
        change δ ≤ |y i - 1 / 12| at hi
        rw [steiner_max_uniform hD hy.1 hcon i, sub_self, abs_zero] at hi
        linarith
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with η hη _ x hx hxD i
      by_contra hcon
      push Not at hcon
      have h2 : wt x D ≤ wt y D := hymax ⟨hx, Set.mem_iUnion.2 ⟨i, hcon.le⟩⟩
      linarith [hη.2]
  obtain ⟨η, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

end SteinerStability

section Projection

/-- A weak Loomis–Whitney inequality: if deleting any vertex from any member of `F` gives a set
with many extensions in `M`, and `M` has small weight, then `F` is negligible against `M`. -/
private lemma projection_bound (k : ℕ) :
    ∀ c γ : ℝ, 0 < c → 0 < γ → ∃ c₀ > 0, ∀ (n : ℕ) (w : Fin n → ℝ),
    w ∈ simplex n → ∀ M F : Finset (Finset (Fin n)), (∀ e ∈ M, e.card = k + 1) →
      (∀ e ∈ F, e.card = k + 1) → (∀ e ∈ F, ∀ v ∈ e, c ≤ extWt w M (e.erase v)) →
        wt w M ≤ c₀ → wt w F ≤ γ * wt w M := by
  induction k with
  | zero =>
    intro c γ hc hγ
    refine ⟨c / 2, by positivity, fun n w hw M F hM hF hFM hsmall => ?_⟩
    have h1 := sum_wt_extWt w hM
    simp only [powersetCard_zero, sum_singleton, prod_empty, Nat.cast_zero, zero_add,
      one_mul] at h1
    have h2 : F = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨v, rfl⟩ := card_eq_one.1 (hF e he)
      have h3 := hFM _ he v (mem_singleton_self v)
      rw [erase_singleton, h1] at h3
      linarith
    rw [h2]
    have := mul_nonneg hγ.le (wt_nonneg hw.1 M)
    simpa [wt] using this
  | succ k ih =>
    intro c γ hc hγ
    obtain ⟨c₁, hc₁, h₁⟩ := ih c (γ / 2) hc (by positivity)
    refine ⟨γ * c * c₁ / (2 * (k + 2)), by positivity, fun n w hw M F hM hF hFM hsmall => ?_⟩
    have hk : (0 : ℝ) < k + 2 := by positivity
    have hM0 := wt_nonneg hw.1 M
    set τ : ℝ := (k + 2) * wt w M / c with hτ
    have hτ0 : 0 ≤ τ := by positivity
    have hτ1 : τ / c₁ ≤ γ / 2 := by
      rw [hτ, div_div, div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hsmall
      linarith
    have hheavy : ∀ a, wt w (F.memberSubfamily a) ≤ τ := by
      intro a
      have h2 := sum_wt_extWt w hM
      rw [hτ, le_div_iff₀ hc]
      have h3 : wt w (F.memberSubfamily a) * c ≤
          ∑ T ∈ F.memberSubfamily a, (∏ v ∈ T, w v) * extWt w M T := by
        unfold wt
        rw [sum_mul]
        refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun v _ => hw.1 v)
        rw [mem_memberSubfamily] at hT
        have := hFM _ hT.1 a (mem_insert_self _ _)
        rwa [erase_insert hT.2] at this
      refine h3.trans ((sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => ?_).trans
        (h2.trans (by push_cast; linarith)).le)
      · exact mem_powersetCard.2 ⟨subset_univ _, member_card hF a T hT⟩
      · exact mul_nonneg (prod_nonneg fun v _ => hw.1 v) (sum_nonneg fun v _ => hw.1 v)
    have hstep : ∀ a, wt w (F.memberSubfamily a) ≤ γ * wt w (M.memberSubfamily a) := by
      intro a
      have hMa := wt_nonneg hw.1 (M.memberSubfamily a)
      rcases le_or_gt (wt w (M.memberSubfamily a)) c₁ with h | h
      · refine (h₁ n w hw _ _ (member_card hM a) (member_card hF a) ?_ h).trans ?_
        · intro e he v hv
          rw [mem_memberSubfamily] at he
          have hva : v ≠ a := fun h => he.2 (h ▸ hv)
          refine (hFM _ he.1 v (mem_insert_of_mem hv)).trans ?_
          rw [erase_insert_of_ne hva.symm]
          unfold extWt
          refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hw.1 u
          simp only [mem_filter, mem_univ, true_and, mem_insert, not_or,
            mem_memberSubfamily] at hu ⊢
          refine ⟨hu.1.2, ?_, Ne.symm hu.1.1, fun h => he.2 (mem_of_mem_erase h)⟩
          rw [insert_comm]
          exact hu.2
        · exact mul_le_mul_of_nonneg_right (by linarith) hMa
      · refine (hheavy a).trans ?_
        rw [div_le_iff₀ hc₁] at hτ1
        nlinarith
    have h4 := sum_mul_wt_member w hF
    have h5 := sum_mul_wt_member w hM
    have h6 : ∑ a, w a * wt w (F.memberSubfamily a) ≤
        γ * ∑ a, w a * wt w (M.memberSubfamily a) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      have := mul_le_mul_of_nonneg_left (hstep a) (hw.1 a)
      linarith
    rw [h4, h5] at h6
    have h7 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith

end Projection

section Local

variable {n : ℕ}

/-- The two consequences of excluding the generalized triangle that the local analysis uses, up to
an error `κ`: vertices with many common link sets lie in no common edge, and vertices with one
common link set have small codegree. -/
private def Nice (w : Fin n → ℝ) (H : Finset (Finset (Fin n))) (κ : ℝ) : Prop :=
  (∀ a b, a ≠ b → κ < wt w (H.memberSubfamily a ∩ H.memberSubfamily b) →
    ∀ e ∈ H, a ∈ e → b ∉ e) ∧
  ∀ S a b, a ≠ b → S ∈ H.memberSubfamily a → S ∈ H.memberSubfamily b →
    wt w ((H.memberSubfamily a).memberSubfamily b) ≤ κ

/-- The link of the part `i` in the blow-up of `D` along `φ`. -/
private def lk (D : Finset (Finset (Fin 12))) (φ : Fin n → Fin 12) (i : Fin 12) :
    Finset (Finset (Fin n)) := blowUp (D.memberSubfamily i) 5 φ

/-- Weight of the symmetric difference of two families. -/
private def sd (w : Fin n → ℝ) (F G : Finset (Finset (Fin n))) : ℝ := wt w (F \ G) + wt w (G \ F)

/-- All parts of `φ` have weight very close to `1 / 12`. -/
private def Bal (w : Fin n → ℝ) (φ : Fin n → Fin 12) : Prop :=
  ∀ i, |partWt w φ i - 1 / 12| ≤ 1 / 10 ^ 20

private lemma wt_le_add_sdiff {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) (F G : Finset (Finset (Fin n))) :
    wt w F ≤ wt w G + wt w (F \ G) := by
  have h1 := wt_sdiff_add_inter w F G
  have h2 := wt_mono hw (inter_subset_right : F ∩ G ⊆ G)
  linarith

private lemma member_sdiff (F G : Finset (Finset (Fin n))) (b : Fin n) :
    (F \ G).memberSubfamily b = F.memberSubfamily b \ G.memberSubfamily b := by
  ext T
  simp only [mem_memberSubfamily, mem_sdiff]
  tauto

private lemma lk_card {D : Finset (Finset (Fin 12))} {φ : Fin n → Fin 12} {i : Fin 12} :
    ∀ e ∈ lk D φ i, e.card = 5 := fun _ he => (mem_blowUp.1 he).1

private lemma wt_lk {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D) (w : Fin n → ℝ)
    (φ : Fin n → Fin 12) (i : Fin 12) :
    wt w (lk D φ i) = wt (partWt w φ) (D.memberSubfamily i) :=
  wt_blowUp w φ 5 _ (member_card hD.1 i)

private lemma wt_lk_ge {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ}
    {φ : Fin n → Fin 12} (hb : Bal w φ) (i : Fin 12) :
    66 / 12 ^ 5 - 1 / 10 ^ 9 ≤ wt w (lk D φ i) := by
  rw [wt_lk hD]
  have h := le_wt_of_le (x := partWt w φ) (c := 1 / 12 - 1 / 10 ^ 20) (by norm_num)
    (fun v => by linarith [(abs_le.1 (hb v)).1]) (member_card hD.1 i)
  rw [steiner_card_member hD] at h
  refine le_trans ?_ h
  norm_num

private lemma wt_lk_le {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ}
    (hw : ∀ v, 0 ≤ w v) {φ : Fin n → Fin 12} (hb : Bal w φ) (i : Fin 12) :
    wt w (lk D φ i) ≤ 66 / 12 ^ 5 + 1 / 10 ^ 9 := by
  rw [wt_lk hD]
  have h := wt_le_of_le (x := partWt w φ) (c := 1 / 12 + 1 / 10 ^ 20) (partWt_nonneg hw φ)
    (fun v => by linarith [(abs_le.1 (hb v)).2]) (member_card hD.1 i)
  rw [steiner_card_member hD] at h
  refine h.trans ?_
  norm_num

/-- In a family whose link at `u` is close to the link of the part `p`, the total weight of
vertices in another part with small codegree with `u` is small. -/
private lemma light_le {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ}
    (hw : w ∈ simplex n) {φ : Fin n → Fin 12} (hb : Bal w φ) {L : Finset (Finset (Fin n))}
    {p q : Fin 12} (hpq : p ≠ q) {κ θ : ℝ} (hκ : 0 ≤ κ) (hs : sd w L (lk D φ p) ≤ θ) :
    ∑ b with φ b = q ∧ wt w (L.memberSubfamily b) ≤ κ, w b ≤ 1000 * (κ + 5 * θ) := by
  have h1 : ∀ b, φ b = q → 1 / 1000 ≤ wt w ((lk D φ p).memberSubfamily b) := by
    intro b hbq
    unfold lk
    rw [member_blowUp, hbq, wt_blowUp w φ 4 _ (member_card (member_card hD.1 p) q)]
    have h := le_wt_of_le (x := partWt w φ) (c := 1 / 12 - 1 / 10 ^ 20) (by norm_num)
      (fun v => by linarith [(abs_le.1 (hb v)).1]) (member_card (member_card hD.1 p) q)
    rw [steiner_card_member_member hD hpq] at h
    refine le_trans ?_ h
    norm_num
  have h2 : ∀ b, φ b = q ∧ wt w (L.memberSubfamily b) ≤ κ →
      w b * (1 / 1000) ≤ w b * κ + w b * wt w ((lk D φ p \ L).memberSubfamily b) := by
    rintro b ⟨hb1, hb2⟩
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 b)
    rw [member_sdiff]
    linarith [h1 b hb1, wt_le_add_sdiff hw.1 ((lk D φ p).memberSubfamily b)
      (L.memberSubfamily b)]
  have h3 := sum_mul_wt_member w (F := lk D φ p \ L) (k := 5)
    fun e he => lk_card e (mem_sdiff.1 he).1
  have h4 : ∑ b with φ b = q ∧ wt w (L.memberSubfamily b) ≤ κ, w b * (1 / 1000) ≤
      ∑ b, (w b * κ + w b * wt w ((lk D φ p \ L).memberSubfamily b)) :=
    (sum_le_sum fun b hb => h2 b (mem_filter.1 hb).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
        add_nonneg (mul_nonneg (hw.1 b) hκ) (mul_nonneg (hw.1 b) (wt_nonneg hw.1 _)))
  rw [← sum_mul, sum_add_distrib, ← sum_mul, hw.2, h3] at h4
  have h5 := wt_nonneg hw.1 (L \ lk D φ p)
  unfold sd at hs
  push_cast at h4
  linarith

/-- Two vertices whose links are close to that of the same part lie in no common edge. -/
private lemma same_part {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ}
    (hw : w ∈ simplex n) {φ : Fin n → Fin 12} (hb : Bal w φ) {H : Finset (Finset (Fin n))}
    {κ : ℝ} (hκ : κ ≤ 1 / 10 ^ 9) (hN : Nice w H κ) {a b : Fin n} (hab : a ≠ b) {i : Fin 12}
    (ha : sd w (H.memberSubfamily a) (lk D φ i) ≤ 1 / 10 ^ 6)
    (hb' : sd w (H.memberSubfamily b) (lk D φ i) ≤ 1 / 10 ^ 6) :
    ∀ e ∈ H, a ∈ e → b ∉ e := by
  refine hN.1 a b hab ?_
  have h1 := wt_lk_ge hD hb i
  have h2 : lk D φ i ⊆ (H.memberSubfamily a ∩ H.memberSubfamily b) ∪
      ((lk D φ i \ H.memberSubfamily a) ∪ (lk D φ i \ H.memberSubfamily b)) := by
    intro T hT
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have h3 := wt_mono hw.1 h2
  have h4 := wt_union_le hw.1 (H.memberSubfamily a ∩ H.memberSubfamily b)
      ((lk D φ i \ H.memberSubfamily a) ∪ (lk D φ i \ H.memberSubfamily b))
  have h5 := wt_union_le hw.1 (lk D φ i \ H.memberSubfamily a) (lk D φ i \ H.memberSubfamily b)
  have h6 := wt_nonneg hw.1 (H.memberSubfamily a \ lk D φ i)
  have h7 := wt_nonneg hw.1 (H.memberSubfamily b \ lk D φ i)
  unfold sd at ha hb'
  norm_num at h1 ha hb' hκ ⊢
  linarith

/-- Every facet of an edge outside the blow-up, all of whose vertices have links close to the
expected ones, has many extensions among the missing edges. -/
private lemma ext_missing {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ} (hw : w ∈ simplex n) {φ : Fin n → Fin 12} (hb : Bal w φ)
    {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 10 ^ 9) (hN : Nice w H κ) {e : Finset (Fin n)} (he : e ∈ H \ blowUp D 6 φ)
    (hgood : ∀ v ∈ e, sd w (H.memberSubfamily v) (lk D φ (φ v)) ≤ 1 / 10 ^ 6) :
    ∀ v ∈ e, 1 / 24 ≤ extWt w (blowUp D 6 φ \ H) (e.erase v) := by
  intro v hv
  obtain ⟨heH, heB⟩ := mem_sdiff.1 he
  have hinj : Set.InjOn φ e := by
    intro a ha b hb1 hab
    by_contra hne
    refine same_part hD hw hb hκ hN hne (hgood a ha) ?_ e heH ha hb1
    rw [hab]
    exact hgood b hb1
  have hS : (e.erase v).card = 5 := by rw [card_erase_of_mem hv, hH e heH]
  have hS2 : ((e.erase v).image φ).card = 5 := by
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 (erase_subset _ _))), hS]
  obtain ⟨i, hi1, hi2⟩ := steiner_ext hD hS2
  have hiv : φ v ≠ i := by
    intro h
    refine heB (mem_blowUp.2 ⟨hH e heH, ?_, ?_⟩)
    · rw [card_image_of_injOn hinj, hH e heH]
    · rw [← insert_erase hv, image_insert, h]
      exact hi2
  have h1 := light_le hD hw hb hiv hκ0 (hgood v hv)
  have h2 : partWt w φ i - ∑ b with φ b = i ∧
      wt w ((H.memberSubfamily v).memberSubfamily b) ≤ κ, w b ≤
      extWt w (blowUp D 6 φ \ H) (e.erase v) := by
    unfold partWt extWt
    rw [sub_le_iff_le_add, ← sum_union_inter]
    refine (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hw.1 u).trans
      (le_add_of_nonneg_right (sum_nonneg fun u _ => hw.1 u))
    have hui := (mem_filter.1 hu).2
    rw [mem_union, mem_filter, mem_filter]
    by_cases hl : wt w ((H.memberSubfamily v).memberSubfamily u) ≤ κ
    · exact Or.inr ⟨mem_univ _, hui, hl⟩
    · have huS : u ∉ e.erase v := fun h => hi1 (hui ▸ mem_image_of_mem φ h)
      refine Or.inl ⟨mem_univ _, huS, mem_sdiff.2 ⟨mem_blowUp.2 ⟨?_, ?_, ?_⟩, fun hin => hl ?_⟩⟩
      · rw [card_insert_of_notMem huS, hS]
      · rw [image_insert, hui, card_insert_of_notMem hi1, hS2]
      · rw [image_insert, hui]
        exact hi2
      · refine hN.2 (e.erase v) v u ?_ ?_ ?_
        · rintro rfl
          exact hiv hui
        · rw [mem_memberSubfamily, insert_erase hv]
          exact ⟨heH, notMem_erase _ _⟩
        · exact mem_memberSubfamily.2 ⟨hin, huS⟩
  have h3 := (abs_le.1 (hb i)).1
  norm_num at h1 h3 hκ ⊢
  linarith

end Local

section Dichotomy

variable {n : ℕ}

private lemma touch_le (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (F : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) :
    wt w (F.filter fun T => ∃ a ∈ T, a ∈ A) ≤ ∑ a ∈ A, w a * wt w (F.memberSubfamily a) := by
  simp_rw [mul_wt_member, sum_filter]
  rw [sum_comm]
  unfold wt
  rw [sum_filter]
  refine sum_le_sum fun T _ => ?_
  have h0 : 0 ≤ ∏ v ∈ T, w v := prod_nonneg fun v _ => hw v
  have h1 : ∀ a ∈ A, 0 ≤ if a ∈ T then ∏ v ∈ T, w v else 0 := by
    intro a _
    split_ifs
    · exact h0
    · exact le_rfl
  split_ifs with h
  · obtain ⟨a, ha1, ha2⟩ := h
    refine le_trans ?_ (single_le_sum h1 ha2)
    rw [ite_eq_left ha1]
  · exact sum_nonneg h1

private lemma sum_sd_link (D : Finset (Finset (Fin 12)))
    (w : Fin n → ℝ)
    (φ : Fin n → Fin 12) {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) :
    ∑ v, w v * sd w (H.memberSubfamily v) (lk D φ (φ v)) = 6 * sd w H (blowUp D 6 φ) := by
  have h1 := sum_mul_wt_member w (F := H \ blowUp D 6 φ) (k := 6)
    fun e he => hH e (mem_sdiff.1 he).1
  have h2 := sum_mul_wt_member w (F := blowUp D 6 φ \ H) (k := 6)
    fun e he => (mem_blowUp.1 (mem_sdiff.1 he).1).1
  unfold sd
  rw [mul_add]
  push_cast at h1 h2
  rw [← h1, ← h2, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [member_sdiff, member_sdiff, member_blowUp, mul_add]
  rfl

private lemma sd_nonneg {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) (F G : Finset (Finset (Fin n))) :
    0 ≤ sd w F G := add_nonneg (wt_nonneg hw _) (wt_nonneg hw _)

/-- Markov's inequality for nonnegative weights. -/
private lemma markov {α : Type*} {s : Finset α} {w f : α → ℝ} (hw : ∀ v ∈ s, 0 ≤ w v)
    (hf : ∀ v ∈ s, 0 ≤ f v) {c M : ℝ} (hc : 0 < c) (h : ∑ v ∈ s, w v * f v ≤ M) :
    ∑ v ∈ s with c < f v, w v ≤ M / c := by
  rw [le_div_iff₀ hc, sum_mul]
  refine le_trans ?_ h
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun v hv _ => mul_nonneg (hw v hv) (hf v hv))
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  exact mul_le_mul_of_nonneg_left h2.le (hw v h1)

/-- The link of an arbitrary vertex is either light or almost contained in the link of a part. -/
private lemma vertex_dichotomy {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ} (hw : w ∈ simplex n) {φ : Fin n → Fin 12} (hb : Bal w φ)
    {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 10 ^ 9) (hN : Nice w H κ) (hd : sd w H (blowUp D 6 φ) ≤ 1 / 10 ^ 20)
    (z : Fin n) :
    wt w (H.memberSubfamily z) ≤ 50 / 12 ^ 5 ∨
      ∃ i, wt w (H.memberSubfamily z \ lk D φ i) ≤ 1 / 10 ^ 7 := by
  classical
  set B := blowUp D 6 φ with hB
  set L := H.memberSubfamily z with hL
  have hL5 : ∀ T ∈ L, T.card = 5 := member_card hH z
  set dv : Fin n → ℝ := fun v => sd w (H.memberSubfamily v) (lk D φ (φ v)) with hdv
  set bad := univ.filter fun v => 1 / 10 ^ 8 < dv v with hbad
  have hbadw : ∑ v ∈ bad, w v ≤ (6 / 10 ^ 20) / (1 / 10 ^ 8) := by
    refine markov (fun v _ => hw.1 v) (fun v _ => sd_nonneg hw.1 _ _) (by norm_num) ?_
    rw [sum_sd_link D w φ hH]
    linarith
  have hBH : wt w (B \ H) ≤ 1 / 10 ^ 20 := by
    have := wt_nonneg hw.1 (H \ B)
    unfold sd at hd
    linarith
  set U1 := L.filter fun T => ∃ a ∈ T, a ∈ bad with hU1
  have hU1w : wt w U1 ≤ (6 / 10 ^ 20) / (1 / 10 ^ 8) := by
    refine (touch_le w hw.1 L bad).trans (le_trans (sum_le_sum fun a _ => ?_) hbadw)
    exact mul_le_of_le_one_right (hw.1 a) (wt_le_one hw.1 hw.2 4 _ (member_card hL5 a))
  set U2 := (univ.powersetCard 5).filter fun T => 1 / 10 ^ 9 < extWt w (B \ H) T with hU2
  have hU2w : wt w U2 ≤ (6 / 10 ^ 20) / (1 / 10 ^ 9) := by
    refine markov (fun T _ => prod_nonneg fun v _ => hw.1 v)
      (fun T _ => sum_nonneg fun v _ => hw.1 v) (by norm_num) ?_
    have h1 := sum_wt_extWt w (F := B \ H) (k := 5)
      fun e he => (mem_blowUp.1 (mem_sdiff.1 he).1).1
    refine h1.le.trans ?_
    push_cast
    linarith
  set I := univ.filter fun i : Fin 12 =>
    ∑ x with φ x = i ∧ κ < wt w (L.memberSubfamily x), w x ≤ 1 / 10 ^ 9 with hI
  set U3 := L.filter fun T => ∃ a ∈ T, a ∈ univ.filter fun x => φ x ∈ I with hU3
  have hU3w : wt w U3 ≤ 13 / 10 ^ 9 := by
    refine (touch_le w hw.1 L _).trans ?_
    have h1 : ∀ a, (if φ a ∈ I then w a * wt w (L.memberSubfamily a) else 0) ≤
        w a * κ + if φ a ∈ I ∧ κ < wt w (L.memberSubfamily a) then w a else 0 := by
      intro a
      have h2 := mul_nonneg (hw.1 a) hκ0
      have h3 := wt_le_one hw.1 hw.2 4 _ (member_card hL5 a)
      by_cases h4 : φ a ∈ I
      · by_cases h5 : κ < wt w (L.memberSubfamily a)
        · rw [ite_eq_left h4, ite_eq_left ⟨h4, h5⟩]
          linarith [mul_le_of_le_one_right (hw.1 a) h3]
        · rw [ite_eq_left h4, ite_eq_right fun h => h5 h.2, add_zero]
          exact mul_le_mul_of_nonneg_left (not_lt.1 h5) (hw.1 a)
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.1, add_zero]
        exact h2
    rw [sum_filter]
    refine (sum_le_sum fun a _ => h1 a).trans ?_
    rw [sum_add_distrib, ← sum_mul, hw.2, ← sum_fiberwise univ φ]
    have h2 : ∀ i ∈ (univ : Finset (Fin 12)), ∑ a with φ a = i,
        (if φ a ∈ I ∧ κ < wt w (L.memberSubfamily a) then w a else 0) ≤ 1 / 10 ^ 9 := by
      intro i _
      by_cases hi : i ∈ I
      · refine le_trans (le_of_eq ?_) (mem_filter.1 hi).2
        rw [← sum_filter, filter_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h3, h4, h5⟩; exact ⟨h3, h5⟩
        · rintro ⟨h3, h5⟩; exact ⟨h3, h3 ▸ hi, h5⟩
      · rw [sum_eq_zero]
        · norm_num
        · intro a ha
          rw [ite_eq_right]
          rintro ⟨h3, -⟩
          exact hi ((mem_filter.1 ha).2 ▸ h3)
    have h3 := sum_le_card_nsmul _ _ _ h2
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    norm_num at h3 hκ ⊢
    linarith
  set U := U1 ∪ (U2 ∪ U3) with hU
  have hUw : wt w U ≤ 2 / 10 ^ 8 := by
    have h1 := wt_union_le hw.1 U1 (U2 ∪ U3)
    have h2 := wt_union_le hw.1 U2 U3
    norm_num at hU1w hU2w hU3w ⊢
    linarith
  have hgood : ∀ T ∈ L \ U, ∀ a ∈ T, dv a ≤ 1 / 10 ^ 8 := by
    intro T hT a ha
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
    by_contra h3
    exact h2 (mem_union_left _ (mem_filter.2 ⟨h1, a, ha,
      mem_filter.2 ⟨mem_univ _, not_le.1 h3⟩⟩))
  have htyp : ∀ T ∈ L \ U, extWt w (B \ H) T ≤ 1 / 10 ^ 9 := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
    by_contra h3
    exact h2 (mem_union_right _ (mem_union_left _ (mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, hL5 T h1⟩, not_le.1 h3⟩)))
  have hout : ∀ T ∈ L \ U, ∀ a ∈ T, φ a ∉ I := by
    intro T hT a ha h3
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
    exact h2 (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h1, a, ha,
      mem_filter.2 ⟨mem_univ _, h3⟩⟩)))
  have hinj : ∀ T ∈ L \ U, Set.InjOn φ T := by
    intro T hT a ha b hb1 hab
    by_contra hne
    have h1 := hgood T hT a ha
    have h2 := hgood T hT b hb1
    simp only [hdv] at h1 h2
    rw [← hab] at h2
    refine same_part hD hw hb hκ hN hne (h1.trans (by norm_num)) (h2.trans (by norm_num))
      (insert z T) (mem_memberSubfamily.1 (mem_sdiff.1 hT).1).1 (mem_insert_of_mem ha)
      (mem_insert_of_mem hb1)
  have himg : ∀ T ∈ L \ U, (T.image φ).card = 5 := fun T hT => by
    rw [card_image_of_injOn (hinj T hT), hL5 T (mem_sdiff.1 hT).1]
  have hdead : ∀ T ∈ L \ U, ∀ i, i ∉ T.image φ → insert i (T.image φ) ∈ D → i ∈ I := by
    intro T hT i hi1 hi2
    refine mem_filter.2 ⟨mem_univ _, le_trans ?_ (htyp T hT)⟩
    unfold extWt
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw.1 x
    obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
    have hTL := (mem_sdiff.1 hT).1
    have hxT : x ∉ T := fun h => hi1 (hx1 ▸ mem_image_of_mem φ h)
    refine mem_filter.2 ⟨mem_univ _, hxT, mem_sdiff.2 ⟨mem_blowUp.2 ⟨?_, ?_, ?_⟩, fun hin => ?_⟩⟩
    · rw [card_insert_of_notMem hxT, hL5 T hTL]
    · rw [image_insert, hx1, card_insert_of_notMem hi1, himg T hT]
    · rw [image_insert, hx1]
      exact hi2
    · refine absurd hx2 (not_lt.2 ?_)
      rcases eq_or_ne z x with rfl | hzx
      · have : L.memberSubfamily z = ∅ := by
          refine eq_empty_of_forall_notMem fun R hR => ?_
          rw [mem_memberSubfamily, hL, mem_memberSubfamily] at hR
          exact hR.1.2 (mem_insert_self _ _)
        rw [this]
        simpa [wt] using hκ0
      · exact hN.2 T z x hzx hTL (mem_memberSubfamily.2 ⟨hin, hxT⟩)
  have hsplit := wt_le_add_sdiff hw.1 L (L \ U)
  have hLU : wt w (L \ (L \ U)) ≤ 2 / 10 ^ 8 := by
    refine (wt_mono hw.1 fun T hT => ?_).trans hUw
    simp only [mem_sdiff, not_and, not_not] at hT
    exact hT.2 hT.1
  replace hsplit : wt w L ≤ wt w (L \ U) + 2 / 10 ^ 8 := by linarith
  clear hLU
  by_cases h2 : 2 ≤ I.card
  · left
    set Q := blowUp ((univ \ I).powersetCard 4) 4 φ with hQ
    have hQw : wt w Q ≤ 210 * (1 / 12 + 1 / 10 ^ 20) ^ 4 := by
      rw [hQ, wt_blowUp w φ 4 _ fun e he => (mem_powersetCard.1 he).2]
      refine (wt_le_of_le (c := 1 / 12 + 1 / 10 ^ 20) (partWt_nonneg hw.1 φ)
        (fun v => by linarith [(abs_le.1 (hb v)).2])
        fun e he => (mem_powersetCard.1 he).2).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h3 : (12 - I.card).choose 4 ≤ Nat.choose 10 4 := Nat.choose_le_choose 4 (by omega)
      have h4 : Nat.choose 10 4 = 210 := by decide
      rw [h4] at h3
      exact_mod_cast h3
    have hy : ∀ S ∈ (univ : Finset (Fin n)).powersetCard 4,
        (∏ v ∈ S, w v) * extWt w (L \ U) S ≤ if S ∈ Q then (∏ v ∈ S, w v) * (841 / 10000)
          else 0 := by
      intro S hS
      have hS4 := (mem_powersetCard.1 hS).2
      rcases (univ.filter fun u => u ∉ S ∧ insert u S ∈ L \ U).eq_empty_or_nonempty with
        he | ⟨a, ha⟩
      · unfold extWt
        rw [he, sum_empty, mul_zero]
        split_ifs
        · exact mul_nonneg (prod_nonneg fun v _ => hw.1 v) (by norm_num)
        · exact le_rfl
      · obtain ⟨-, ha1, ha2⟩ := mem_filter.1 ha
        have hSQ : S ∈ Q := by
          refine mem_blowUp.2 ⟨hS4, ?_, mem_powersetCard.2 ⟨fun j hj => ?_, ?_⟩⟩
          · rw [card_image_of_injOn ((hinj _ ha2).mono (coe_subset.2 (subset_insert _ _))), hS4]
          · obtain ⟨b, hb1, rfl⟩ := mem_image.1 hj
            exact mem_sdiff.2 ⟨mem_univ _, hout _ ha2 b (mem_insert_of_mem hb1)⟩
          · rw [card_image_of_injOn ((hinj _ ha2).mono (coe_subset.2 (subset_insert _ _))), hS4]
        rw [ite_eq_left hSQ]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun v _ => hw.1 v)
        unfold extWt
        rw [← sum_fiberwise _ φ]
        have hlink : ∀ u, u ∉ S → insert u S ∈ L \ U → insert z S ∈ H.memberSubfamily u := by
          intro u hu1 hu2
          have h3 := mem_memberSubfamily.1 (mem_sdiff.1 hu2).1
          rw [mem_insert, not_or] at h3
          refine mem_memberSubfamily.2 ⟨insert_comm z u S ▸ h3.1, ?_⟩
          rw [mem_insert, not_or]
          exact ⟨Ne.symm h3.2.1, hu1⟩
        have h3 : ∀ q ∈ (univ : Finset (Fin 12)),
            ∑ u ∈ univ.filter (fun u => u ∉ S ∧ insert u S ∈ L \ U) with φ u = q, w u ≤
              (if q = φ a then 1 / 12 + 1 / 10 ^ 20 else 0) + 51 / 10 ^ 6 := by
          intro q _
          split_ifs with hq
          · have h4 := (abs_le.1 (hb q)).2
            have h5 : ∑ u ∈ univ.filter (fun u => u ∉ S ∧ insert u S ∈ L \ U) with φ u = q, w u ≤
                partWt w φ q := sum_le_sum_of_subset_of_nonneg
                  (filter_subset_filter _ (subset_univ _)) fun u _ _ => hw.1 u
            linarith
          · have h4 := light_le hD hw hb (Ne.symm hq) hκ0
              (hgood _ ha2 a (mem_insert_self _ _))
            rw [zero_add]
            refine le_trans ?_ (h4.trans (by norm_num at hκ ⊢; linarith))
            refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hw.1 u
            simp only [mem_filter, mem_univ, true_and] at hu ⊢
            refine ⟨hu.2, hN.2 (insert z S) a u ?_ (hlink a ha1 ha2) (hlink u hu.1.1 hu.1.2)⟩
            rintro rfl
            exact hq hu.2.symm
        refine (sum_le_sum h3).trans ?_
        rw [sum_add_distrib, sum_ite_eq' univ (φ a), ite_eq_left (mem_univ _), sum_const, card_univ,
          Fintype.card_fin]
        norm_num
    have h5 := sum_wt_extWt w (F := L \ U) (k := 4) fun T hT => hL5 T (mem_sdiff.1 hT).1
    have h6 := sum_le_sum hy
    rw [h5, ← sum_filter, ← sum_mul] at h6
    have h7 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 4 with S ∈ Q, ∏ v ∈ S, w v ≤ wt w Q :=
      sum_le_sum_of_subset_of_nonneg (fun S hS => (mem_filter.1 hS).2)
        fun S _ _ => prod_nonneg fun v _ => hw.1 v
    norm_num at h6 hQw hsplit ⊢
    linarith
  · rcases (L \ U).eq_empty_or_nonempty with he | ⟨T, hT⟩
    · left
      have h3 : wt w (L \ U) = 0 := by rw [he]; simp [wt]
      norm_num at hsplit ⊢
      linarith
    · right
      obtain ⟨i, hi1, hi2⟩ := steiner_ext hD (himg T hT)
      have hiI := hdead T hT i hi1 hi2
      refine ⟨i, (wt_mono hw.1 fun R hR => ?_).trans (hUw.trans (by norm_num))⟩
      obtain ⟨hR1, hR2⟩ := mem_sdiff.1 hR
      by_contra hRU
      have hR3 := mem_sdiff.2 ⟨hR1, hRU⟩
      obtain ⟨j, hj1, hj2⟩ := steiner_ext hD (himg R hR3)
      have hjI := hdead R hR3 j hj1 hj2
      have hij : j = i := card_le_one.1 (by omega) j hjI i hiI
      rw [hij] at hj1 hj2
      exact hR2 (mem_blowUp.2 ⟨hL5 R hR1, himg R hR3, mem_memberSubfamily.2 ⟨hj2, hj1⟩⟩)

end Dichotomy

section Estimate

variable {n : ℕ}

private lemma blowUp_change {w : Fin n → ℝ} (hw : w ∈ simplex n) (φ ψ : Fin n → Fin 12) (r : ℕ)
    (E : Finset (Finset (Fin 12))) :
    wt w (blowUp E (r + 1) ψ \ blowUp E (r + 1) φ) ≤ ∑ a with ψ a ≠ φ a, w a := by
  have h5 : ∀ T ∈ blowUp E (r + 1) ψ \ blowUp E (r + 1) φ, T.card = r + 1 :=
    fun T hT => (mem_blowUp.1 (mem_sdiff.1 hT).1).1
  refine (wt_mono hw.1 fun T hT => ?_).trans
    ((touch_le w hw.1 (blowUp E (r + 1) ψ \ blowUp E (r + 1) φ)
      (univ.filter fun a => ψ a ≠ φ a)).trans (sum_le_sum fun a _ =>
        mul_le_of_le_one_right (hw.1 a) (wt_le_one hw.1 hw.2 r _ (member_card h5 a))))
  refine mem_filter.2 ⟨hT, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
  have h3 : T.image ψ = T.image φ := image_congr fun a ha => by
    have := hno a ha
    simpa using this
  refine h2 (mem_blowUp.2 ?_)
  rw [← h3]
  exact mem_blowUp.1 h1

private lemma sd_triangle {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) (F G K : Finset (Finset (Fin n))) :
    sd w F K ≤ sd w F G + (wt w (G \ K) + wt w (K \ G)) := by
  have h1 : F \ K ⊆ (F \ G) ∪ (G \ K) := by
    intro T; simp only [mem_union, mem_sdiff]; tauto
  have h2 : K \ F ⊆ (G \ F) ∪ (K \ G) := by
    intro T; simp only [mem_union, mem_sdiff]; tauto
  have h3 := (wt_mono hw h1).trans (wt_union_le hw _ _)
  have h4 := (wt_mono hw h2).trans (wt_union_le hw _ _)
  unfold sd
  linarith

/-- After relabelling a set of vertices of small total weight, every link is close to the expected
one, except at vertices of smaller degree. -/
private lemma exists_relabel {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {w : Fin n → ℝ} (hw : w ∈ simplex n) {φ : Fin n → Fin 12}
    (hb : ∀ i, |partWt w φ i - 1 / 12| ≤ 1 / 10 ^ 30)
    {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 10 ^ 9) (hN : Nice w H κ) (hd : sd w H (blowUp D 6 φ) ≤ 1 / 10 ^ 40) :
    ∃ ψ : Fin n → Fin 12, Bal w ψ ∧
      sd w H (blowUp D 6 ψ) ≤ 10 ^ 9 * sd w H (blowUp D 6 φ) ∧
      ∀ v, sd w (H.memberSubfamily v) (lk D ψ (ψ v)) ≤ 1 / 10 ^ 6 ∨
        wt w (H.memberSubfamily v) ≤ 66 / 12 ^ 5 - 1 / 10 ^ 7 := by
  classical
  have hb' : Bal w φ := fun i => (hb i).trans (by norm_num)
  have hd0 := sd_nonneg hw.1 H (blowUp D 6 φ)
  have hdich := vertex_dichotomy hD hw hb' hH hκ0 hκ hN (hd.trans (by norm_num))
  have hch : ∀ v, ∃ j, (sd w (H.memberSubfamily v) (lk D φ (φ v)) ≤ 1 / 10 ^ 7 → j = φ v) ∧
      (sd w (H.memberSubfamily v) (lk D φ j) ≤ 5 / 10 ^ 7 ∨
        wt w (H.memberSubfamily v) ≤ 66 / 12 ^ 5 - 1 / 10 ^ 7) := by
    intro v
    by_cases h1 : sd w (H.memberSubfamily v) (lk D φ (φ v)) ≤ 1 / 10 ^ 7
    · exact ⟨φ v, fun _ => rfl, Or.inl (h1.trans (by norm_num))⟩
    rcases hdich v with h2 | ⟨i, hi⟩
    · exact ⟨φ v, fun _ => rfl, Or.inr (h2.trans (by norm_num))⟩
    refine ⟨i, fun h => absurd h h1, ?_⟩
    by_cases h3 : wt w (H.memberSubfamily v) ≤ 66 / 12 ^ 5 - 1 / 10 ^ 7
    · exact Or.inr h3
    left
    have h4 := wt_sdiff_add_inter w (H.memberSubfamily v) (lk D φ i)
    have h5 := wt_sdiff_add_inter w (lk D φ i) (H.memberSubfamily v)
    rw [inter_comm] at h5
    have h6 := wt_lk_le hD hw.1 hb' i
    unfold sd
    push Not at h3
    norm_num at h3 h6 hi ⊢
    linarith
  choose ψ hψ1 hψ2 using hch
  have hC : ∑ a with ψ a ≠ φ a, w a ≤ 6 * 10 ^ 7 * sd w H (blowUp D 6 φ) := by
    have h1 := markov (s := univ) (w := w)
      (f := fun v => sd w (H.memberSubfamily v) (lk D φ (φ v))) (c := 1 / 10 ^ 7)
      (fun v _ => hw.1 v) (fun v _ => sd_nonneg hw.1 _ _) (by norm_num) (sum_sd_link D w φ hH).le
    refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hw.1 v).trans
      (h1.trans (le_of_eq (by ring)))
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra h2
    exact (mem_filter.1 hv).2 (hψ1 v (not_lt.1 h2))
  have hC' : ∑ a with φ a ≠ ψ a, w a ≤ 6 * 10 ^ 7 * sd w H (blowUp D 6 φ) := by
    simpa only [ne_comm] using hC
  refine ⟨ψ, fun i => ?_, ?_, fun v => ?_⟩
  · have h1 : ∀ α β : Fin n → Fin 12, partWt w α i ≤ partWt w β i + ∑ a with α a ≠ β a, w a := by
      intro α β
      unfold partWt
      rw [← sum_union_inter]
      refine (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hw.1 u).trans
        (le_add_of_nonneg_right (sum_nonneg fun u _ => hw.1 u))
      simp only [mem_filter, mem_univ, true_and, mem_union] at hu ⊢
      by_cases h : β u = i
      · exact Or.inl h
      · exact Or.inr fun h' => h (h' ▸ hu)
    have h2 := h1 φ ψ
    have h3 := h1 ψ φ
    have h4 := abs_le.1 (hb i)
    refine abs_le.2 ⟨?_, ?_⟩
    · norm_num at h4 hd ⊢
      linarith [h4.1]
    · norm_num at h4 hd ⊢
      linarith [h4.2]
  · have h1 := sd_triangle hw.1 H (blowUp D 6 φ) (blowUp D 6 ψ)
    have h2 := blowUp_change hw φ ψ 5 D
    have h3 := blowUp_change hw ψ φ 5 D
    linarith
  · rcases hψ2 v with h | h
    · left
      have h1 := sd_triangle hw.1 (H.memberSubfamily v) (lk D φ (ψ v)) (lk D ψ (ψ v))
      have h2 := blowUp_change hw φ ψ 4 (D.memberSubfamily (ψ v))
      have h3 := blowUp_change hw ψ φ 4 (D.memberSubfamily (ψ v))
      unfold lk at h1 h ⊢
      norm_num at h hd h1 h2 h3 hC hC' ⊢
      linarith
    · exact Or.inr h

private lemma wt_smul (c : ℝ) {m : ℕ} (x : Fin m → ℝ) {F : Finset (Finset (Fin m))} {k : ℕ}
    (hF : ∀ e ∈ F, e.card = k) : wt (fun v => c * x v) F = c ^ k * wt x F := by
  unfold wt
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_mul_distrib, prod_const, hF e he]

private lemma wt_steiner_le {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {x : Fin 12 → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ℝ} (hσ : ∑ i, x i = σ) :
    wt x D ≤ 11 / 12 ^ 5 * σ ^ 6 := by
  have h0 : 0 ≤ σ := hσ ▸ sum_nonneg fun i _ => hx i
  rcases h0.eq_or_lt with h | h
  · have h1 : ∀ i, x i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hx i).1
      (hσ.trans h.symm) i (mem_univ i)
    have h2 : wt x D = 0 := by
      refine sum_eq_zero fun e he => ?_
      have h3 : 0 < e.card := by rw [hD.1 e he]; norm_num
      obtain ⟨v, hv⟩ := card_pos.1 h3
      exact prod_eq_zero hv (h1 v)
    rw [h2]
    positivity
  · have h1 : (fun v => σ⁻¹ * x v) ∈ simplex 12 := by
      refine ⟨fun v => mul_nonneg (inv_nonneg.2 h0) (hx v), ?_⟩
      rw [← mul_sum, hσ, inv_mul_cancel₀ h.ne']
    have h2 := wt_le_of_sigmaFree hD.1 (steiner_sigmaFree hD) h1
    rw [wt_smul _ _ hD.1, inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
    linarith

/-- The local estimate around a balanced blow-up of a Steiner system. -/
private lemma local_estimate : ∃ c₀ > 0, ∀ (n : ℕ) (w : Fin n → ℝ), w ∈ simplex n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 6) → ∀ D, IsSteinerSystem 5 6 12 D →
    ∀ (φ : Fin n → Fin 12) (κ : ℝ), 0 ≤ κ → κ ≤ 1 / 10 ^ 9 → Nice w H κ →
    (∀ i, |partWt w φ i - 1 / 12| ≤ 1 / 10 ^ 30) → sd w H (blowUp D 6 φ) ≤ c₀ →
    ∃ ψ : Fin n → Fin 12,
      ((∀ v, 66 / 12 ^ 5 - 1 / 10 ^ 7 < wt w (H.memberSubfamily v)) →
        wt w H ≤ wt w (blowUp D 6 ψ)) ∧
      ∀ η, 11 / 12 ^ 5 - η ≤ wt w H → sd w H (blowUp D 6 ψ) ≤ 10 ^ 9 * η := by
  classical
  obtain ⟨c, hc, hproj⟩ := projection_bound 5 (1 / 24) (1 / 10 ^ 9) (by norm_num) (by norm_num)
  refine ⟨min (1 / 10 ^ 40) (c / 10 ^ 9), lt_min (by norm_num) (by positivity), ?_⟩
  intro n w hw H hH D hD φ κ hκ0 hκ hN hb hd
  have hd1 := hd.trans (min_le_left _ _)
  have hd2 := hd.trans (min_le_right _ _)
  obtain ⟨ψ, hbal, hsd, hlink⟩ := exists_relabel hD hw hb hH hκ0 hκ hN hd1
  refine ⟨ψ, ?_⟩
  set B := blowUp D 6 ψ with hB
  have hBu : ∀ e ∈ B, e.card = 6 := fun e he => (mem_blowUp.1 he).1
  have hsd1 : sd w H B ≤ c := by
    rw [le_div_iff₀ (by positivity)] at hd2
    linarith
  have hsd2 : sd w H B ≤ 1 / 10 ^ 31 := by
    norm_num at hd1 hsd ⊢
    linarith
  set A := univ.filter fun v => wt w (H.memberSubfamily v) ≤ 66 / 12 ^ 5 - 1 / 10 ^ 7 with hA
  set β := ∑ a ∈ A, w a with hβ
  have hβ0 : 0 ≤ β := sum_nonneg fun a _ => hw.1 a
  have hnt : ∀ F : Finset (Finset (Fin n)),
      wt w (F.filter fun T => ∃ a ∈ T, a ∈ A) + wt w (F.filter fun T => ¬ ∃ a ∈ T, a ∈ A) =
        wt w F := fun F => wt_filter_add w F _
  have htc : ∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = 6) →
      wt w (F.filter fun T => ∃ a ∈ T, a ∈ A) ≤ β := fun F hF =>
    (touch_le w hw.1 F A).trans (sum_le_sum fun a _ =>
      mul_le_of_le_one_right (hw.1 a) (wt_le_one hw.1 hw.2 5 _ (member_card hF a)))
  have htH : wt w (H.filter fun T => ∃ a ∈ T, a ∈ A) ≤ β * (66 / 12 ^ 5 - 1 / 10 ^ 7) := by
    refine (touch_le w hw.1 H A).trans ?_
    rw [hβ, sum_mul]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (mem_filter.1 ha).2 (hw.1 a)
  set M := (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) \ H with hM
  have hM0 := wt_nonneg hw.1 M
  have hBH : wt w (B \ H) ≤ wt w M + β := by
    have h1 := htc (B \ H) fun e he => hBu e (mem_sdiff.1 he).1
    have h2 := hnt (B \ H)
    have h3 : (B \ H).filter (fun T => ¬ ∃ a ∈ T, a ∈ A) = M := by
      ext T; simp only [hM, mem_filter, mem_sdiff]; tauto
    rw [h3] at h2
    linarith
  have hF : wt w ((H.filter fun T => ¬ ∃ a ∈ T, a ∈ A) \ B) ≤ 1 / 10 ^ 9 * wt w (B \ H) := by
    refine hproj n w hw (B \ H) _ (fun e he => hBu e (mem_sdiff.1 he).1)
      (fun e he => hH e (mem_filter.1 (mem_sdiff.1 he).1).1) (fun e he => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 he
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      refine ext_missing hD hw hbal hH hκ0 hκ hN (mem_sdiff.2 ⟨h3, h2⟩) fun v hv => ?_
      refine (hlink v).resolve_right fun h5 => h4 ⟨v, hv, mem_filter.2 ⟨mem_univ _, h5⟩⟩
    · have := wt_nonneg hw.1 (H \ B)
      unfold sd at hsd1
      linarith
  have hcommon : wt w (H.filter fun T => ¬ ∃ a ∈ T, a ∈ A) ≤
      wt w (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) - wt w M + 1 / 10 ^ 9 * (wt w M + β) := by
    have h1 := wt_sdiff_add_inter w (H.filter fun T => ¬ ∃ a ∈ T, a ∈ A) B
    have h2 := wt_sdiff_add_inter w (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) H
    have h3 : (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) ∩ H =
        (H.filter fun T => ¬ ∃ a ∈ T, a ∈ A) ∩ B := by
      ext T; simp only [mem_filter, mem_inter]; tauto
    rw [h3] at h2
    linarith
  have hHsplit := hnt H
  constructor
  · intro hdeg
    have hA0 : A = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      exact absurd (mem_filter.1 hv).2 (not_le.2 (hdeg v))
    have hβ1 : β = 0 := by rw [hβ, hA0, sum_empty]
    have h1 := wt_mono hw.1 (filter_subset (fun T => ¬ ∃ a ∈ T, a ∈ A) B)
    rw [hβ1] at hcommon htH
    linarith
  · intro η hη
    have hβs : β ≤ 1 / 10 ^ 20 := by
      have h1 := markov (s := univ) (w := w)
        (f := fun v => sd w (H.memberSubfamily v) (lk D ψ (ψ v))) (c := 1 / 10 ^ 8)
        (fun v _ => hw.1 v) (fun v _ => sd_nonneg hw.1 _ _) (by norm_num)
        (sum_sd_link D w ψ hH).le
      refine (sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hw.1 v).trans
        (h1.trans (by norm_num at hsd2 ⊢; linarith))
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 := (mem_filter.1 hv).2
      have h3 := wt_lk_ge hD hbal (ψ v)
      have h4 := wt_le_add_sdiff hw.1 (lk D ψ (ψ v)) (H.memberSubfamily v)
      have h5 := wt_nonneg hw.1 (H.memberSubfamily v \ lk D ψ (ψ v))
      unfold sd
      norm_num at h2 h3 ⊢
      linarith
    have hBnt : wt w (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) ≤ 11 / 12 ^ 5 * (1 - β) ^ 6 := by
      set w' : Fin n → ℝ := fun v => if v ∈ A then 0 else w v with hw'
      have h0 : ∀ v, 0 ≤ w' v := by
        intro v
        simp only [hw']
        split_ifs
        · exact le_rfl
        · exact hw.1 v
      have h1 : wt w (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) =
          wt w' (B.filter fun T => ¬ ∃ a ∈ T, a ∈ A) := by
        refine wt_congr fun e he v hv => ?_
        have h2 := (mem_filter.1 he).2
        push Not at h2
        simp only [hw']
        rw [ite_eq_right (h2 v hv)]
      have h2 : ∑ v, w' v = 1 - β := by
        have h3 := sum_filter_add_sum_filter_not univ (· ∈ A) w
        rw [hw.2, filter_univ_mem] at h3
        simp only [hw']
        rw [← h3, ← hβ, sum_ite, sum_const_zero]
        ring
      rw [h1]
      refine (wt_mono h0 (filter_subset _ _)).trans ?_
      rw [hB, wt_blowUp w' ψ 6 D hD.1]
      exact wt_steiner_le hD (partWt_nonneg h0 ψ) ((sum_partWt w' ψ).trans h2)
    have h6 : (1 - β) ^ 6 ≤ 1 - 6 * β + 15 * β ^ 2 := by
      have hβ1 : β ≤ 1 := hβs.trans (by norm_num)
      have h7 : 0 ≤ β ^ 3 * (20 - 15 * β + β ^ 2 * (6 - β)) :=
        mul_nonneg (pow_nonneg hβ0 3) (add_nonneg (by linarith)
          (mul_nonneg (sq_nonneg β) (by linarith)))
      linarith
    have h7 : β ^ 2 ≤ 1 / 10 ^ 20 * β := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hβs hβ0
    have h8 := wt_nonneg hw.1 (H \ B)
    have h9 : wt w (H \ B) ≤ 1 / 10 ^ 9 * (wt w M + β) + β := by
      have k1 : H \ B ⊆ ((H.filter fun T => ¬ ∃ a ∈ T, a ∈ A) \ B) ∪
          (H.filter fun T => ∃ a ∈ T, a ∈ A) := by
        intro T
        simp only [mem_union, mem_sdiff, mem_filter]
        tauto
      have k2 := (wt_mono hw.1 k1).trans (wt_union_le hw.1 _ _)
      have k3 := htc H hH
      linarith
    unfold sd
    norm_num at h6 h7 h9 hβs htH hcommon hη hBnt hHsplit hBH ⊢
    linarith

end Estimate

section Stability

open Filter Topology

variable {n : ℕ}

private lemma continuous_sd (F G : Finset (Finset (Fin n))) :
    Continuous fun w : Fin n → ℝ => sd w F G :=
  (continuous_wt _).add (continuous_wt _)

/-- A `SigmaFree` `6`-uniform family with pairwise covered positive-weight support of size twelve
and no uncovered `5`-set agrees with a blow-up of a Steiner system on that support (`sd = 0`). -/
private lemma exists_steiner_of_clique {H : Finset (Finset (Fin n))} (hH : ∀ e ∈ H, e.card = 6)
    (hS : SigmaFree H) {w : Fin n → ℝ} {s : Finset (Fin n)}
    (hs : ∀ v, v ∈ s → 0 < w v) (hs' : ∀ v, v ∉ s → w v = 0)
    (hcl : ∀ a b, a ≠ b → 0 < w a → 0 < w b → ∃ e ∈ H, a ∈ e ∧ b ∈ e)
    (h12 : s.card = 12) (hun : uncov H s = ∅) :
    ∃ D, IsSteinerSystem 5 6 12 D ∧ ∃ φ : Fin n → Fin 12, sd w H (blowUp D 6 φ) = 0 := by
  classical
  set f : Fin 12 → Fin n := ⇑(s.orderEmbOfFin h12) with hf
  have hfi : Function.Injective f := (s.orderEmbOfFin h12).injective
  have hfs : ∀ i, f i ∈ s := fun i => s.orderEmbOfFin_mem h12 i
  have hfr : ∀ v ∈ s, ∃ i, f i = v := by
    intro v hv
    have h1 : v ∈ Set.range (s.orderEmbOfFin h12) := by
      rw [range_orderEmbOfFin]
      exact hv
    exact h1
  set D : Finset (Finset (Fin 12)) := univ.filter fun B => B.image f ∈ H with hD
  have hDm : ∀ B, B ∈ D ↔ B.image f ∈ H := fun B => by simp [hD]
  have hDu : ∀ B ∈ D, B.card = 6 := fun B hB => by
    rw [← card_image_of_injective B hfi]
    exact hH _ ((hDm B).1 hB)
  have hDS : IsSteinerSystem 5 6 12 D := by
    refine ⟨hDu, fun T hT => ?_⟩
    have h1 : T.image f ∉ uncov H s := by rw [hun]; exact notMem_empty _
    have h2 : T.image f ∈ s.powersetCard 5 := by
      refine mem_powersetCard.2 ⟨fun v hv => ?_, by rw [card_image_of_injective T hfi, hT]⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact hfs i
    simp only [uncov, mem_filter, h2, true_and, not_forall, not_not] at h1
    obtain ⟨a, ha1, ha2, ha3⟩ := h1
    obtain ⟨i, rfl⟩ := hfr a ha1
    refine ⟨insert i T, ⟨(hDm _).2 (by rwa [image_insert]), subset_insert _ _⟩, ?_⟩
    rintro B ⟨hB1, hB2⟩
    obtain ⟨j, hj⟩ : ∃ j, B \ T = {j} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hB2, hDu B hB1, hT])
    have hj1 : j ∈ B \ T := hj ▸ mem_singleton_self j
    have hB : B = insert j T := by
      rw [← sdiff_union_of_subset hB2, hj, insert_eq]
    rw [hB]
    by_contra hne
    have hij : f i ≠ f j := fun h => hne (by rw [hfi h])
    obtain ⟨e, he1, he2, he3⟩ := hcl _ _ hij (hs _ (hfs i)) (hs _ (hfs j))
    have hj2 : f j ∉ T.image f := by
      rw [mem_image]
      rintro ⟨k, hk, hk'⟩
      exact (mem_sdiff.1 hj1).2 (hfi hk' ▸ hk)
    have hj3 : insert (f j) (T.image f) ∈ H := by
      rw [← image_insert, ← hB]
      exact (hDm B).1 hB1
    exact hS _ _ _ e hij ha2 hj2 ha3 hj3 he1 he2 he3
  refine ⟨D, hDS, Function.invFun f, ?_⟩
  have hinv : ∀ v ∈ s, f (Function.invFun f v) = v := fun v hv => Function.invFun_eq (hfr v hv)
  have key : ∀ T ⊆ s, (T ∈ H ↔ T ∈ blowUp D 6 (Function.invFun f)) := by
    intro T hT
    have h1 : (T.image (Function.invFun f)).image f = T := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := T)]
      exact image_congr fun v hv => hinv v (hT hv)
    have h2 : (T.image (Function.invFun f)).card = T.card := by
      conv_rhs => rw [← h1, card_image_of_injective _ hfi]
    rw [mem_blowUp, hDm, h1, h2]
    exact ⟨fun h => ⟨hH T h, hH T h, h⟩, fun h => h.2.2⟩
  have h0 : ∀ T, ¬ T ⊆ s → ∏ v ∈ T, w v = 0 := by
    intro T hT
    obtain ⟨v, hv1, hv2⟩ := not_subset.1 hT
    exact prod_eq_zero hv1 (hs' v hv2)
  unfold sd wt
  rw [sum_eq_zero, sum_eq_zero, add_zero]
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
    exact h0 T fun h => h2 ((key T h).2 h1)
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
    exact h0 T fun h => h2 ((key T h).1 h1)

/-- Stability: a family without the strong triangle and with nearly maximal weight is close to a
blow-up of a Steiner system. -/
private lemma sigma_stability {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (n : ℕ) (w : Fin n → ℝ), w ∈ simplex n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 6) → SigmaFree H →
      11 / 12 ^ 5 - η ≤ wt w H →
        ∃ D, IsSteinerSystem 5 6 12 D ∧ ∃ φ : Fin n → Fin 12, sd w H (blowUp D 6 φ) ≤ δ := by
  classical
  obtain ⟨c₀, hc₀, hloc⟩ := local_estimate
  obtain ⟨η₁, hη₁, hbal⟩ := steiner_stability (δ := 1 / 10 ^ 30) (by norm_num)
  set δ₀ := min (min δ c₀) (η₁ / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hδ hc₀) (by positivity)
  have k1 : δ₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : δ₀ ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : δ₀ ≤ η₁ / 2 := min_le_right _ _
  set η := min (min (η₁ / 2) (δ₀ / (2 * 10 ^ 9))) (1 / 10 ^ 13) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have l1 : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : η ≤ δ₀ / (2 * 10 ^ 9) := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : η ≤ 1 / 10 ^ 13 := min_le_right _ _
  refine ⟨η, hη0, fun n w hw H hH hS hwt => ?_⟩
  by_contra hcon
  push Not at hcon
  have gap : ∀ u ∈ simplex n, 11 / 12 ^ 5 - η ≤ wt u H →
      ∀ D, IsSteinerSystem 5 6 12 D → ∀ φ : Fin n → Fin 12, sd u H (blowUp D 6 φ) ≤ δ₀ →
        ∃ ψ : Fin n → Fin 12, sd u H (blowUp D 6 ψ) ≤ δ₀ / 2 := by
    intro u hu huH D hD φ hd
    have hNice : Nice u H 0 := by
      have h1 : ∀ S a b, a ≠ b → S ∈ H.memberSubfamily a → S ∈ H.memberSubfamily b →
          ∀ e ∈ H, a ∈ e → b ∉ e := by
        intro S a b hab ha hb e he hae
        rw [mem_memberSubfamily] at ha hb
        exact hS S a b e hab ha.2 hb.2 ha.1 hb.1 he hae
      refine ⟨fun a b hab hlt e he hae => ?_, fun S a b hab ha hb => ?_⟩
      · rcases (H.memberSubfamily a ∩ H.memberSubfamily b).eq_empty_or_nonempty with h | ⟨S, hS'⟩
        · rw [h] at hlt
          simp [wt] at hlt
        · obtain ⟨h2, h3⟩ := mem_inter.1 hS'
          exact h1 S a b hab h2 h3 e he hae
      · have : (H.memberSubfamily a).memberSubfamily b = ∅ := by
          refine eq_empty_of_forall_notMem fun Q hQ => ?_
          simp only [mem_memberSubfamily] at hQ
          exact h1 S a b hab ha hb _ hQ.1.1 (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _))
        rw [this]
        simp [wt]
    have hx : partWt u φ ∈ simplex 12 :=
      ⟨partWt_nonneg hu.1 φ, (sum_partWt u φ).trans hu.2⟩
    have hB : 11 / 12 ^ 5 - η₁ ≤ wt (partWt u φ) D := by
      rw [← wt_blowUp u φ 6 D hD.1]
      have h1 := wt_le_add_sdiff hu.1 H (blowUp D 6 φ)
      have h2 := wt_nonneg hu.1 (blowUp D 6 φ \ H)
      unfold sd at hd
      linarith
    obtain ⟨ψ, -, hψ⟩ := hloc n u hu H hH D hD φ 0 le_rfl (by norm_num) hNice
      (hbal D hD _ hx hB) (hd.trans k2)
    refine ⟨ψ, (hψ η huH).trans ?_⟩
    rw [le_div_iff₀ (by positivity)] at l2
    linarith
  set Z : Set (Fin n → ℝ) := simplex n ∩ ({u | 11 / 12 ^ 5 - η ≤ wt u H} ∩
    ⋂ D : Finset (Finset (Fin 12)), ⋂ _ : IsSteinerSystem 5 6 12 D, ⋂ φ : Fin n → Fin 12,
      {u | δ₀ ≤ sd u H (blowUp D 6 φ)}) with hZ
  have hZm : ∀ u, u ∈ Z ↔ u ∈ simplex n ∧ 11 / 12 ^ 5 - η ≤ wt u H ∧
      ∀ D, IsSteinerSystem 5 6 12 D → ∀ φ : Fin n → Fin 12, δ₀ ≤ sd u H (blowUp D 6 φ) := by
    intro u
    simp only [hZ, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have hZc : IsClosed Z := by
    refine (isCompact_simplex n).isClosed.inter ((isClosed_le continuous_const
      (continuous_wt H)).inter ?_)
    exact isClosed_iInter fun D => isClosed_iInter fun _ => isClosed_iInter fun φ =>
      isClosed_le continuous_const (continuous_sd _ _)
  have hne : Z.Nonempty :=
    ⟨w, (hZm w).2 ⟨hw, hwt, fun D hD φ => k1.trans (hcon D hD φ).le⟩⟩
  have hup : ∀ u ∈ Z, ∀ᶠ u' in 𝓝 u, u' ∈ simplex n → wt u H ≤ wt u' H → u' ∈ Z := by
    intro u hu
    obtain ⟨-, hu2, hu3⟩ := (hZm u).1 hu
    have h1 : ∀ᶠ u' in 𝓝 u, ∀ D : Finset (Finset (Fin 12)), ∀ φ : Fin n → Fin 12,
        IsSteinerSystem 5 6 12 D → δ₀ / 2 < sd u' H (blowUp D 6 φ) := by
      refine eventually_all.2 fun D => eventually_all.2 fun φ => ?_
      by_cases hD : IsSteinerSystem 5 6 12 D
      · have h2 : δ₀ / 2 < sd u H (blowUp D 6 φ) := by linarith [hu3 D hD φ]
        filter_upwards [((continuous_sd H (blowUp D 6 φ)).tendsto u).eventually_const_lt h2]
          with u' h3 _ using h3
      · exact Eventually.of_forall fun _ h => absurd h hD
    filter_upwards [h1] with u' h2 h3 h4
    refine (hZm u').2 ⟨h3, hu2.trans h4, fun D hD φ => ?_⟩
    by_contra h5
    obtain ⟨ψ, hψ⟩ := gap u' h3 (hu2.trans h4) D hD φ (not_le.1 h5).le
    linarith [h2 D ψ hD]
  obtain ⟨u, huZ, -, hk, hcl⟩ := exists_clique_max hH hZc (fun u hu => ((hZm u).1 hu).1) hne hup
  obtain ⟨hu1, hu2, hu3⟩ := (hZm u).1 huZ
  obtain ⟨h12, hun, -⟩ := (clique_analysis hH hS hu1 (s := univ.filter fun v => 0 < u v)
    (by simp) hk hcl).2 (by linarith)
  obtain ⟨D, hD, φ, h0⟩ := exists_steiner_of_clique hH hS (w := u)
    (fun v hv => (mem_filter.1 hv).2)
    (fun v hv => le_antisymm (not_lt.1 fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)) (hu1.1 v))
    hcl h12 hun
  linarith [hu3 D hD φ]

end Stability

section Finite

variable {n : ℕ}

private lemma tfree_contra {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = 6)
    (hT : ¬ ContainsGeneralizedTriangle 6 G) {S e : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (ha : S ∈ G.memberSubfamily a) (hb : S ∈ G.memberSubfamily b) (he : e ∈ G) (hae : a ∈ e)
    (hbe : b ∈ e) (hd : Disjoint e S) : False := by
  have hS := member_card hG a S ha
  rw [mem_memberSubfamily] at ha hb
  have h1 : insert a S ∩ insert b S = S := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact h'.resolve_left hab
      · exact h
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  refine hT ⟨insert a S, ha.1, insert b S, hb.1, e, he, by rw [h1, hS], fun x hx => ?_, ?_⟩
  · rw [mem_symmDiff, mem_insert, mem_insert] at hx
    rcases hx with ⟨rfl | h, h'⟩ | ⟨rfl | h, h'⟩
    · exact hae
    · exact absurd (Or.inr h) h'
    · exact hbe
    · exact absurd (Or.inr h) h'
  · rw [h1]
    exact hd

private lemma exists_disjoint {w : Fin n → ℝ} (hw : w ∈ simplex n) {κ : ℝ} (hκ : ∀ v, 6 * w v ≤ κ)
    {F : Finset (Finset (Fin n))} {k : ℕ} (hF : ∀ e ∈ F, e.card = k + 1) {X : Finset (Fin n)}
    (hX : X.card ≤ 6) (hκ0 : 0 ≤ κ) (hlt : κ < wt w F) : ∃ Q ∈ F, Disjoint Q X := by
  by_contra hno
  push Not at hno
  have h1 : F.filter (fun T => ∃ a ∈ T, a ∈ X) = F := by
    refine filter_true_of_mem fun T hT => ?_
    exact not_disjoint_iff.1 (hno T hT)
  have h2 := touch_le w hw.1 F X
  rw [h1] at h2
  have h3 : ∑ a ∈ X, w a * wt w (F.memberSubfamily a) ≤ X.card • (κ / 6) :=
    sum_le_card_nsmul _ _ _ fun a _ =>
      (mul_le_of_le_one_right (hw.1 a) (wt_le_one hw.1 hw.2 k _ (member_card hF a))).trans
        (by linarith [hκ a])
  rw [nsmul_eq_mul] at h3
  have h4 : (X.card : ℝ) ≤ 6 := by exact_mod_cast hX
  have h5 : (X.card : ℝ) * (κ / 6) ≤ 6 * (κ / 6) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

private lemma nice_of_tfree {w : Fin n → ℝ} (hw : w ∈ simplex n) {κ : ℝ} (hκ : ∀ v, 6 * w v ≤ κ)
    (hκ0 : 0 ≤ κ) {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = 6)
    (hT : ¬ ContainsGeneralizedTriangle 6 G) : Nice w G κ := by
  refine ⟨fun a b hab hlt e he hae hbe => ?_, fun S a b hab ha hb => ?_⟩
  · obtain ⟨S, hS, hd⟩ := exists_disjoint hw hκ (k := 4) (X := e)
      (fun T hT => member_card hG a T (mem_inter.1 hT).1) (hG e he).le hκ0 hlt
    exact tfree_contra hG hT hab (mem_inter.1 hS).1 (mem_inter.1 hS).2 he hae hbe hd.symm
  · by_contra hlt
    obtain ⟨Q, hQ, hd⟩ := exists_disjoint hw hκ (k := 3) (X := S)
      (member_card (member_card hG a) b) (by rw [member_card hG a S ha]; norm_num) hκ0
      (not_le.1 hlt)
    simp only [mem_memberSubfamily] at hQ
    refine tfree_contra hG hT hab ha hb hQ.1.1 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) ?_
    rw [mem_memberSubfamily] at ha hb
    exact disjoint_insert_left.2 ⟨ha.2, disjoint_insert_left.2 ⟨hb.2, hd⟩⟩

/-- Removing the edges that contain a pair of small codegree leaves a family without the strong
triangle. -/
private lemma exists_clean {w : Fin n → ℝ} (hw : w ∈ simplex n) {κ : ℝ} (hκ0 : 0 ≤ κ)
    {G : Finset (Finset (Fin n))} (hN : Nice w G κ) :
    ∃ G' ⊆ G, SigmaFree G' ∧ wt w (G \ G') ≤ κ := by
  classical
  set lt : Fin n → Finset (Fin n) := fun a => univ.filter fun b =>
    wt w ((G.memberSubfamily a).memberSubfamily b) ≤ κ with hlt
  set K := G.filter fun e => ∃ a ∈ e, ∃ b ∈ e.erase a, b ∈ lt a with hK
  refine ⟨G \ K, sdiff_subset, ?_, ?_⟩
  · intro T a b e hab ha hb h1 h2 he hae hbe
    refine (mem_sdiff.1 he).2 (mem_filter.2 ⟨(mem_sdiff.1 he).1, a, hae, b,
      mem_erase.2 ⟨hab.symm, hbe⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
    exact hN.2 T a b hab (mem_memberSubfamily.2 ⟨(mem_sdiff.1 h1).1, ha⟩)
      (mem_memberSubfamily.2 ⟨(mem_sdiff.1 h2).1, hb⟩)
  · rw [sdiff_sdiff_right_self, Finset.inter_eq_right.2 (filter_subset _ _)]
    have h1 : ∀ a, wt w ((G.memberSubfamily a).filter fun T => ∃ b ∈ T, b ∈ lt a) ≤ κ := by
      intro a
      refine (touch_le w hw.1 _ (lt a)).trans ?_
      refine (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (mem_filter.1 hb).2
        (hw.1 b)).trans ?_
      rw [← sum_mul]
      refine mul_le_of_le_one_left hκ0 ?_
      rw [← hw.2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hw.1 b
    have h2 : wt w K ≤ ∑ a, w a *
        wt w ((K.filter fun e => ∃ b ∈ e.erase a, b ∈ lt a).memberSubfamily a) := by
      simp_rw [mul_wt_member, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun T hT => ?_
      have h0 : 0 ≤ ∏ v ∈ T, w v := prod_nonneg fun v _ => hw.1 v
      obtain ⟨-, a, ha, hb⟩ := mem_filter.1 hT
      refine le_trans ?_ (single_le_sum (fun a _ => ?_) (mem_univ a))
      · rw [ite_eq_left hb, ite_eq_left ha]
      · split_ifs <;> first | exact h0 | exact le_rfl
    refine h2.trans ((sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      ((wt_mono hw.1 fun T hT => ?_).trans (h1 a)) (hw.1 a)).trans ?_)
    · obtain ⟨h3, h4⟩ := mem_memberSubfamily.1 hT
      obtain ⟨h5, h6⟩ := mem_filter.1 h3
      rw [erase_insert h4] at h6
      exact mem_filter.2 ⟨mem_memberSubfamily.2 ⟨(mem_filter.1 h5).1, h4⟩, h6⟩
    · rw [← sum_mul, hw.2, one_mul]

/-- The uniform weighting. -/
private noncomputable def unif (n : ℕ) : Fin n → ℝ := fun _ => 1 / n

private lemma unif_mem (hn : 0 < n) : unif n ∈ simplex n := by
  have : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun v => by unfold unif; positivity, ?_⟩
  unfold unif
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma wt_unif {F : Finset (Finset (Fin n))} {k : ℕ} (hF : ∀ e ∈ F, e.card = k) :
    wt (unif n) F = F.card * (1 / n) ^ k := by
  unfold wt unif
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he => by rw [prod_const, hF e he]

/-- Large nearly extremal families of large minimum degree are no larger than a blow-up. -/
private lemma finite_main : ∃ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 6) → ¬ ContainsGeneralizedTriangle 6 G →
    11 / 12 ^ 5 - η ≤ wt (unif n) G →
    (∀ v, 66 / 12 ^ 5 - 1 / 10 ^ 7 < wt (unif n) (G.memberSubfamily v)) →
    ∃ D, IsSteinerSystem 5 6 12 D ∧ ∃ φ : Fin n → Fin 12, G.card ≤ (blowUp D 6 φ).card := by
  obtain ⟨c₀, hc₀, hloc⟩ := local_estimate
  obtain ⟨η₁, hη₁, hbal⟩ := steiner_stability (δ := 1 / 10 ^ 30) (by norm_num)
  obtain ⟨η₂, hη₂, hstab⟩ := sigma_stability (δ := min (c₀ / 2) (η₁ / 4)) (by positivity)
  set κ₀ := min (min (1 / 10 ^ 9) (η₂ / 2)) (min (c₀ / 2) (η₁ / 4)) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  have k1 : κ₀ ≤ 1 / 10 ^ 9 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ₀ ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ₀ ≤ c₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : κ₀ ≤ η₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (η₂ / 2) (η₁ / 4), by positivity, ⌈6 / κ₀⌉₊ + 1, fun n hn G hG hT hwt hdeg => ?_⟩
  have hn0 : 0 < n := by omega
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hw := unif_mem hn0
  have hκ : (6 : ℝ) / n ≤ κ₀ := by
    have h1 : (6 : ℝ) / κ₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    rw [div_le_iff₀ hκ₀0] at h1
    rw [div_le_iff₀ hn1]
    linarith
  have hN : Nice (unif n) G κ₀ := nice_of_tfree hw
    (fun v => by unfold unif; rw [mul_one_div]; exact hκ) hκ₀0.le hG hT
  obtain ⟨G', hG', hS, hsmall⟩ := exists_clean hw hκ₀0.le hN
  have h1 := wt_le_add_sdiff hw.1 G G'
  have h2 := min_le_left (η₂ / 2) (η₁ / 4)
  have h3 := min_le_right (η₂ / 2) (η₁ / 4)
  obtain ⟨D, hD, φ, hφ⟩ := hstab n _ hw G' (fun e he => hG e (hG' he)) hS (by linarith)
  have h4 := hφ.trans (min_le_left _ _)
  have h5 := hφ.trans (min_le_right _ _)
  have h6 : sd (unif n) G (blowUp D 6 φ) ≤ κ₀ + sd (unif n) G' (blowUp D 6 φ) := by
    have h7 := sd_triangle hw.1 G G' (blowUp D 6 φ)
    have h8 : sd (unif n) G G' ≤ κ₀ := by
      unfold sd
      rw [sdiff_eq_empty_iff_subset.2 hG']
      simpa [wt] using hsmall
    exact h7.trans (add_le_add_left h8 _)
  have hx : partWt (unif n) φ ∈ simplex 12 :=
    ⟨partWt_nonneg hw.1 φ, (sum_partWt _ φ).trans hw.2⟩
  have hB : 11 / 12 ^ 5 - η₁ ≤ wt (partWt (unif n) φ) D := by
    rw [← wt_blowUp _ φ 6 D hD.1]
    have h7 := wt_le_add_sdiff hw.1 G (blowUp D 6 φ)
    have h8 := wt_nonneg hw.1 (blowUp D 6 φ \ G)
    have h9 : wt (unif n) (G \ blowUp D 6 φ) ≤ sd (unif n) G (blowUp D 6 φ) :=
      le_add_of_nonneg_right h8
    linarith
  obtain ⟨ψ, hψ, -⟩ := hloc n _ hw G hG D hD φ κ₀ hκ₀0.le k1 hN (hbal D hD _ hx hB) (by linarith)
  refine ⟨D, hD, ψ, ?_⟩
  have h7 := hψ hdeg
  rw [wt_unif hG, wt_unif fun e he => (mem_blowUp.1 he).1] at h7
  exact_mod_cast le_of_mul_le_mul_right h7 (by positivity)

end Finite

section Existence

/-- Bit mask of a subset of the twelve points. -/
private def mask (B : Finset (Fin 12)) : ℕ := ∑ i ∈ B, 2 ^ (i : ℕ)

/-- The characteristic number of the set of masks of the blocks of a Steiner system. -/
private def codeNat : ℕ :=
  0x08000000000000000400000000008000008000000000000020000000000000000000000000000000 * 2 ^ 0 +
  0x00400800000000000000000080000000001000080200000000002000400000000000400000800000 * 2 ^ 320 +
  0x00040000002008000002000004002000100000800000000000000020100800000200400000000000 * 2 ^ 640 +
  0x00021000004000000000080020000000000000800800000040000000000000000000010000000040 * 2 ^ 960 +
  0x00082000000000000000000000000420010000400008000000040200100000000020000000008000 * 2 ^ 1280 +
  0x00000010000000080000040002400000000000040000020000100000040000800100000000204000 * 2 ^ 1600 +
  0x10000000080000000008000040000000000080000000000000000000000100000000000200001000 * 2 ^ 1920 +
  0x00000000000410000002040000000080010000200000080000400000200000000000024000200000 * 2 ^ 2240 +
  0x00000200000840000001000000000400000000080040200000001000020000800420000000000000 * 2 ^ 2560 +
  0x00100400000020000200000000800000000000000000000200000010010000000000000400100000 * 2 ^ 2880 +
  0x00000000001002000000000000020040000010080400000000000000010000080004002000004000 * 2 ^ 3200 +
  0x00000000000000100000010000020000000000020004000000000040100008000000000100000000 * 2 ^ 3520 +
  0x400000000000001000001000000000020 * 2 ^ 3840

/-- An explicit Steiner system with 132 blocks. -/
private def steinerD : Finset (Finset (Fin 12)) :=
  (univ.powersetCard 6).filter fun B => codeNat.testBit (mask B) = true

private lemma tuple_check : ∀ a b : Fin 12, a < b → ∀ c : Fin 12, b < c → ∀ d : Fin 12, c < d →
    ∀ e : Fin 12, d < e → ∃ i : Fin 12, (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e ∧
      codeNat.testBit (2 ^ i.val + (2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val + 2 ^ e.val)) =
        true) ∧ ∀ j : Fin 12, (j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d ∧ j ≠ e ∧
      codeNat.testBit (2 ^ j.val + (2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val + 2 ^ e.val)) =
        true) → j = i := by
  decide +kernel

private lemma steinerD_check (T : Finset (Fin 12)) (hT : T.card = 5) :
    ∃ i, ∀ j, (j ∉ T ∧ codeNat.testBit (mask (insert j T)) = true) ↔ j = i := by
  set f := T.orderEmbOfFin hT with hf
  have hlt : ∀ x y : Fin 5, x < y → f x < f y := fun x y h => f.strictMono h
  have hTf : T = univ.image f := by
    apply coe_injective
    rw [coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
  have hm : mask T = 2 ^ (f 0).val + 2 ^ (f 1).val + 2 ^ (f 2).val + 2 ^ (f 3).val +
      2 ^ (f 4).val := by
    unfold mask
    rw [hTf, sum_image fun x _ y _ h => f.injective h, Fin.sum_univ_five]
  have hmem : ∀ j, j ∉ T ↔ j ≠ f 0 ∧ j ≠ f 1 ∧ j ≠ f 2 ∧ j ≠ f 3 ∧ j ≠ f 4 := by
    intro j
    rw [hTf, mem_image]
    simp only [mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero, not_or, ne_comm]
    simp [Fin.ext_iff]
  obtain ⟨i, hi1, hi2⟩ := tuple_check (f 0) (f 1) (hlt _ _ (by decide)) (f 2)
    (hlt _ _ (by decide)) (f 3) (hlt _ _ (by decide)) (f 4) (hlt _ _ (by decide))
  have key : ∀ j, (j ∉ T ∧ codeNat.testBit (mask (insert j T)) = true) ↔
      (j ≠ f 0 ∧ j ≠ f 1 ∧ j ≠ f 2 ∧ j ≠ f 3 ∧ j ≠ f 4 ∧ codeNat.testBit (2 ^ j.val +
        (2 ^ (f 0).val + 2 ^ (f 1).val + 2 ^ (f 2).val + 2 ^ (f 3).val + 2 ^ (f 4).val)) =
          true) := by
    intro j
    by_cases hj : j ∈ T
    · have := hmem j
      tauto
    · have h1 : mask (insert j T) = 2 ^ j.val + mask T := sum_insert hj
      rw [h1, hm]
      have := hmem j
      tauto
  refine ⟨i, fun j => ?_⟩
  rw [key]
  exact ⟨hi2 j, fun h => h ▸ hi1⟩

private lemma steinerD_isSteiner : IsSteinerSystem 5 6 12 steinerD := by
  refine ⟨fun e he => (mem_powersetCard.1 (mem_filter.1 he).1).2, fun T hT => ?_⟩
  obtain ⟨i, h1⟩ := steinerD_check T hT
  have h2 := (h1 i).2 rfl
  refine ⟨insert i T, ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, h2.2⟩,
    subset_insert _ _⟩, ?_⟩
  · rw [card_insert_of_notMem h2.1, hT]
  · rintro B ⟨hB1, hB2⟩
    obtain ⟨hB3, hB4⟩ := mem_filter.1 hB1
    obtain ⟨j, hj⟩ : ∃ j, B \ T = {j} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hB2, (mem_powersetCard.1 hB3).2, hT])
    have hj1 : j ∈ B \ T := hj ▸ mem_singleton_self j
    have hB : B = insert j T := by
      rw [← sdiff_union_of_subset hB2, hj, insert_eq]
    rw [hB] at hB4 ⊢
    rw [(h1 j).1 ⟨(mem_sdiff.1 hj1).2, hB4⟩]

end Existence


section Extremal

variable {n : ℕ}

private lemma blowUp_tfree {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (φ : Fin n → Fin 12) : ¬ ContainsGeneralizedTriangle 6 (blowUp D 6 φ) := by
  rintro ⟨D₁, h1, D₂, h2, D₃, h3, hc, hs, -⟩
  obtain ⟨c1, i1, d1⟩ := mem_blowUp.1 h1
  obtain ⟨c2, i2, d2⟩ := mem_blowUp.1 h2
  obtain ⟨c3, i3, d3⟩ := mem_blowUp.1 h3
  obtain ⟨a, ha⟩ : ∃ a, D₁ \ D₂ = {a} := card_eq_one.1 (by
    have := card_sdiff_add_card_inter D₁ D₂; omega)
  obtain ⟨b, hb⟩ : ∃ b, D₂ \ D₁ = {b} := card_eq_one.1 (by
    have := card_sdiff_add_card_inter D₂ D₁; rw [inter_comm] at this; omega)
  have ha1 : a ∈ D₁ \ D₂ := ha ▸ mem_singleton_self a
  have hb1 : b ∈ D₂ \ D₁ := hb ▸ mem_singleton_self b
  have e1 : D₁ = insert a (D₁ ∩ D₂) := by
    rw [insert_eq, ← ha, sdiff_union_inter]
  have e2 : D₂ = insert b (D₁ ∩ D₂) := by
    rw [insert_eq, ← hb, inter_comm, sdiff_union_inter]
  have k1 : φ a ∉ (D₁ ∩ D₂).image φ := by
    intro h
    rw [e1, image_insert, insert_eq_of_mem h] at i1
    have : ((D₁ ∩ D₂).image φ).card ≤ (D₁ ∩ D₂).card := card_image_le
    omega
  have k2 : φ b ∉ (D₁ ∩ D₂).image φ := by
    intro h
    rw [e2, image_insert, insert_eq_of_mem h] at i2
    have : ((D₁ ∩ D₂).image φ).card ≤ (D₁ ∩ D₂).card := card_image_le
    omega
  have hab : φ a = φ b := by
    rw [e1, image_insert] at d1
    rw [e2, image_insert] at d2
    exact steiner_ext_unique hD k1 d1 d2
  have hinj : Set.InjOn φ D₃ := card_image_iff.1 (by rw [i3, c3])
  have : a = b := hinj (hs (mem_symmDiff.2 (Or.inl (mem_sdiff.1 ha1))))
    (hs (mem_symmDiff.2 (Or.inr (mem_sdiff.1 hb1)))) hab
  rw [this] at ha1
  exact (mem_sdiff.1 hb1).2 (mem_sdiff.1 ha1).1

private lemma bdd_turan (n : ℕ) : BddAbove {m | ∃ G : Finset (Finset (Fin n)),
    SetFamily.IsUniform G 6 ∧ ¬ ContainsGeneralizedTriangle 6 G ∧ G.card = m} := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro m ⟨G, -, -, rfl⟩
  exact card_le_univ G

private lemma card_le_turan {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, e.card = 6)
    (hT : ¬ ContainsGeneralizedTriangle 6 G) : G.card ≤ generalizedTriangleTuranNumber 6 n :=
  le_csSup (bdd_turan n) ⟨G, hG, hT, rfl⟩

private lemma exists_extremal (n : ℕ) : ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = 6) ∧
    ¬ ContainsGeneralizedTriangle 6 G ∧ G.card = generalizedTriangleTuranNumber 6 n := by
  refine Nat.sSup_mem (s := {m | ∃ G : Finset (Finset (Fin n)),
    SetFamily.IsUniform G 6 ∧ ¬ ContainsGeneralizedTriangle 6 G ∧ G.card = m})
    ⟨0, ∅, by simp [SetFamily.IsUniform], ?_, rfl⟩ (bdd_turan n)
  rintro ⟨D₁, h1, -⟩
  exact notMem_empty _ h1

private lemma maxBlowUp_le_turan {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (n : ℕ) :
    maxBlowUpSize D 6 n ≤ generalizedTriangleTuranNumber 6 n :=
  Finset.sup_le fun φ _ => card_le_turan (fun _ he => (mem_blowUp.1 he).1) (blowUp_tfree hD φ)

/-- Deleting a vertex. -/
private lemma turan_ge_sub {G : Finset (Finset (Fin (n + 1)))} (hG : ∀ e ∈ G, e.card = 6)
    (hT : ¬ ContainsGeneralizedTriangle 6 G) (v : Fin (n + 1)) :
    G.card ≤ generalizedTriangleTuranNumber 6 n + (G.memberSubfamily v).card := by
  classical
  set f : Fin n ↪ Fin (n + 1) := v.succAboveEmb with hf
  set K : Finset (Finset (Fin n)) := univ.filter fun e => e.map f ∈ G with hK
  have hKm : ∀ e, e ∈ K ↔ e.map f ∈ G := fun e => by simp [hK]
  have h1 : K.card ≤ generalizedTriangleTuranNumber 6 n := by
    refine card_le_turan (fun e he => ?_) ?_
    · rw [← card_map f]
      exact hG _ ((hKm e).1 he)
    · rintro ⟨D₁, h1, D₂, h2, D₃, h3, hc, hs, hd⟩
      refine hT ⟨_, (hKm _).1 h1, _, (hKm _).1 h2, _, (hKm _).1 h3, ?_, ?_, ?_⟩
      · rw [← map_inter, card_map, hc]
      · intro u hu
        rcases mem_symmDiff.1 hu with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · obtain ⟨w, hw, rfl⟩ := mem_map.1 h4
          exact mem_map_of_mem f (hs (mem_symmDiff.2
            (Or.inl ⟨hw, fun h => h5 (mem_map_of_mem f h)⟩)))
        · obtain ⟨w, hw, rfl⟩ := mem_map.1 h4
          exact mem_map_of_mem f (hs (mem_symmDiff.2
            (Or.inr ⟨hw, fun h => h5 (mem_map_of_mem f h)⟩)))
      · rw [← map_inter]
        exact (disjoint_map f).2 hd
  have h2 : (G.nonMemberSubfamily v).card ≤ K.card := by
    rw [← card_map (mapEmbedding f).toEmbedding]
    refine card_le_card fun e he => ?_
    obtain ⟨he1, he2⟩ := mem_nonMemberSubfamily.1 he
    have h3 : ∃ e' : Finset (Fin n), e'.map f = e := by
      refine ⟨univ.filter fun i => f i ∈ e, ?_⟩
      ext u
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hu
        have huv : u ≠ v := fun h => he2 (h ▸ hu)
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq huv
        exact ⟨i, hu, rfl⟩
    obtain ⟨e', rfl⟩ := h3
    exact mem_map.2 ⟨e', (hKm e').2 he1, rfl⟩
  have h3 := card_memberSubfamily_add_card_nonMemberSubfamily v G
  omega

end Extremal

section Independence

/-- Expansion of a shifted weight in terms of the numbers of members above a given set. -/
private lemma wt_expand {k : ℕ} {E : Finset (Finset (Fin 12))} (hE : ∀ e ∈ E, e.card = k) (q : ℝ)
    (y : Fin 12 → ℝ) : wt (fun i => y i + q) E = wt y E +
      ∑ T with T.card < k, ((E.filter (T ⊆ ·)).card : ℝ) * ((∏ v ∈ T, y v) * q ^ (k - T.card)) := by
  have h1 : ∀ B ∈ E, ∏ i ∈ B, (y i + q) =
      ∑ T, if T ⊆ B then (∏ v ∈ T, y v) * q ^ (k - T.card) else 0 := by
    intro B hB
    rw [prod_add, ← sum_filter]
    refine sum_congr (by ext T; simp) fun T hT => ?_
    have h2 : T ⊆ B := (mem_filter.1 hT).2
    rw [prod_const, card_sdiff_of_subset h2, hE B hB]
  have h2 : wt (fun i => y i + q) E =
      ∑ T, ((E.filter (T ⊆ ·)).card : ℝ) * ((∏ v ∈ T, y v) * q ^ (k - T.card)) := by
    unfold wt
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [h2, ← sum_filter_add_sum_filter_not univ (fun T => T.card < k), add_comm]
  congr 1
  have h3 : ∀ T, ¬ T.card < k → ∀ B ∈ E, (T ⊆ B ↔ T = B) := by
    intro T hT B hB
    refine ⟨fun h => eq_of_subset_of_card_le h (by rw [hE B hB]; omega), fun h => h.subset⟩
  unfold wt
  symm
  rw [← sum_filter_add_sum_filter_not (univ.filter fun T : Finset (Fin 12) => ¬ T.card < k)
    (· ∈ E)]
  rw [sum_eq_zero (s := filter (· ∉ E) _), add_zero]
  · refine sum_congr ?_ fun T hT => ?_
    · ext T
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨by rw [hE T h]; omega, h⟩, fun h => h.2⟩
    · obtain ⟨h4, h5⟩ := mem_filter.1 hT
      have h6 : E.filter (T ⊆ ·) = {T} := by
        ext B
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨h7, h8⟩
          exact ((h3 T (mem_filter.1 h4).2 B h7).1 h8).symm
        · rintro rfl
          exact ⟨h5, subset_rfl⟩
      rw [h6, hE T h5]
      simp
  · intro T hT
    obtain ⟨h4, h5⟩ := mem_filter.1 hT
    have h6 : E.filter (T ⊆ ·) = ∅ := by
      refine filter_eq_empty_iff.2 fun B hB h => h5 ?_
      rw [(h3 T (mem_filter.1 h4).2 B hB).1 h]
      exact hB
    rw [h6]
    simp

private lemma steiner_count_eq {D D' : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (hD' : IsSteinerSystem 5 6 12 D') {S T : Finset (Fin 12)} (hS : S.card ≤ 5)
    (hST : S.card = T.card) : (D.filter (S ⊆ ·)).card = (D'.filter (T ⊆ ·)).card := by
  have h1 := steiner_count hD hS
  have h2 := steiner_count hD' (A := T) (by omega)
  rw [← hST, ← h1] at h2
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h2).symm

/-- Up to the top-degree term, the weight does not depend on the Steiner system. -/
private lemma wt_shift_indep {D D' : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (hD' : IsSteinerSystem 5 6 12 D') (q : ℝ) (y : Fin 12 → ℝ) :
    wt (fun i => y i + q) D - wt y D = wt (fun i => y i + q) D' - wt y D' := by
  rw [wt_expand hD.1, wt_expand hD'.1, add_sub_cancel_left, add_sub_cancel_left]
  refine sum_congr rfl fun T hT => ?_
  rw [steiner_count_eq hD hD' (by have := (mem_filter.1 hT).2; omega) rfl]

/-- Indicator weights. -/
private def ind (R : Finset (Fin 12)) : Fin 12 → ℝ := fun i => if i ∈ R then 1 else 0

private lemma prod_ind (R T : Finset (Fin 12)) : ∏ v ∈ T, ind R v = if T ⊆ R then 1 else 0 := by
  unfold ind
  split_ifs with h
  · exact prod_eq_one fun v hv => ite_eq_left (h hv)
  · obtain ⟨v, h1, h2⟩ := not_subset.1 h
    exact prod_eq_zero h1 (ite_eq_right h2)

private lemma wt_ind (R : Finset (Fin 12)) (E : Finset (Finset (Fin 12))) :
    wt (ind R) E = (E.filter (· ⊆ R)).card := by
  unfold wt
  simp_rw [prod_ind]
  rw [sum_boole]

private lemma wt_ind_indep {D D' : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (hD' : IsSteinerSystem 5 6 12 D') (q : ℝ) {R R' : Finset (Fin 12)} (hR : R.card = R'.card) :
    wt (fun i => ind R i + q) D - wt (ind R) D =
      wt (fun i => ind R' i + q) D' - wt (ind R') D' := by
  have key : ∀ (D : Finset (Finset (Fin 12))) (R : Finset (Fin 12)), IsSteinerSystem 5 6 12 D →
      wt (fun i => ind R i + q) D - wt (ind R) D = ∑ T ∈ R.powerset, (fun t : ℕ =>
        if t < 6 then (((12 - t).choose (5 - t) / (6 - t) : ℕ) : ℝ) * q ^ (6 - t) else 0)
          T.card := by
    intro D R hD
    rw [wt_expand hD.1, add_sub_cancel_left, sum_filter]
    have h1 : R.powerset = univ.filter (· ⊆ R) := by ext; simp
    rw [h1, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_ind]
    by_cases h2 : T.card < 6
    · have h3 := steiner_count hD (A := T) (by omega)
      have h4 : (D.filter (T ⊆ ·)).card = (12 - T.card).choose (5 - T.card) / (6 - T.card) := by
        rw [← h3, Nat.mul_div_cancel_left _ (by omega)]
      rw [ite_eq_left h2, h4]
      by_cases h5 : T ⊆ R <;> simp [h5, h2]
    · simp [h2]
  rw [key D R hD, key D' R' hD', sum_powerset_apply_card (fun t : ℕ =>
    if t < 6 then (((12 - t).choose (5 - t) / (6 - t) : ℕ) : ℝ) * q ^ (6 - t) else 0),
    sum_powerset_apply_card (fun t : ℕ =>
    if t < 6 then (((12 - t).choose (5 - t) / (6 - t) : ℕ) : ℝ) * q ^ (6 - t) else 0), hR]

/-- For sizes taking two consecutive values the best value is the same for all Steiner systems. -/
private lemma two_values {D D' : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (hD' : IsSteinerSystem 5 6 12 D') (q : ℝ) (R : Finset (Fin 12)) :
    ∃ R' : Finset (Fin 12), R'.card = R.card ∧
      wt (fun i => ind R i + q) D' ≤ wt (fun i => ind R' i + q) D := by
  have hzero : ∀ (D : Finset (Finset (Fin 12))) (R : Finset (Fin 12)), IsSteinerSystem 5 6 12 D →
      R.card < 6 → wt (ind R) D = 0 := by
    intro D R hD hR
    rw [wt_ind, Nat.cast_eq_zero, card_eq_zero]
    refine filter_eq_empty_iff.2 fun B hB h => ?_
    have := card_le_card h
    rw [hD.1 B hB] at this
    omega
  rcases lt_trichotomy R.card 6 with h | h | h
  · refine ⟨R, rfl, ?_⟩
    have h1 := wt_shift_indep hD hD' q (ind R)
    rw [hzero D R hD h, hzero D' R hD' h] at h1
    linarith
  · have hne : D.Nonempty := card_pos.1 (by rw [steiner_card hD]; norm_num)
    obtain ⟨B, hB⟩ := hne
    have hBc := hD.1 B hB
    refine ⟨B, by rw [hBc, h], ?_⟩
    have h1 := wt_ind_indep hD hD' q (R := B) (R' := R) (by rw [hBc, h])
    have h2 : wt (ind R) D' ≤ 1 := by
      rw [wt_ind]
      have : (D'.filter (· ⊆ R)).card ≤ 1 := card_le_one.2 fun X hX Y hY => by
        obtain ⟨x1, x2⟩ := mem_filter.1 hX
        obtain ⟨y1, y2⟩ := mem_filter.1 hY
        rw [eq_of_subset_of_card_le x2 (by rw [hD'.1 X x1, h]),
          eq_of_subset_of_card_le y2 (by rw [hD'.1 Y y1, h])]
      exact_mod_cast this
    have h3 : 1 ≤ wt (ind B) D := by
      rw [wt_ind]
      have : 0 < (D.filter (· ⊆ B)).card := card_pos.2 ⟨B, mem_filter.2 ⟨hB, subset_rfl⟩⟩
      exact_mod_cast this
    linarith
  · refine ⟨R, rfl, ?_⟩
    have h1 := wt_shift_indep hD hD' (q + 1) (fun i => -1 * ind Rᶜ i)
    have h2 : ∀ i, -1 * ind Rᶜ i + (q + 1) = ind R i + q := by
      intro i
      unfold ind
      by_cases hi : i ∈ R
      · simp [hi]
        ring
      · simp [hi]
    simp_rw [h2] at h1
    have h3 : Rᶜ.card < 6 := by
      rw [card_compl, Fintype.card_fin]
      omega
    rw [wt_smul _ _ hD.1, wt_smul _ _ hD'.1, hzero D _ hD h3, hzero D' _ hD' h3] at h1
    linarith

end Independence

section Balance

/-- Real weights of a vector of part sizes. -/
private def rw' (x : Fin 12 → ℕ) : Fin 12 → ℝ := fun i => (x i : ℝ)

private lemma blowUp_card {n : ℕ} {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    (φ : Fin n → Fin 12) : ((blowUp D 6 φ).card : ℝ) =
      wt (rw' fun i => (univ.filter fun v => φ v = i).card) D := by
  have h1 := wt_blowUp (fun _ => (1 : ℝ)) φ 6 D hD.1
  have h2 : partWt (fun _ => (1 : ℝ)) φ = rw' fun i => (univ.filter fun v => φ v = i).card := by
    ext i
    simp [partWt, rw']
  rw [h2] at h1
  rw [← h1]
  simp [wt]

private lemma exists_sizes {n : ℕ} {x : Fin 12 → ℕ} (hx : ∑ i, x i = n) : ∃ φ : Fin n → Fin 12,
    ∀ i, (univ.filter fun v => φ v = i).card = x i := by
  obtain ⟨e⟩ : Nonempty ((Σ i, Fin (x i)) ≃ Fin n) :=
    ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using hx)⟩
  refine ⟨fun v => (e.symm v).1, fun i => ?_⟩
  have h1 : (univ.filter fun v : Fin n => (e.symm v).1 = i) = (univ : Finset (Fin (x i))).map
      ⟨fun j => e ⟨i, j⟩,
        fun a b h => sigma_mk_injective (β := fun i => Fin (x i)) (e.injective h)⟩ := by
    ext v
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective v
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.symm_apply_apply]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩
      exact (congrArg Sigma.fst (e.injective h)).symm
  rw [h1, card_map, card_univ, Fintype.card_fin]

private lemma wt_le_max {n : ℕ} {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {x : Fin 12 → ℕ} (hx : ∑ i, x i = n) : wt (rw' x) D ≤ maxBlowUpSize D 6 n := by
  obtain ⟨φ, hφ⟩ := exists_sizes hx
  have h1 := blowUp_card hD φ
  simp_rw [hφ] at h1
  rw [← h1]
  exact_mod_cast Finset.le_sup (f := fun φ => (blowUp D 6 φ).card) (mem_univ φ)

private lemma exists_max {n : ℕ} {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D) :
    ∃ x : Fin 12 → ℕ, ∑ i, x i = n ∧ (maxBlowUpSize D 6 n : ℝ) = wt (rw' x) D := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup (univ : Finset (Fin n → Fin 12)) univ_nonempty
    fun φ => (blowUp D 6 φ).card
  refine ⟨fun i => (univ.filter fun v => φ v = i).card, ?_, ?_⟩
  · have := card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) fun v _ => mem_univ _
    rw [← this, card_univ, Fintype.card_fin]
  · rw [← blowUp_card hD φ]
    exact_mod_cast hφ

private lemma max_lower {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N, ∀ D, IsSteinerSystem 5 6 12 D →
    (11 / 12 ^ 5 - η) * (n : ℝ) ^ 6 ≤ maxBlowUpSize D 6 n := by
  refine ⟨⌈66 / η⌉₊ + 12, fun n hn D hD => ?_⟩
  have hn1 : (12 : ℝ) ≤ n := by exact_mod_cast (by omega : 12 ≤ n)
  have hn2 : 66 / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have h0 : ∀ r < 12, ∑ i : Fin 12, (if i.val < r then 1 else 0) = r := by decide
  have h1 : ∑ i : Fin 12, (n / 12 + if i.val < n % 12 then 1 else 0) = n := by
    rw [sum_add_distrib, h0 _ (Nat.mod_lt _ (by norm_num)), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.div_add_mod]
  refine le_trans ?_ (wt_le_max hD h1)
  have h2 : ((n : ℝ) - 11) / 12 ≤ (n / 12 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    have : n ≤ n / 12 * 12 + 11 := by omega
    have : (n : ℝ) ≤ (n / 12 : ℕ) * 12 + 11 := by exact_mod_cast this
    linarith
  have h3 := le_wt_of_le (x := rw' fun i => n / 12 + if i.val < n % 12 then 1 else 0)
    (c := ((n : ℝ) - 11) / 12) (by linarith) (fun i => h2.trans (by
      unfold rw'
      exact_mod_cast Nat.le_add_right _ _)) hD.1
  rw [steiner_card hD] at h3
  refine le_trans ?_ h3
  have h4 := one_add_mul_le_pow (a := -(11 / (n : ℝ))) (by
    have : 11 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) 6
  have h5 : 66 / (n : ℝ) ≤ η := by
    rw [div_le_iff₀ hη] at hn2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h6 : (((n : ℝ) - 11) / 12) ^ 6 = (1 + -(11 / (n : ℝ))) ^ 6 * n ^ 6 / 12 ^ 6 := by
    field_simp
    ring
  have h7 : 1 - η ≤ (1 + -(11 / (n : ℝ))) ^ 6 := by
    refine le_trans ?_ h4
    push_cast
    have : (6 : ℝ) * -(11 / (n : ℝ)) = - (66 / n) := by ring
    linarith
  rw [h6]
  have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6)
  have h9 : (0 : ℝ) ≤ η * (n : ℝ) ^ 6 := by positivity
  push_cast
  linarith

private lemma max_step {n : ℕ} (hn : 0 < n) {D : Finset (Finset (Fin 12))}
    (hD : IsSteinerSystem 5 6 12 D) :
    (maxBlowUpSize D 6 n : ℝ) + 6 * maxBlowUpSize D 6 n / n ≤ maxBlowUpSize D 6 (n + 1) := by
  obtain ⟨x, hx, hmax⟩ := exists_max (n := n) hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hxs : ∑ i, rw' x i = n := by
    unfold rw'
    exact_mod_cast hx
  obtain ⟨i, hi⟩ : ∃ i, 6 * wt (rw' x) D / n ≤ wt (rw' x) (D.memberSubfamily i) := by
    by_contra hcon
    push Not at hcon
    have h1 := sum_mul_wt_member (rw' x) hD.1
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin 12)), 0 < rw' x j := by
      by_contra h2
      push Not at h2
      have := sum_nonpos h2
      linarith
    have h2 : ∑ a, rw' x a * wt (rw' x) (D.memberSubfamily a) <
        ∑ a, rw' x a * (6 * wt (rw' x) D / n) :=
      sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hcon a).le (Nat.cast_nonneg _))
        ⟨j, mem_univ _, mul_lt_mul_of_pos_left (hcon j) hj⟩
    rw [← sum_mul, hxs, h1, mul_div_cancel₀ _ hn0.ne'] at h2
    norm_num at h2
  have h1 : ∑ j, (x j + if j = i then 1 else 0) = n + 1 := by
    rw [sum_add_distrib, hx, sum_ite_eq' univ i, ite_eq_left (mem_univ _)]
  refine le_trans ?_ (wt_le_max hD h1)
  rw [wt_split _ D i]
  have h2 : ∀ F : Finset (Finset (Fin 12)), (∀ e ∈ F, i ∉ e) →
      wt (rw' fun j => x j + if j = i then 1 else 0) F = wt (rw' x) F := by
    intro F hF
    refine wt_congr fun e he v hv => ?_
    have : v ≠ i := fun h => hF e he (h ▸ hv)
    simp [rw', this]
  rw [h2 _ fun e he => (mem_memberSubfamily.1 he).2,
    h2 _ fun e he => (mem_nonMemberSubfamily.1 he).2]
  have h3 := wt_split (rw' x) D i
  have h4 : rw' (fun j => x j + if j = i then 1 else 0) i = rw' x i + 1 := by simp [rw']
  rw [h4, hmax]
  linarith

end Balance

section Final

private lemma count_link {D : Finset (Finset (Fin 12))} {i j : Fin 12} (hij : i ≠ j)
    {T : Finset (Fin 12)}
    (hi : i ∉ T) :
    (((D.memberSubfamily i).nonMemberSubfamily j).filter (T ⊆ ·)).card +
      (D.filter (insert i (insert j T) ⊆ ·)).card = (D.filter (insert i T ⊆ ·)).card := by
  have h1 : ((D.memberSubfamily i).nonMemberSubfamily j).filter (T ⊆ ·) =
      (D.filter fun C => j ∉ C ∧ T ⊆ C).memberSubfamily i := by
    ext R
    simp only [mem_filter, mem_nonMemberSubfamily, mem_memberSubfamily, mem_insert, not_or,
      subset_insert_iff_of_notMem hi]
    have := hij.symm
    tauto
  have h2 : (D.filter fun C => j ∉ C ∧ T ⊆ C).filter (i ∈ ·) =
      D.filter (insert i T ⊆ ·) \ D.filter (insert i (insert j T) ⊆ ·) := by
    ext R
    simp only [mem_filter, mem_sdiff, insert_subset_iff]
    tauto
  rw [h1, card_member, h2]
  refine card_sdiff_add_card_eq_card fun R hR => ?_
  simp only [mem_filter, insert_subset_iff] at hR ⊢
  tauto

private lemma balance_numeric {m A Q : ℝ} (hm : 2 ≤ m) (hQ : 0 < Q) (h5 : (m - 1) * A ≤ 66 * m ^ 5)
    (h7 : (m - 1) * (30 * Q) ≤ (m - 1) * A) (h8 : m * (2 * m) ^ 4 ≤ m * Q) : False := by
  have h10 : 66 * m ^ 5 = 66 / 16 * (m * (2 * m) ^ 4) := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hm) hQ.le]

set_option maxHeartbeats 1000000 in
-- The final comparison unfolds many finite sums over the twelve points.
/-- Nearly balanced optimal part sizes differ by at most one. -/
private lemma balanced_opt {D : Finset (Finset (Fin 12))} (hD : IsSteinerSystem 5 6 12 D)
    {x : Fin 12 → ℕ} {n : ℕ} (hx : ∑ i, x i = n)
    (hopt : ∀ x' : Fin 12 → ℕ, ∑ i, x' i = n → wt (rw' x') D ≤ wt (rw' x) D)
    (hnear : ∀ i j, 2 * ((x i : ℝ) - x j) ≤ x j) (hpos : ∀ i, 0 < x i) :
    ∃ q, ∀ i, q ≤ x i ∧ x i ≤ q + 1 := by
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin 12)) x univ_nonempty
  obtain ⟨j, -, hj⟩ := exists_min_image (univ : Finset (Fin 12)) x univ_nonempty
  refine ⟨x j, fun v => ⟨hj v (mem_univ v), (hi v (mem_univ v)).trans ?_⟩⟩
  by_contra hcon
  have hij : i ≠ j := by rintro rfl; omega
  set x' : Fin 12 → ℕ := fun v => if v = i then x i - 1 else if v = j then x j + 1 else x v with hx'
  have hr : rw' x' = shift (rw' x) j i 1 := by
    ext v
    unfold rw' shift
    simp only [hx']
    by_cases h1 : v = i
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right hij, ite_eq_left rfl, Nat.cast_sub (by omega)]
      push_cast
      ring
    · by_cases h2 : v = j
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1]
        push_cast
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
        ring
  have hsum : ∑ v, x' v = n := by
    have h1 : ∑ v, rw' x' v = n := by
      rw [hr]
      unfold shift
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true, sub_self, mul_zero, add_zero]
      unfold rw'
      exact_mod_cast hx
    unfold rw' at h1
    exact_mod_cast h1
  have h1 := hopt x' hsum
  rw [hr, wt_shift _ D hij.symm] at h1
  have e1 : (D.memberSubfamily i).memberSubfamily j = (D.memberSubfamily j).memberSubfamily i := by
    ext T
    simp only [mem_memberSubfamily, mem_insert, insert_comm i j, hij, hij.symm, false_or]
    tauto
  have s1 := wt_split (rw' x) (D.memberSubfamily j) i
  have s2 := wt_split (rw' x) (D.memberSubfamily i) j
  rw [e1] at s2
  set Ei := (D.memberSubfamily i).nonMemberSubfamily j with hEi
  set Ej := (D.memberSubfamily j).nonMemberSubfamily i with hEj
  have cEi : ∀ e ∈ Ei, e.card = 5 := fun e he =>
    member_card hD.1 i e (mem_nonMemberSubfamily.1 he).1
  have cEj : ∀ e ∈ Ej, e.card = 5 := fun e he =>
    member_card hD.1 j e (mem_nonMemberSubfamily.1 he).1
  set y : Fin 12 → ℝ := fun v => rw' x v - x j with hy
  have hxy : rw' x = fun v => y v + (x j : ℝ) := by ext v; simp [hy]
  have hcount : ∀ T : Finset (Fin 12), T.card < 5 →
      (Ei.filter (T ⊆ ·)).card = (Ej.filter (T ⊆ ·)).card := by
    intro T hT
    by_cases h2 : i ∈ T ∨ j ∈ T
    · have h3 : Ei.filter (T ⊆ ·) = ∅ := by
        refine filter_eq_empty_iff.2 fun R hR hTR => ?_
        obtain ⟨h4, h5⟩ := mem_nonMemberSubfamily.1 hR
        exact h2.elim (fun h => (mem_memberSubfamily.1 h4).2 (hTR h)) fun h => h5 (hTR h)
      have h3' : Ej.filter (T ⊆ ·) = ∅ := by
        refine filter_eq_empty_iff.2 fun R hR hTR => ?_
        obtain ⟨h4, h5⟩ := mem_nonMemberSubfamily.1 hR
        exact h2.elim (fun h => h5 (hTR h)) fun h => (mem_memberSubfamily.1 h4).2 (hTR h)
      rw [h3, h3']
    · push Not at h2
      have h3 : (Ei.filter (T ⊆ ·)).card + (D.filter (insert i (insert j T) ⊆ ·)).card =
          (D.filter (insert i T ⊆ ·)).card := count_link hij h2.1
      have h4 : (Ej.filter (T ⊆ ·)).card + (D.filter (insert i (insert j T) ⊆ ·)).card =
          (D.filter (insert j T ⊆ ·)).card := by
        rw [insert_comm i j]
        exact count_link hij.symm h2.2
      have h5 := steiner_count_eq hD hD (S := insert i T) (T := insert j T)
        (by rw [card_insert_of_notMem h2.1]; omega)
        (by rw [card_insert_of_notMem h2.1, card_insert_of_notMem h2.2])
      omega
  have hE : wt (rw' x) Ei - wt y Ei = wt (rw' x) Ej - wt y Ej := by
    rw [hxy, wt_expand cEi, wt_expand cEj, add_sub_cancel_left, add_sub_cancel_left]
    exact sum_congr rfl fun T hT => by rw [hcount T (mem_filter.1 hT).2]
  have hy0 : ∀ v, 0 ≤ y v := fun v => by
    have : (x j : ℝ) ≤ x v := by exact_mod_cast hj v (mem_univ v)
    simp only [hy, rw']
    linarith
  set m : ℝ := (x i : ℝ) - x j with hm
  have hym : ∀ v, y v ≤ m := fun v => by
    have : (x v : ℝ) ≤ x i := by exact_mod_cast hi v (mem_univ v)
    simp only [hy, rw', hm]
    linarith
  have hm2 : 2 ≤ m := by
    have : ((x j + 2 : ℕ) : ℝ) ≤ x i := by exact_mod_cast (by omega : x j + 2 ≤ x i)
    push_cast at this
    linarith
  have h2 : wt y Ei ≤ 66 * m ^ 5 := by
    refine (wt_le_of_le hy0 hym cEi).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h3 : Ei.card ≤ (D.memberSubfamily i).card := card_le_card (filter_subset _ _)
    rw [steiner_card_member hD] at h3
    exact_mod_cast h3
  have h3 := wt_nonneg hy0 Ej
  have h4 := le_wt_of_le (x := rw' x) (c := (x j : ℝ)) (Nat.cast_nonneg _)
    (fun v => by unfold rw'; exact_mod_cast hj v (mem_univ v))
    (member_card (member_card hD.1 j) i)
  rw [steiner_card_member_member hD hij.symm] at h4
  set A := wt (rw' x) ((D.memberSubfamily j).memberSubfamily i) with hA
  have hq : (0 : ℝ) < x j := by exact_mod_cast hpos j
  have h5 : (m - 1) * A ≤ 66 * m ^ 5 := by
    have h6 : rw' x i = m + x j := by simp [rw', hm]
    have h7 : rw' x j = x j := rfl
    rw [h6] at s1
    rw [h7] at s2
    linarith
  have h6 : (2 * m) ^ 4 ≤ (x j : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (hnear i j) 4
  have h7 : (m - 1) * (30 * (x j : ℝ) ^ 4) ≤ (m - 1) * A := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast h4
  have h8 : m * (2 * m) ^ 4 ≤ m * (x j : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h6 (by linarith)
  exact balance_numeric hm2 (by positivity) h5 h7 h8

/-- For many vertices the largest blow-up size is the same for all Steiner systems. -/
private lemma max_indep : ∃ N : ℕ, ∀ n ≥ N, ∀ D D', IsSteinerSystem 5 6 12 D →
    IsSteinerSystem 5 6 12 D' → maxBlowUpSize D' 6 n ≤ maxBlowUpSize D 6 n := by
  obtain ⟨η, hη, hstab⟩ := steiner_stability (δ := 1 / 1000) (by norm_num)
  obtain ⟨N, hN⟩ := max_lower hη
  refine ⟨N + 1, fun n hn D D' hD hD' => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨x, hx, hmax⟩ := exists_max (n := n) hD'
  have hsimp : (fun v => (n : ℝ)⁻¹ * rw' x v) ∈ simplex 12 := by
    refine ⟨fun v => mul_nonneg (by positivity) (Nat.cast_nonneg _), ?_⟩
    rw [← mul_sum]
    unfold rw'
    rw [← Nat.cast_sum, hx, inv_mul_cancel₀ hn0.ne']
  have hnear := hstab D' hD' _ hsimp (by
    rw [wt_smul _ _ hD'.1, ← hmax, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hN n (by omega) D' hD')
  have hb : ∀ v, (n : ℝ) * (1 / 12 - 1 / 1000) ≤ x v ∧ (x v : ℝ) ≤ n * (1 / 12 + 1 / 1000) := by
    intro v
    obtain ⟨h1, h2⟩ := abs_le.1 (hnear v)
    have h3 : (n : ℝ) * ((n : ℝ)⁻¹ * rw' x v) = x v := by
      rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
      rfl
    rw [← h3]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hn0.le,
      mul_le_mul_of_nonneg_left (by linarith) hn0.le⟩
  obtain ⟨q, hq⟩ := balanced_opt hD' hx (fun x' h => by rw [← hmax]; exact wt_le_max hD' h)
    (fun i j => by linarith [(hb i).2, (hb j).1])
    (fun i => by
      have h1 := (hb i).1
      have h2 : (0 : ℝ) < x i := by linarith
      exact_mod_cast h2)
  set R := univ.filter fun v => x v = q + 1 with hR
  have hxR : ∀ v, x v = q + if v ∈ R then 1 else 0 := by
    intro v
    have := hq v
    by_cases h : x v = q + 1
    · simp [hR, h]
    · simp only [hR, mem_filter, mem_univ, true_and, h, ite_false]
      omega
  have hcast : ∀ S : Finset (Fin 12), rw' (fun v => q + if v ∈ S then 1 else 0) =
      fun v => ind S v + (q : ℝ) := by
    intro S
    ext v
    by_cases h : v ∈ S <;> simp [rw', ind, h, add_comm]
  have hsum : ∀ S : Finset (Fin 12), ∑ v, (q + if v ∈ S then 1 else 0) = 12 * q + S.card := by
    intro S
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_boole,
      filter_univ_mem]
    simp
  obtain ⟨R', hR', hle⟩ := two_values hD hD' q R
  have h1 : x = fun v => q + if v ∈ R then 1 else 0 := funext hxR
  have h2 : ∑ v, (q + if v ∈ R' then 1 else 0) = n := by
    rw [hsum, hR', ← hsum, ← hx, h1]
  have h3 := wt_le_max hD h2
  rw [hcast] at h3
  rw [h1, hcast] at hmax
  have h4 : (maxBlowUpSize D' 6 n : ℝ) ≤ maxBlowUpSize D 6 n := by
    rw [hmax]
    exact hle.trans h3
  exact_mod_cast h4

private lemma final_numeric {n b e d c : ℝ} (hn : 10 ^ 7 ≤ n)
    (hb : (11 / 12 ^ 5 - 1 / 10 ^ 9) * n ^ 6 ≤ b) (hs : b + 6 * b / n ≤ c)
    (hd : d ≤ (66 / 12 ^ 5 - 1 / 10 ^ 7) * (n + 1) ^ 5) (he : e ≤ d) : e + b + 1 ≤ c := by
  have hn0 : 0 < n := by linarith
  have h1 : 6 * ((11 / 12 ^ 5 - 1 / 10 ^ 9) * n ^ 5) ≤ 6 * b / n := by
    rw [le_div_iff₀ hn0]
    linarith
  have h2 : (n + 1) ^ 5 ≤ n ^ 5 + 31 * n ^ 4 := by
    have k1 : 1 ≤ n := by linarith
    have k2 : 1 ≤ n ^ 2 := one_le_pow₀ k1
    have k3 : n ≤ n ^ 2 := by nlinarith
    have k4 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have k5 : n ^ 3 ≤ n ^ 4 := by nlinarith [pow_pos hn0 3]
    nlinarith
  have h3 : 10 ^ 7 * n ^ 4 ≤ n ^ 5 := by nlinarith [pow_pos hn0 4]
  have h4 : 10 ^ 28 ≤ n ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hn 4
    norm_num at this ⊢
    exact this
  norm_num at h1 h3 h4 hd ⊢
  linarith

private lemma turan_step : ∃ N : ℕ, ∀ n ≥ N,
    maxBlowUpSize steinerD 6 (n + 1) < generalizedTriangleTuranNumber 6 (n + 1) →
      generalizedTriangleTuranNumber 6 (n + 1) + maxBlowUpSize steinerD 6 n + 1 ≤
        generalizedTriangleTuranNumber 6 n + maxBlowUpSize steinerD 6 (n + 1) := by
  obtain ⟨η, hη, N₁, hmain⟩ := finite_main
  obtain ⟨N₂, hlow⟩ := max_lower hη
  obtain ⟨N₃, hlow'⟩ := max_lower (η := 1 / 10 ^ 9) (by norm_num)
  obtain ⟨N₄, hind⟩ := max_indep
  have hD := steinerD_isSteiner
  refine ⟨N₁ + N₂ + N₃ + N₄ + 10 ^ 7, fun n hn hlt => ?_⟩
  obtain ⟨G, hG, hT, hc⟩ := exists_extremal (n + 1)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hwt : 11 / 12 ^ 5 - η ≤ wt (unif (n + 1)) G := by
    rw [wt_unif hG, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine (hlow (n + 1) (by omega) _ hD).trans ?_
    rw [hc]
    exact_mod_cast hlt.le
  by_cases hdeg : ∀ v, 66 / 12 ^ 5 - 1 / 10 ^ 7 < wt (unif (n + 1)) (G.memberSubfamily v)
  · exfalso
    obtain ⟨D', hD', φ, hφ⟩ := hmain (n + 1) (by omega) G hG hT hwt hdeg
    have h1 : (blowUp D' 6 φ).card ≤ maxBlowUpSize D' 6 (n + 1) :=
      Finset.le_sup (f := fun φ => (blowUp D' 6 φ).card) (mem_univ φ)
    have h2 := hind (n + 1) (by omega) _ _ hD hD'
    omega
  · push Not at hdeg
    obtain ⟨v, hv⟩ := hdeg
    rw [wt_unif (member_card hG v), one_div, inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)] at hv
    have h1 := turan_ge_sub hG hT v
    rw [hc] at h1
    have h2 : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast (by omega : 10 ^ 7 ≤ n)
    push_cast at hv
    have h3 := final_numeric h2 (hlow' n (by omega) _ hD) (max_step (by omega) hD) hv le_rfl
    have h4 : (G.memberSubfamily v).card + maxBlowUpSize steinerD 6 n + 1 ≤
        maxBlowUpSize steinerD 6 (n + 1) := by exact_mod_cast h3
    omega

private lemma turan_eventually : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    generalizedTriangleTuranNumber 6 n = maxBlowUpSize steinerD 6 n := by
  obtain ⟨N, hN⟩ := turan_step
  have key : ∀ k, maxBlowUpSize steinerD 6 (N + k) < generalizedTriangleTuranNumber 6 (N + k) →
      generalizedTriangleTuranNumber 6 (N + k) + k ≤
        maxBlowUpSize steinerD 6 (N + k) + generalizedTriangleTuranNumber 6 N := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := hN (N + k) (by omega) h
      have h2 := ih (by rw [← add_assoc N k 1] at h; omega)
      rw [← add_assoc N k 1] at h ⊢
      omega
  refine ⟨N + generalizedTriangleTuranNumber 6 N + 1, fun n hn => ?_⟩
  refine le_antisymm ?_ (maxBlowUp_le_turan steinerD_isSteiner n)
  by_contra hcon
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have := key k (not_le.1 hcon)
  omega

end Final

end Proof

/--
**Norin–Yepremyan theorem for $\mathcal{T}_6$.** There exist a Steiner system $D$ of type
$S(5, 6, 12)$ on $\{0, \dots, 11\}$ and an $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$,
the Turán number $\mathrm{ex}(n, \mathcal{T}_6)$ of the generalized triangle $\mathcal{T}_6$ (the
book $B_{6,2}$) equals the largest number of edges of a $6$-uniform blow-up of $D$ along a map
$\{0, \dots, n-1\} \to \{0, \dots, 11\}$.

Norin and Yepremyan proved more: for all large $n$, every extremal $\mathcal{T}_6$-free
$6$-uniform hypergraph on $n$ vertices is a blow-up of $S(5, 6, 12)$ (the Frankl–Füredi
construction).

Source: AimPL: Hypergraph Turán problem,
Problem 2.1 (Frankl-Füredi), http://aimpl.org/hypergraphturan/2/; resolution: S. Norin and L.
Yepremyan, Turán number of generalized triangles, J. Combin. Theory Ser. A 146 (2017), 312-343,
arXiv:1501.01913, Theorem 1.1: there is n0 such that for all n ≥ n0, ex(n, 𝒯_r) = ex(n, Σ_r) for r =
5, 6, and the extremal graphs are blow-ups of the unique (11, 5, 4) and (12, 6, 5) Steiner systems;
the blow-ups are the Frankl-Füredi lower-bound constructions named in the AimPL problem,
https://doi.org/10.1016/j.jcta.2016.09.003.
-/
public theorem generalizedTriangleSixTuranNumber_holds : generalizedTriangleSixTuranNumber :=
  ⟨steinerD, steinerD_isSteiner, turan_eventually⟩

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
