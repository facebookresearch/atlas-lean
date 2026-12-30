/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Combinatorics.HamiltonicityGameCriticalBias
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-!
# Hamiltonicity of the uniform random graph with many edges

This module proves Erdős Problem 746 for the uniform random graph $G(n,M)$ with exactly $M$ edges.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-30007008` (`EP-746`)), CC BY 4.0. Original problem: T. F. Bloom, Erdős Problems,
Problem #746 (not read; unverified).
-/

namespace MathlibExt.GraphTheory.RandomGraphHamiltonianErdosProblem746Wanted

open Classical in
/-- The proportion of Hamiltonian graphs among the graphs on `Fin n` with exactly `M` edges (the
uniform model `G(n, M)`). For `M > n.choose 2` there is no such graph, and the value `0` is a
convention (division by zero). Mathlib's `IsHamiltonian` counts the single-vertex graph as
Hamiltonian. -/
@[expose] public noncomputable def hamiltonianProportion (n M : ℕ) : ℝ :=
  ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      G.edgeFinset.card = M ∧ G.IsHamiltonian).card : ℝ) /
    (Finset.univ.filter fun G : SimpleGraph (Fin n) => G.edgeFinset.card = M).card

/-- Erdős Problem 746 (Erdős–Rényi): for every `ε > 0`, the random graph on `n` vertices with
`M(n) ≥ (1/2 + ε) n log n` edges is Hamiltonian almost surely, for every edge count `M(n)` that
eventually lies between `(1/2 + ε) n log n` and `n (n - 1) / 2`. -/
@[expose] public def randomGraphManyEdgesHamiltonian : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ → ℕ,
    (∀ᶠ n : ℕ in Filter.atTop, (1 / 2 + ε) * n * Real.log n ≤ M n ∧ M n ≤ n.choose 2) →
      Filter.Tendsto (fun n => hamiltonianProportion n (M n)) Filter.atTop (nhds 1)

open Finset Filter SimpleGraph
open MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

section Layers

variable {α : Type*} {B : Finset α} {m : ℕ}

private noncomputable def avg (B : Finset α) (m : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ M ∈ B.powersetCard m, f M) / B.card.choose m

private lemma avg_le {f g : Finset α → ℝ} (h : ∀ M, f M ≤ g M) :
    avg B m f ≤ avg B m g :=
  div_le_div_of_nonneg_right (sum_le_sum fun M _ => h M) (by positivity)

private lemma avg_const (hm : m ≤ B.card) (c : ℝ) : avg B m (fun _ => c) = c := by
  have h : (B.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [avg, sum_const, nsmul_eq_mul, card_powersetCard, mul_div_cancel_left₀ _ h]

private lemma avg_sum {ι : Type*} (I : Finset ι) (f : ι → Finset α → ℝ) :
    avg B m (fun M => ∑ i ∈ I, f i M) = ∑ i ∈ I, avg B m (f i) := by
  simp only [avg, sum_comm (s := B.powersetCard m) (t := I), div_eq_mul_inv, sum_mul]

variable [DecidableEq α]

-- Mark the newly inserted element. Each larger set then has `m + 1` preimages.
private lemma sum_insertions (B : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    ∑ M ∈ B.powersetCard m, ∑ e ∈ B \ M, f (insert e M) =
      (↑(m + 1) : ℝ) * ∑ N ∈ B.powersetCard (m + 1), f N := by
  calc
    _ = ∑ N ∈ B.powersetCard (m + 1), ∑ _e ∈ N, f N := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨M, e⟩ hp
        obtain ⟨hM, he⟩ := mem_sigma.mp hp
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hM
        obtain ⟨hb, hn⟩ := mem_sdiff.mp he
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hb hs, by
          rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self ..⟩
      · rintro ⟨N, e⟩ hp
        obtain ⟨hN, he⟩ := mem_sigma.mp hp
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hN
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by
          rw [card_erase_of_mem he, hc, Nat.add_sub_cancel]⟩,
          mem_sdiff.mpr ⟨hs he, notMem_erase _ _⟩⟩
      · rintro ⟨M, e⟩ hp
        simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp hp).2).2]
      · rintro ⟨N, e⟩ hp
        simp only [insert_erase (mem_sigma.mp hp).2]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun N hN => by rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hN).2]

-- Dividing by the whole board instead of the remaining board only weakens a nonnegative drift.
private lemma avg_drift (hm : m < B.card) (f g : Finset α → ℝ) (hf : Monotone f)
    (hg : ∀ M, B.card * g M ≤ ∑ e ∈ B \ M, (f (insert e M) - f M)) :
    avg B m g ≤ avg B (m + 1) f - avg B m f := by
  have h : (↑(B.card - m) : ℝ) * (∑ M ∈ B.powersetCard m, (g M + f M)) ≤
      ∑ M ∈ B.powersetCard m, ∑ e ∈ B \ M, f (insert e M) := by
    rw [mul_sum]
    apply sum_le_sum
    intro M hM
    have hd : (B \ M).card = B.card - m := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp hM).1, (mem_powersetCard.mp hM).2]
    have h' : (↑(B.card - m) : ℝ) * g M ≤ ∑ e ∈ B \ M, (f (insert e M) - f M) := by
      rcases le_total 0 (g M) with hpos | hneg
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B.card m) hpos).trans (hg M)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans
          (sum_nonneg fun e _ => sub_nonneg.mpr (hf (subset_insert e M)))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hd] at h'
    rw [mul_add]
    exact le_sub_iff_add_le.mp h'
  rw [sum_insertions, sum_add_distrib] at h
  have h0 : (0 : ℝ) < B.card.choose m := by exact_mod_cast Nat.choose_pos hm.le
  have h1 : (0 : ℝ) < B.card.choose (m + 1) := by exact_mod_cast Nat.choose_pos hm
  have h2 : (0 : ℝ) < ↑(B.card - m) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hc : (B.card.choose (m + 1) : ℝ) * ↑(m + 1) = B.card.choose m * ↑(B.card - m) := by
    exact_mod_cast Nat.choose_succ_right_eq B.card m
  rw [le_sub_iff_add_le, avg, avg, avg, ← add_div, div_le_div_iff₀ h0 h1]
  apply (mul_le_mul_iff_right₀ h2).mp
  convert mul_le_mul_of_nonneg_left h h1.le using 1
  · ring
  · linear_combination -(∑ N ∈ B.powersetCard (m + 1), f N) * hc

omit [DecidableEq α] in
private lemma avg_mono (f : Finset α → ℝ) (hf : Monotone f) {j : ℕ} (h : j ≤ m)
    (hm : m ≤ B.card) : avg B j f ≤ avg B m f := by
  classical
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hd := avg_drift hm f (fun _ => 0) hf fun M => by
      rw [mul_zero]
      exact sum_nonneg fun e _ => sub_nonneg.mpr (hf (subset_insert e M))
    rw [avg_const (Nat.le_of_succ_le hm)] at hd
    exact (ih (Nat.le_of_succ_le hm)).trans (sub_nonneg.mp hd)

end Layers

private abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

variable {n k m : ℕ} {a : ℝ}

private lemma board_card (n : ℕ) : (completeBoard n).card = n.choose 2 := by
  rw [completeBoard, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma board_le (n : ℕ) : ((completeBoard n).card : ℝ) ≤ n ^ 2 / 2 := by
  rw [board_card, Nat.cast_choose_two]
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

open Classical in
private noncomputable def won (M : Edges n) : ℝ := if HamiltonianTarget n M then 1 else 0

private lemma won_mono (n : ℕ) : Monotone (won (n := n)) := by
  intro M N h
  by_cases hw : HamiltonianTarget n M
  · have hw' : HamiltonianTarget n N :=
      IsHamiltonian.mono (fromEdgeSet_mono (Finset.coe_subset.mpr h)) hw
    simp [won, hw, hw']
  · simp only [won, ite_eq_right hw]
    split <;> norm_num

private lemma proportion_eq_avg (n m : ℕ) :
    hamiltonianProportion n m = avg (completeBoard n) m won := by
  classical
  let A := univ.filter fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m
  let B := (completeBoard n).powersetCard m
  let graph (M : Edges n) := fromEdgeSet (M : Set (Sym2 (Fin n)))
  have bridge (G : SimpleGraph (Fin n)) (M : Edges n) (hM : M ∈ B) (heq : G = graph M) :
      G.edgeFinset = M := by
    ext e
    rw [mem_edgeFinset, heq]
    dsimp only [graph]
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact and_iff_left_of_imp fun he => by
      have h := (mem_powersetCard.mp hM).1 (show e ∈ M from he)
      rwa [completeBoard, mem_edgeFinset, edgeSet_top] at h
  have inv (G : SimpleGraph (Fin n)) : graph G.edgeFinset = G := by
    simp [graph]
  have toB (G) (hG : G ∈ A) : G.edgeFinset ∈ B :=
    mem_powersetCard.mpr ⟨edgeFinset_mono le_top, (mem_filter.mp hG).2⟩
  have edge (M) (hM : M ∈ B) := bridge (graph M) M hM rfl
  have toA (M) (hM : M ∈ B) : graph M ∈ A :=
    mem_filter.mpr ⟨mem_univ _, (congrArg Finset.card (edge M hM)).trans (mem_powersetCard.mp hM).2⟩
  have hcard : A.card = B.card := card_bij' (fun G _ => G.edgeFinset) (fun M _ => graph M)
    toB toA (fun G _ => inv G) edge
  have hsum : ∑ G ∈ A, (if G.IsHamiltonian then (1 : ℝ) else 0) = ∑ M ∈ B, won M := by
    refine sum_bij' (fun G _ => G.edgeFinset) (fun M _ => graph M) toB toA
      (fun G _ => inv G) edge ?_
    intro G _
    simp [won, HamiltonianTarget]
  rw [sum_boole] at hsum
  unfold A B at hcard hsum
  rw [filter_filter] at hsum
  rw [hamiltonianProportion, avg, hcard, hsum, card_powersetCard]

section Expansion

private noncomputable abbrev boundary (S : Finset (Fin n)) (M : Edges n) := outside M S

private lemma boundary_mono (S : Finset (Fin n)) : Monotone (boundary S) := by
  classical
  intro M N h y hy
  obtain ⟨hy, x, hx, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, x, hx, fromEdgeSet_mono (Finset.coe_subset.mpr h) he⟩

-- Every as yet undiscovered vertex supplies `S.card` distinct missing edges.
private lemma growth_count (S : Finset (Fin n)) (M : Edges n)
    (h : (boundary S M).card < 2 * S.card) :
    S.card * (n - 3 * S.card) ≤ ((completeBoard n \ M).filter fun e =>
      (boundary S M).card < (boundary S (insert e M)).card).card := by
  classical
  let T := univ \ (S ∪ boundary S M)
  have ht : n - 3 * S.card ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_union_le S (boundary S M)
    omega
  have out {y} (hy : y ∈ T) : y ∉ S ∧ y ∉ boundary S M := not_or.mp
    (fun h => (mem_sdiff.mp hy).2 (mem_union.mpr h))
  refine (Nat.mul_le_mul_left S.card ht).trans ?_
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => s(p.1, p.2))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hs, hb⟩ := out hy
    have hy' : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hs⟩
    have hxy : x ≠ y := fun he => hs (he ▸ hx)
    have hn : s(x, y) ∉ M := fun he => hb (mem_filter.mpr ⟨hy', x, hx, he, hxy⟩)
    have he : s(x, y) ∈ completeBoard n := by simpa [completeBoard] using hxy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hn⟩, card_lt_card ?_⟩
    refine ⟨boundary_mono S (subset_insert _ _), fun hsub => hb (hsub ?_)⟩
    exact mem_filter.mpr ⟨hy', x, hx, mem_insert_self _ _, hxy⟩
  · rintro ⟨x, y⟩ hp ⟨z, w⟩ hq he
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hz, hw⟩ := mem_product.mp hq
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((out hw).1 hx).elim

private noncomputable def weight (a : ℝ) (S : Finset (Fin n)) (M : Edges n) : ℝ :=
  if (boundary S M).card < 2 * S.card then a ^ (boundary S M).card / (a ^ 2) ^ S.card else 0

private lemma weight_nonneg (ha : 0 < a) (S : Finset (Fin n)) (M : Edges n) :
    0 ≤ weight a S M := by
  unfold weight
  split <;> positivity

private lemma weight_anti (ha : 0 < a) (ha' : a ≤ 1) (S : Finset (Fin n)) :
    Antitone (weight a S) := by
  intro M N h
  have hle := card_le_card (boundary_mono S h)
  by_cases hd : (boundary S N).card < 2 * S.card
  · rw [weight, ite_eq_left hd, weight, ite_eq_left (hle.trans_lt hd)]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hle) (by positivity)
  · rw [weight, ite_eq_right hd]
    exact weight_nonneg ha S M

private lemma growth_rate (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    {s : ℕ} (hs : (s : ℝ) ≤ 2 * a * n) :
    (completeBoard n).card * (2 * (1 - 7 * a) * s / n) ≤
      (↑(s * (n - 3 * s)) : ℝ) * (1 - a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (3 : ℝ) * s ≤ n := by nlinarith
  have hsn' : 3 * s ≤ n := by exact_mod_cast hsn
  rw [Nat.cast_mul, Nat.cast_sub hsn', Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (n : ℝ) ^ 2 / 2 * (2 * (1 - 7 * a) * s / n) :=
      mul_le_mul_of_nonneg_right (board_le n) (by have := sub_nonneg.mpr ha'; positivity)
    _ = s * ((n : ℝ) * (1 - 7 * a)) := by field_simp
    _ ≤ s * (((n : ℝ) - 3 * s) * (1 - a)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

private lemma weight_drift (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    (S : Finset (Fin n)) (hs : (S.card : ℝ) ≤ 2 * a * n) (M : Edges n) :
    (completeBoard n).card * (2 * (1 - 7 * a) * S.card / n * weight a S M) ≤
      ∑ e ∈ completeBoard n \ M, (-weight a S (insert e M) - -weight a S M) := by
  have ha1 : a ≤ 1 := by linarith
  have nn (e : Sym2 (Fin n)) : 0 ≤ -weight a S (insert e M) - -weight a S M :=
    sub_nonneg.mpr (neg_le_neg (weight_anti ha ha1 S (subset_insert e M)))
  by_cases hd : (boundary S M).card < 2 * S.card
  · let F := (completeBoard n \ M).filter fun e =>
      (boundary S M).card < (boundary S (insert e M)).card
    have shrink (e) (he : e ∈ F) : weight a S (insert e M) ≤ a * weight a S M := by
      rw [weight, weight, ite_eq_left hd]
      split
      · rw [← mul_div_assoc, ← pow_succ']
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ha.le ha1 (mem_filter.mp he).2)
          (by positivity)
      · positivity
    have hc : (↑(S.card * (n - 3 * S.card)) : ℝ) ≤ F.card := by
      exact_mod_cast growth_count S M hd
    rw [← mul_assoc]
    calc
      _ ≤ F.card * (1 - a) * weight a S M := by
        apply mul_le_mul_of_nonneg_right _ (weight_nonneg ha S M)
        exact (growth_rate hn ha ha' hs).trans (mul_le_mul_of_nonneg_right hc (by linarith))
      _ = ∑ _e ∈ F, (1 - a) * weight a S M := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ e ∈ F, (-weight a S (insert e M) - -weight a S M) := by
        exact sum_le_sum fun e he => by linarith [shrink e he]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => nn e
  · have hzero : weight a S M = 0 := by rw [weight, ite_eq_right hd]
    exact (show _ ≤ (0 : ℝ) by rw [hzero, mul_zero, mul_zero]).trans (sum_nonneg fun e _ => nn e)

private lemma avg_weight (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    (S : Finset (Fin n)) (hs : (S.card : ℝ) ≤ 2 * a * n) (hm : m ≤ (completeBoard n).card) :
    avg (completeBoard n) m (weight a S) ≤
      (Real.exp (-(2 * (1 - 7 * a)) * m / n) / a ^ 2) ^ S.card := by
  let c := 2 * (1 - 7 * a) * S.card / n
  induction m with
  | zero =>
    simp only [avg, powersetCard_zero, sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      div_one, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, div_pow, one_pow]
    have hzero : boundary S ∅ = ∅ := by
      classical
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_, x, _, hxy⟩ := mem_filter.mp hy
      exact notMem_empty _ hxy.1
    rw [weight, hzero, card_empty, pow_zero]
    split <;> first | exact le_rfl | positivity
  | succ m ih =>
    have hd := avg_drift hm (fun M => -weight a S M) (fun M => c * weight a S M)
      (fun _ _ h => neg_le_neg (weight_anti ha (by linarith) S h)) (weight_drift hn ha ha' S hs)
    have hnon : 0 ≤ avg (completeBoard n) m (weight a S) :=
      div_nonneg (sum_nonneg fun M _ => weight_nonneg ha S M) (by positivity)
    have hstep : avg (completeBoard n) (m + 1) (weight a S) ≤
        (-c + 1) * avg (completeBoard n) m (weight a S) := by
      simp only [avg, ← mul_sum, mul_div_assoc, sum_neg_distrib, neg_div] at hd ⊢
      linarith
    refine hstep.trans ((mul_le_mul (Real.add_one_le_exp (-c)) (ih (by omega)) hnon
      (Real.exp_pos _).le).trans_eq ?_)
    rw [div_pow, div_pow, ← mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_nat_mul, Nat.cast_succ]
    congr 2
    unfold c
    ring

-- The total weight bounds the indicator of failure of expansion, not the number of ways
-- to enlarge a small neighbourhood to one of size `2s`.
private noncomputable def mass (a : ℝ) (k : ℕ) (M : Edges n) : ℝ :=
  ∑ t ∈ range k, ∑ S ∈ powersetCard (t + 1) (univ : Finset (Fin n)), weight a S M

private lemma mass_nonneg (ha : 0 < a) (k : ℕ) (M : Edges n) : 0 ≤ mass a k M :=
  sum_nonneg fun _ _ => sum_nonneg fun S _ => weight_nonneg ha S M

private lemma expands_of_mass_lt_one (ha : 0 < a) (ha' : 7 * a ≤ 1) (M : Edges n)
    (hM : mass a k M < 1) (S : Finset (Fin n)) (hp : 0 < S.card) (hk : S.card ≤ k) :
    2 * S.card ≤ (boundary S M).card := by
  by_contra! h
  apply hM.not_ge
  have hs : S ∈ powersetCard (S.card - 1 + 1) (univ : Finset (Fin n)) :=
    mem_powersetCard_univ.mpr (by omega)
  calc
    (1 : ℝ) ≤ weight a S M := by
      rw [weight, ite_eq_left h, one_le_div (by positivity), ← pow_mul]
      exact pow_le_pow_of_le_one ha.le (by linarith) h.le
    _ ≤ ∑ T ∈ powersetCard (S.card - 1 + 1) univ, weight a T M :=
      single_le_sum (fun T _ => weight_nonneg ha T M) hs
    _ ≤ mass a k M := single_le_sum (f := fun t =>
      ∑ T ∈ powersetCard (t + 1) univ, weight a T M)
      (fun _ _ => sum_nonneg fun T _ => weight_nonneg ha T M) (mem_range.mpr (by omega))

private lemma geom_le_twice {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (k : ℕ) :
    ∑ t ∈ range k, q ^ (t + 1) ≤ 2 * q := by
  induction k with
  | zero => simp [hq]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_ + 1), ← sum_mul, zero_add, pow_one]
    nlinarith [mul_le_mul_of_nonneg_right ih hq]

private lemma avg_mass (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    (hk : (k : ℝ) ≤ 2 * a * n) (hm : m ≤ (completeBoard n).card) {q : ℝ}
    (hq : n * (Real.exp (-(2 * (1 - 7 * a)) * m / n) / a ^ 2) ≤ q) (hq' : q ≤ 1 / 2) :
    avg (completeBoard n) m (mass a k) ≤ 2 * q := by
  let x := Real.exp (-(2 * (1 - 7 * a)) * m / n) / a ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  unfold mass
  rw [avg_sum (range k) (fun t M => ∑ S ∈ powersetCard (t + 1) univ, weight a S M)]
  refine le_trans ?_ (geom_le_twice (le_trans (by positivity) hq) hq' k)
  apply sum_le_sum
  intro t ht
  rw [avg_sum _ (weight a)]
  calc
    _ ≤ ∑ _S ∈ powersetCard (t + 1) (univ : Finset (Fin n)), x ^ (t + 1) := by
      apply sum_le_sum
      intro S hS
      have he := mem_powersetCard_univ.mp hS
      have hs : S.card ≤ k := he ▸ mem_range.mp ht
      simpa only [he, x] using avg_weight hn ha ha' S
        ((show (S.card : ℝ) ≤ k by exact_mod_cast hs).trans hk) hm
    _ = n.choose (t + 1) * x ^ (t + 1) := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) * x) ^ (t + 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (t + 1))
        (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hq _

end Expansion

-- From now on a positive proportion of all possible edges make progress unless the graph
-- has already won or its expansion weight is large.
private lemma rank_drift (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    (hk : a * n ≤ k) :
    ∃ f : Edges n → ℝ, (∀ M, 0 ≤ f M ∧ f M ≤ 2 * n + 1) ∧
      ∀ m < (completeBoard n).card,
        a ^ 2 * (1 - avg (completeBoard n) m won - avg (completeBoard n) m (mass a k)) ≤
          avg (completeBoard n) (m + 1) f - avg (completeBoard n) m f := by
  obtain ⟨r, hr, cap, grow⟩ := exists_hamiltonian_rank hn
  let f (M : Edges n) : ℝ := r M
  have hf : Monotone f := fun _ _ h => Nat.cast_le.mpr (hr h)
  refine ⟨f, fun M => ⟨Nat.cast_nonneg _, by unfold f; exact_mod_cast cap M⟩, ?_⟩
  intro m hm
  let g (M : Edges n) := a ^ 2 * (1 - won M - mass a k M)
  have mean : avg (completeBoard n) m g =
      a ^ 2 * (1 - avg (completeBoard n) m won - avg (completeBoard n) m (mass a k)) := by
    have ho := avg_const hm.le 1
    simp only [avg, g, ← mul_sum, sum_sub_distrib, sub_div, mul_div_assoc] at ho ⊢
    rw [ho]
  rw [← mean]
  apply avg_drift hm f g hf
  intro M
  have nn (e : Sym2 (Fin n)) : 0 ≤ f (insert e M) - f M :=
    sub_nonneg.mpr (hf (subset_insert e M))
  by_cases h : 1 ≤ won M + mass a k M
  · have hg : g M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg).trans (sum_nonneg fun e _ => nn e)
  have hm0 := mass_nonneg ha k M
  have hw : ¬ HamiltonianTarget n M := by
    intro hw
    rw [won, ite_eq_left hw] at h
    linarith
  have hw0 : won M = 0 := by rw [won, ite_eq_right hw]
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_of_lt_of_le (by positivity) hk)
  let F := (completeBoard n \ M).filter fun e => r M < r (insert e M)
  have hcount : (k : ℝ) * k ≤ 2 * F.card := by
    exact_mod_cast grow M k hk0 hw (expands_of_mass_lt_one ha ha' M (by linarith : mass a k M < 1))
  calc
    _ ≤ ((n : ℝ) ^ 2 / 2) * a ^ 2 := by
      have hg : g M ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by linarith)
      exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans
        (mul_le_mul_of_nonneg_right (board_le n) (sq_nonneg a))
    _ ≤ F.card := by nlinarith [mul_self_le_mul_self (by positivity) hk]
    _ = ∑ _e ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ F, (f (insert e M) - f M) := by
      apply sum_le_sum
      intro e he
      rw [le_sub_iff_add_le, add_comm]
      unfold f
      exact_mod_cast (show r M + 1 ≤ r (insert e M) from (mem_filter.mp he).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => nn e

-- Telescope over all layers from `j` to `m`. If a fixed fraction of graphs still fail at `m`,
-- monotonicity gives at least that fraction throughout this interval.
private lemma last_layers (hn : 0 < n) (ha : 0 < a) (ha' : 7 * a ≤ 1)
    (hk : a * n ≤ k) {j : ℕ} (hj : j ≤ m) (hm : m ≤ (completeBoard n).card)
    {η : ℝ} (hsmall : ∀ i ∈ Ico j m, avg (completeBoard n) i (mass a k) ≤ η / 2)
    (hlong : 2 * (n : ℝ) + 1 < (m - (j : ℝ)) * (a ^ 2 * (η / 2))) :
    1 - avg (completeBoard n) m won < η := by
  by_contra! h
  obtain ⟨f, hf, step⟩ := rank_drift hn ha ha' hk
  have bound : ∑ _i ∈ Ico j m, a ^ 2 * (η / 2) ≤
      ∑ i ∈ Ico j m, (avg (completeBoard n) (i + 1) f - avg (completeBoard n) i f) := by
    apply sum_le_sum
    intro i hi
    have him := (mem_Ico.mp hi).2
    refine le_trans ?_ (step i (him.trans_le hm))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    linarith [avg_mono won (won_mono n) him.le hm, hsmall i hi]
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hj, sum_Ico_sub
    (fun i => avg (completeBoard n) i f) hj] at bound
  have top := avg_le (B := completeBoard n) (m := m) (fun M => (hf M).2)
  have bot := avg_le (B := completeBoard n) (m := j) (fun M => (hf M).1)
  rw [avg_const hm] at top
  rw [avg_const (hj.trans hm)] at bot
  linarith

-- A small fixed discount preserves enough of the exponent to beat the `n^s` choices of a set.
private lemma ratio_bound {ε : ℝ} (hn : 0 < n) (ha' : 7 * a ≤ 1)
    (he : 16 * a * (1 + ε) = ε) (hε : 0 < ε)
    (hm : (1 / 2 + ε / 2) * n * Real.log n ≤ (m : ℝ)) :
    n * (Real.exp (-(2 * (1 - 7 * a)) * m / n) / a ^ 2) ≤
      Real.exp (-(ε / 2 * Real.log n)) / a ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hc : 1 + ε / 2 ≤ 2 * (1 - 7 * a) * (1 / 2 + ε / 2) := by nlinarith
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg a)
  conv_lhs => lhs; rw [← Real.exp_log hn']
  rw [← Real.exp_add, Real.exp_le_exp]
  have hx : (1 + ε / 2) * Real.log n ≤ 2 * (1 - 7 * a) * m / n := by
    rw [le_div_iff₀ hn']
    calc
      _ ≤ 2 * (1 - 7 * a) * (1 / 2 + ε / 2) * Real.log n * n := by gcongr
      _ = 2 * (1 - 7 * a) * ((1 / 2 + ε / 2) * n * Real.log n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by linarith)
  rw [neg_mul, neg_div]
  linarith

private lemma finite_bound {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (ha : 0 < a)
    (ha' : 7 * a ≤ 1) (he : 16 * a * (1 + ε) = ε) (hn : 0 < n) (hsize : 1 ≤ a * n)
    (hlog : 1 ≤ ε / 4 * Real.log n) (htime : 3 < ε / 4 * Real.log n * (a ^ 2 * (η / 2)))
    (hq : Real.exp (-(ε / 2 * Real.log n)) / a ^ 2 < min (1 / 2) (η / 4))
    (hm : (1 / 2 + ε) * n * Real.log n ≤ (m : ℝ)) (hmax : m ≤ n.choose 2) :
    dist (hamiltonianProportion n m) 1 < η := by
  let k := ⌈a * n⌉₊
  let j := ⌈(1 / 2 + ε / 2) * n * Real.log n⌉₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg hn1
  have hk : (k : ℝ) ≤ 2 * a * n := by
    have h : (k : ℝ) < a * n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hj : (j : ℝ) < (1 / 2 + ε / 2) * n * Real.log n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have gap : ε / 4 * Real.log n * n ≤ m - (j : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) n)]
  have hjm : j ≤ m := by
    have : (j : ℝ) ≤ m := by linarith [show 0 ≤ ε / 4 * Real.log n * n by positivity]
    exact_mod_cast this
  rw [← board_card] at hmax
  rw [proportion_eq_avg, Real.dist_eq, abs_sub_comm, abs_of_nonneg]
  · apply last_layers hn ha ha' (Nat.le_ceil (a * n)) hjm hmax
    · intro i hi
      obtain ⟨hji, him⟩ := mem_Ico.mp hi
      have hi' : (1 / 2 + ε / 2) * n * Real.log n ≤ (i : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hji)
      obtain ⟨hq1, hq2⟩ := lt_min_iff.mp hq
      exact (avg_mass hn ha ha' hk (him.le.trans hmax) (ratio_bound hn ha' he hε hi')
        hq1.le).trans (by linarith)
    · calc
        _ ≤ 3 * (n : ℝ) := by linarith
        _ < ε / 4 * Real.log n * (a ^ 2 * (η / 2)) * n := by gcongr
        _ = ε / 4 * Real.log n * n * (a ^ 2 * (η / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right gap (by positivity)
  · apply sub_nonneg.mpr
    refine (avg_le (g := fun _ => 1) ?_).trans_eq (avg_const hmax 1)
    intro M
    unfold won
    split <;> norm_num

/-- **Resolution of Erdős Problem 746.** Let $\varepsilon > 0$ be real and let
$M : \mathbb{N} \to \mathbb{N}$ satisfy $(1/2 + \varepsilon)n\log n \le M(n) \le \binom{n}{2}$
for all sufficiently large $n$, with the natural logarithm. Among the simple graphs on
$\{0,\ldots,n-1\}$ with exactly $M(n)$ edges, the proportion that have a Hamiltonian cycle
tends to $1$ as $n \to \infty$. Equivalently, the uniform random graph $G(n,M(n))$ is
Hamiltonian with probability tending to $1$.

Sources:
- T. F. Bloom, Erdős Problems, Problem #746, https://www.erdosproblems.com/746
  (not read; unverified).
- [J. Komlós and E. Szemerédi, *Limit distribution for the existence of Hamiltonian cycles in a
  random graph*, Discrete Math. 43 (1983), pp. 55–63][komlos1983hamiltonian] (not read; unverified).
-/
public theorem randomGraphManyEdgesHamiltonian_holds : randomGraphManyEdgesHamiltonian := by
  intro ε hε M hM
  rw [Metric.tendsto_nhds]
  intro η hη
  let a := ε / (16 * (1 + ε))
  have ha : 0 < a := by unfold a; positivity
  have he : 16 * a * (1 + ε) = ε := by unfold a; field_simp
  have ha' : 7 * a ≤ 1 := by nlinarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have ht := hl.const_mul_atTop (show 0 < ε / 4 by positivity)
  have htt := ht.atTop_mul_const (show 0 < a ^ 2 * (η / 2) by positivity)
  have hq : Tendsto (fun n : ℕ => Real.exp (-(ε / 2 * Real.log n)) / a ^ 2) atTop (nhds 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hl.const_mul_atTop (show 0 < ε / 2 by positivity)))
    simpa only [Function.comp_def, zero_div] using h.div_const (a ^ 2)
  filter_upwards [hM, eventually_gt_atTop 0,
    (hn.const_mul_atTop ha).eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 1), htt.eventually (eventually_gt_atTop 3),
    hq.eventually (gt_mem_nhds (show 0 < min (1 / 2 : ℝ) (η / 4) by positivity))]
    with n hmn hn' hs hlog htime hq'
  exact finite_bound hε hη ha ha' he hn' hs hlog htime hq' hmn.1 hmn.2

end MathlibExt.GraphTheory.RandomGraphHamiltonianErdosProblem746Wanted
