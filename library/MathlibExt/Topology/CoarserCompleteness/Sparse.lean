/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CoarserCompleteness.Basis
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# A Cauchy sequence without a limit in a coarser group topology

If no nonzero multiple of the group has a finite cover at a fixed scale, choose a sequence
with separated bounded linear combinations. Making progressively smaller coefficient boxes
into neighborhoods forces convergence of the series only in a proper completion.
-/

open Set Filter Topology
open scoped Pointwise

namespace CoarserCompleteness

variable {G : Type*} [AddCommGroup G]

private abbrev Vec := ℕ →₀ ℤ

private def small (k : ℕ) (c : Vec) : Prop := ∀ i, 2 ^ k * |c i| ≤ (2 : ℤ) ^ i

private lemma early {k i : ℕ} {c : Vec} (hc : small k c) (hi : i < k) : c i = 0 := by
  by_contra hn
  have h : 1 ≤ |c i| := by have := abs_pos.mpr hn; omega
  have hl := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℤ) ^ k)
  have ht := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hi
  linarith [hc i]

private lemma small_le {k : ℕ} {c : Vec} (hc : small k c) (i : ℕ) : |c i| ≤ 2 ^ i := by
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) (hc i)

private lemma choose_sparse (V : Set G)
    (h : ∀ a : ℤ, a ≠ 0 → ¬ Covered (range fun x : G => a • x) (V - V)) :
    ∃ T : Vec →ₗ[ℤ] G, ∀ c : Vec, c ≠ 0 → (∀ i, |c i| ≤ 4 * 2 ^ i) → T c ∉ V := by
  let b (i : ℕ) := Set.Icc (-(4 * 2 ^ i) : ℤ) (4 * 2 ^ i)
  have bf (i) : (b i).Finite := finite_Icc _ _
  obtain ⟨x, hx⟩ := avoid_sequence (fun i => b i \ {0}) (fun i => (bf i).sdiff)
    id (fun _ => V) (fun _ => b) (fun _ => bf) (fun _ a ha => h a ha.2)
  refine ⟨Finsupp.linearCombination ℤ x, fun c hc hb => ?_⟩
  have hs := Finsupp.support_nonempty_iff.mpr hc
  let n := c.support.max' hs
  have hn : c n ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hsub : c.support ⊆ Finset.range (n+1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ i hi))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset c hsub _ (by simp),
    Finset.sum_range_succ]
  exact hx n (c n) ⟨abs_le.mp (hb n), hn⟩ c fun i _ => abs_le.mp (hb i)

private noncomputable def pref (n : ℕ) : Vec := Finsupp.indicator (Finset.range n) (fun _ _ => 1)

private lemma pref_apply (n i : ℕ) : pref n i = if i < n then 1 else 0 := by
  simp [pref, Finsupp.indicator_apply]

private lemma small_diff {k n m : ℕ} (hn : k ≤ n) (hm : k ≤ m) : small k (pref n - pref m) := by
  intro i
  rw [Finsupp.sub_apply, pref_apply, pref_apply]
  by_cases hi : i < k
  · simp [hi.trans_le hn, hi.trans_le hm, show (0 : ℤ) ≤ 2 ^ i by positivity]
  have le := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (le_of_not_gt hi)
  split_ifs <;> simp [le, show (0 : ℤ) ≤ 2 ^ i by positivity]

private lemma unique_vector {T : Vec →ₗ[ℤ] G} {V W : Set G} (hw : W - W ⊆ V)
    (ht : ∀ c : Vec, c ≠ 0 → (∀ i, |c i| ≤ 4 * 2 ^ i) → T c ∉ V)
    {y : G} {c d : Vec} (hc : ∀ i, |c i| ≤ 2 * 2 ^ i) (hd : ∀ i, |d i| ≤ 2 * 2 ^ i)
    (hcy : y - T c ∈ W) (hdy : y - T d ∈ W) : c = d := by
  by_contra ne
  apply ht (c - d) (sub_ne_zero.mpr ne) (fun i => ?_)
  · rw [map_sub, show T c - T d = (y - T d) - (y - T c) by abel]
    exact hw (sub_mem_sub hdy hcy)
  · rw [Finsupp.sub_apply]
    linarith [abs_sub (c i) (d i), hc i, hd i]

private lemma separated [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    {T : Vec →ₗ[ℤ] G} {V : Set G} (hv : V ∈ 𝓝 0)
    (ht : ∀ c : Vec, c ≠ 0 → (∀ i, |c i| ≤ 4 * 2 ^ i) → T c ∉ V)
    (y : G) (hy : ∀ U ∈ 𝓝 (0 : G), ∀ k, y ∈ U + T '' {c | small k c}) : y = 0 := by
  by_contra hn
  obtain ⟨W, hw, _, hneg, hsum⟩ := exists_closed_nhds_zero_neg_eq_add_subset
    (inter_mem hv (isClosed_singleton.isOpen_compl.mem_nhds (show (0 : G) ∈ {y}ᶜ from Ne.symm hn)))
  have hsub : W - W ⊆ V := by
    rw [sub_eq_add_neg, hneg]
    exact hsum.trans inter_subset_left
  have exists_c (k : ℕ) : ∃ c, small k c ∧ y - T c ∈ W := by
    obtain ⟨w, hw, _, ⟨c, hc, rfl⟩, e⟩ := Set.mem_add.mp (hy W hw k)
    exact ⟨c, hc, by rw [← e, add_sub_cancel_right]; exact hw⟩
  choose c hc he using exists_c
  have b (k i) : |c k i| ≤ 2 * 2 ^ i := by linarith [small_le (hc k) i, abs_nonneg (c k i)]
  have hz : c 0 = 0 := by
    ext i
    have h := unique_vector hsub ht (b 0) (b (i+1)) (he 0) (he (i+1))
    rw [h, early (hc (i+1)) (Nat.lt_succ_self i), Finsupp.zero_apply]
  have h := he 0
  rw [hz, map_zero, sub_zero] at h
  exact (hsum (subset_add_left _ (mem_of_mem_nhds hw) h)).2 rfl

private lemma no_limit [TopologicalSpace G] [IsTopologicalAddGroup G]
    {T : Vec →ₗ[ℤ] G} {W V : Set G} (hw : W - W ⊆ V)
    (ht : ∀ c : Vec, c ≠ 0 → (∀ i, |c i| ≤ 4 * 2 ^ i) → T c ∉ V)
    (hd : ∀ k, W + T '' {c | small k c} ∈ 𝓝 0)
    (y : G) (hy : Tendsto (fun n => T (pref n)) atTop (𝓝 y)) : False := by
  have h : Tendsto (fun n => y - T (pref n)) atTop (𝓝 0) := by simpa using hy.const_sub y
  have ex (k : ℕ) : ∃ c : Vec, (∀ i, |c i| ≤ 2 * 2 ^ i) ∧ y - T c ∈ W ∧ ∀ i < k, c i = 1 := by
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop k).and (h.eventually (hd k))).exists
    obtain ⟨w, hW, _, ⟨d, hd, rfl⟩, e⟩ := Set.mem_add.mp he
    refine ⟨pref n + d, fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [Finsupp.add_apply]
      have b : |pref n i| ≤ 1 := by rw [pref_apply]; split <;> norm_num
      linarith [abs_add_le (pref n i) (d i), small_le hd i,
        one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) (n := i)]
    · rw [map_add, ← sub_sub, ← e, add_sub_cancel_right]
      exact hW
    · rw [Finsupp.add_apply, pref_apply, ite_eq_left (hi.trans_le hn), early hd hi, add_zero]
  choose c hb he hc using ex
  obtain ⟨i, hi⟩ := (c 0).support.finite_toSet.exists_notMem
  have h0 := Finsupp.notMem_support_iff.mp hi
  rw [unique_vector hw ht (hb 0) (hb (i+1)) (he 0) (he (i+1)), hc _ _ (Nat.lt_succ_self i)] at h0
  exact one_ne_zero h0

/-- Let `G` be a Hausdorff abelian topological group. Suppose `G` is complete for the right
uniformity of every coarser Hausdorff group topology, including its original topology. Then for
every original zero neighborhood `U`, some positive integer `n` makes `nG` coverable by finitely
many translates of `U`. -/
public theorem covered_multiple [τ : TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (complete : ∀ (σ : TopologicalSpace G) (h : @IsTopologicalAddGroup G σ _), τ ≤ σ →
      @T2Space G σ → @CompleteSpace G (@IsTopologicalAddGroup.rightUniformSpace G _ σ h))
    (U : Set G) (hu : U ∈ 𝓝 0) :
    ∃ n : ℕ, 0 < n ∧ Covered (range fun x : G => (n : ℤ) • x) U := by
  by_contra bad
  obtain ⟨V, hv, _, hneg, hsum⟩ := exists_closed_nhds_zero_neg_eq_add_subset hu
  obtain ⟨T, ht⟩ := choose_sparse V (by
    intro a ha
    rintro ⟨F, hf, h⟩
    apply bad
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, F, hf, ?_⟩
    have sub : V - V ⊆ U := by rw [sub_eq_add_neg, hneg]; exact hsum
    refine Subset.trans ?_ (h.trans (add_subset_add Subset.rfl sub))
    rintro _ ⟨x, rfl⟩
    rcases (Int.natAbs_eq_iff (a := a) (n := a.natAbs)).mp rfl with e | e
    · exact ⟨x, congrArg (fun z : ℤ => z • x) e⟩
    · exact ⟨-x, by change a • -x = _; rw [smul_neg, ← neg_smul, neg_eq_iff_eq_neg.mpr e]⟩)
  let D (k : ℕ) := T '' {c | small k c}
  have hz (k) : (0 : G) ∈ D k := ⟨0, fun i => by simp, map_zero T⟩
  have mono : Antitone D := by
    intro k l hkl
    apply image_mono
    intro c hc i
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkl)
      (abs_nonneg _)).trans (hc i)
  have hadd (k) : ∃ j, D j + D j ⊆ D k := by
    refine ⟨k+1, ?_⟩
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨c + d, fun i => ?_, map_add T c d⟩
    rw [Finsupp.add_apply]
    have h1 := hc i
    have h2 := hd i
    rw [pow_succ] at h1 h2
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans (by linarith)
  have hneg' (k) : ∃ j, ∀ x ∈ D j, -x ∈ D k := by
    refine ⟨k, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨-c, fun i => by simpa only [Finsupp.neg_apply, abs_neg] using hc i, map_neg T c⟩
  obtain ⟨W, hw, _, wn, ws⟩ := exists_closed_nhds_zero_neg_eq_add_subset hv
  have wsub : W - W ⊆ V := by rw [sub_eq_add_neg, wn]; exact ws
  have original_zero (O : Set G) (ho : O ∈ @nhds G τ 0) : 0 ∈ O := mem_of_mem_nhds ho
  obtain ⟨σ, hg, le, t2, hb⟩ := coarsen D hz (fun i j => ⟨max i j,
    subset_inter (mono (le_max_left _ _)) (mono (le_max_right _ _))⟩) hadd hneg' (separated hv ht)
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := complete σ hg le t2
  have hseq : CauchySeq (fun n => T (pref n)) := by
    refine (IsUniformAddGroup.cauchy_map_iff_tendsto _ _).mpr ⟨inferInstance, ?_⟩
    intro A hA
    obtain ⟨O, ho, k, h⟩ := (hb A).mp hA
    apply Filter.mem_of_superset (prod_mem_prod (eventually_ge_atTop k) (eventually_ge_atTop k))
    rintro ⟨n, m⟩ ⟨hn, hm⟩
    change T (pref n) - T (pref m) ∈ A
    rw [← map_sub]
    exact h (subset_add_right _ (original_zero O ho) ⟨_, small_diff hn hm, rfl⟩)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hseq
  exact no_limit wsub ht (fun k => (hb _).mpr ⟨W, hw, k, Subset.rfl⟩) y hy

end CoarserCompleteness
