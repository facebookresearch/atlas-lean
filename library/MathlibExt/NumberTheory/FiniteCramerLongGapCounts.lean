/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib

/-! # Counting long gaps in a finite independent-trial model -/
namespace MetaMathlibExt
namespace FiniteLongGaps
open Finset
private def mass (U X : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  (∏ i ∈ X, p i) * ∏ i ∈ U \ X, (1 - p i)

private lemma massNorm (U : Finset ℕ) (p : ℕ → ℝ) : ∑ X ∈ U.powerset, mass U X p = 1 := by
  unfold mass; rw [← prod_add]; simp

private lemma maskProd (T B : Finset ℕ) (p : ℕ → ℝ) :
    (∏ i ∈ T, if i ∈ B then 0 else p i) = if Disjoint T B then ∏ i ∈ T, p i else 0 := by
  classical
  by_cases D : Disjoint T B
  · rw [ite_eq_left D]; apply prod_congr rfl; intro i I;
    rw [ite_eq_right (Finset.disjoint_left.mp D I)]
  · rw [ite_eq_right D]; obtain ⟨i, I, H⟩ := Finset.not_disjoint_iff.mp D;
    exact prod_eq_zero I (ite_eq_left H)

private lemma cylinder (U A B : Finset ℕ) (p : ℕ → ℝ) (AU : A ⊆ U) (BU : B ⊆ U) :
    (∑ X ∈ U.powerset, if A ⊆ X ∧ Disjoint X B then mass U X p else 0) =
      if Disjoint A B then (∏ i ∈ A, p i) * (∏ i ∈ B, (1 - p i)) else 0 := by
  classical
  let a (i : ℕ) : ℝ := if i ∈ B then 0 else p i;
  let b (i : ℕ) : ℝ := if i ∈ A then 0 else 1 - p i
  have E :
    (∑ X ∈ U.powerset, if A ⊆ X ∧ Disjoint X B then mass U X p else 0) =
      ∏ i ∈ U, (a i + b i) := by
    rw [prod_add]; apply sum_congr rfl; intro X H;
    have J : Disjoint (U \ X) A ↔ A ⊆ X := by
      rw [disjoint_left]; constructor
      · intro V i I; by_contra N; exact V (mem_sdiff.mpr ⟨AU I, N⟩) I
      · intro V i I Z; exact (mem_sdiff.mp I).2 (V Z)
    dsimp only [a, b]; rw [maskProd, maskProd];
    by_cases A0 : A ⊆ X <;> by_cases B0 : Disjoint X B <;> simp_all [mass]
  rw [E]; by_cases D : Disjoint A B
  · rw [ite_eq_left D]
    have T (i : ℕ) :
      a i + b i = (if i ∈ A then p i else 1) * (if i ∈ B then 1 - p i else 1) := by
      by_cases I : i ∈ A <;> by_cases J : i ∈ B
      · exact (Finset.disjoint_left.mp D I J).elim
      all_goals simp [a, b, I, J]
    simp_rw [T];
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr AU,
      inter_eq_right.mpr BU]
  · rw [ite_eq_right D]; obtain ⟨i, I, J⟩ := not_disjoint_iff.mp D; apply prod_eq_zero (AU I);
    simp [a, b, I, J]

private def block (k s : ℕ) :=
  Finset.Ioc s (s + k)

private def fits (k s : ℕ) (X : Finset ℕ) : Prop :=
  (s = 0 ∨ s ∈ X) ∧ Disjoint X (block k s)

private instance decFits (k s : ℕ) (X : Finset ℕ) : Decidable (fits k s X) :=
  inferInstanceAs (Decidable ((_ ∨ _) ∧ Disjoint X (block k s)))

private def spaced (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s < t → s + k < t

private instance decSpaced (k : ℕ) (S : Finset ℕ) : Decidable (spaced k S) :=
  inferInstanceAs (Decidable (∀ s ∈ S, ∀ t ∈ S, s < t → s + k < t))

private def w (k : ℕ) (p : ℕ → ℝ) (s : ℕ) :=
  (if s = 0 then 1 else p s) * ∏ j ∈ block k s, (1 - p j)

private lemma allFits (k : ℕ) (S X : Finset ℕ) :
    (∀ s ∈ S, fits k s X) ↔ S.erase 0 ⊆ X ∧ Disjoint X (S.biUnion (block k)) := by
  simp only [fits, Finset.disjoint_left, Finset.mem_biUnion, not_exists, not_and]; constructor
  · intro H; constructor
    · intro s I; exact ((H s (mem_erase.mp I).2).1).resolve_left (mem_erase.mp I).1
    · intro i I s T; exact (H s T).2 I
  · rintro ⟨A, B⟩ s Z; refine ⟨?_, fun i I ↦ B I s Z⟩; by_cases E : s = 0
    · exact Or.inl E
    · exact Or.inr (A (mem_erase.mpr ⟨E, Z⟩))

private lemma sep (k : ℕ) (S : Finset ℕ) :
    Disjoint (S.erase 0) (S.biUnion (block k)) ↔ spaced k S := by
  rw [Finset.disjoint_left]; constructor
  · intro H s h t ht L; by_contra! U;
    exact H (mem_erase.mpr ⟨by omega, ht⟩) (mem_biUnion.mpr ⟨s, h, mem_Ioc.mpr ⟨L, U⟩⟩)
  · intro H t ht h; obtain ⟨s, hs, h⟩ := mem_biUnion.mp h; obtain ⟨a, b⟩ := mem_Ioc.mp h;
    exact (H s hs t (mem_erase.mp ht).2 a).not_ge b

private lemma blocks_disj {k : ℕ} {S : Finset ℕ} (H : spaced k S) :
    (S : Set ℕ).PairwiseDisjoint (block k) := by
  intro s hs t ht ne; apply Finset.disjoint_left.mpr; intro i I J;
  obtain ⟨a, b⟩ := mem_Ioc.mp I; obtain ⟨c, d⟩ := mem_Ioc.mp J;
  rcases lt_or_gt_of_ne ne with L | L; · have := H s hs t ht L; omega
  have := H t ht s hs L; omega

private lemma intersectionMass (N k : ℕ) (K : k ≤ N) (T : Finset ℕ)
    (ST : T ⊆ range (N - k + 1)) (p : ℕ → ℝ) :
    (∑ X ∈ (Icc 1 N).powerset, if ∀ s ∈ T, fits k s X then mass (Icc 1 N) X p else 0) =
      if spaced k T then ∏ s ∈ T, w k p s else 0 := by
  classical
  simp_rw [allFits];
  have A : T.erase 0 ⊆ Icc 1 N := by
    intro i I; have J := mem_erase.mp I;
    have B := mem_range.mp (ST J.2); apply mem_Icc.mpr; omega
  have B : T.biUnion (block k) ⊆ Icc 1 N := by
    intro i I;
    obtain ⟨s, S, J⟩ := mem_biUnion.mp I; obtain ⟨a, b⟩ := mem_Ioc.mp J;
    have C := mem_range.mp (ST S); apply mem_Icc.mpr; omega
  rw [cylinder _ _ _ _ A B]; by_cases H : spaced k T
  · rw [ite_eq_left H, ite_eq_left ((sep k T).mpr H)]
    rw [prod_biUnion (blocks_disj H)]; dsimp only [w]; rw [prod_mul_distrib]; congr 1
    have E : T.erase 0 = T.filter (fun s ↦ s ≠ 0) := by ext; simp [and_comm]
    rw [E, Finset.prod_filter]; apply prod_congr rfl; intro i I;
    by_cases e : i = 0 <;> simp [e]
  · rw [ite_eq_right H, ite_eq_right (fun e ↦ H ((sep k T).mp e))]

private lemma law (N k : ℕ) (K : k ≤ N) (p : ℕ → ℝ) (z : ℝ) :
    let U := Icc 1 N;
    let T := range (N - k + 1);
    (∑ X ∈ U.powerset, mass U X p * z ^ ((T.filter (fun s ↦ fits k s X)).card)) =
      ∑ S ∈ T.powerset, if spaced k S then (z - 1) ^ S.card * ∏ s ∈ S, w k p s else 0 := by
  classical
  intro U T
  have expand (X : Finset ℕ) :
    z ^ (T.filter (fun s ↦ fits k s X)).card =
      ∑ S ∈ T.powerset, if ∀ s ∈ S, fits k s X then (z - 1) ^ S.card else 0 := by
    let G := T.filter (fun s ↦ fits k s X);
    have V := Finset.prod_one_add G (f := fun _ ↦ z - 1);
    rw [show 1 + (z - 1) = z by ring] at V; simp only [Finset.prod_const] at V;
    rw [V, ← Finset.sum_filter]; congr 1; ext S; simp only [G, mem_powerset, mem_filter];
    constructor
    · intro H; exact ⟨fun i I ↦ (mem_filter.mp (H I)).1, fun i I ↦ (mem_filter.mp (H I)).2⟩
    · rintro ⟨A, B⟩ i I; exact mem_filter.mpr ⟨A I, B i I⟩
  simp_rw [expand, Finset.mul_sum]; rw [Finset.sum_comm]; apply sum_congr rfl; intro S H;
  have J := intersectionMass N k K S (mem_powerset.mp H) p
  have swap (X : Finset ℕ) :
    mass U X p * (if ∀ s ∈ S, fits k s X then (z - 1) ^ S.card else 0) =
      (z - 1) ^ S.card * (if ∀ s ∈ S, fits k s X then mass U X p else 0) :=
    by split_ifs <;> ring
  simp_rw [swap]; rw [← Finset.mul_sum, J]; split_ifs <;> simp

end FiniteLongGaps
open FiniteLongGaps Finset

/-- **Long-gap counts in the finite Cramér model.**

Consider a finite model of $N$ independent trials with individual success probabilities
$p_i$ between zero and one. Put a certain success immediately before the first trial.
For $1\le k\le N$, count maximal failure runs of length at least $k$, including runs at
either end. Put $p_0=1$ and let $R$ be this count. Then for every real $z$,
$\mathbb E\,z^{R}=\sum_S (z-1)^{|S|}\prod_{s\in S}p_s\prod_{j=s+1}^{s+k}(1-p_j)$, where $S$ runs
over the subsets of $\{0,\dots,N-k\}$ whose elements differ pairwise by more than $k$. At zero the
generating polynomial gives the probability of having no such run.

Source: A. Granville, [Harald Cramér and the Distribution of Prime Numbers](https://dms.umontreal.ca/~andrew/PDF/cramer.pdf#page=10),
Scandinavian Actuarial Journal (1995), pp. 20–21. The independent urns and the empty
interval events come from the survey. The exact finite distribution is derived here. -/
public theorem finite_cramer_long_gap_polynomial (N k : ℕ) (hk : 0 < k) (K : k ≤ N)
    (p : ℕ → ℝ) (hp : ∀ i ∈ Icc 1 N, 0 ≤ p i ∧ p i ≤ 1) :
    let U := Icc 1 N;
    let T := range (N - k + 1);
    let mass (X : Finset ℕ) := (∏ i ∈ X, p i) * ∏ i ∈ U \ X, (1 - p i);
    let starts (X : Finset ℕ) :=
      T.filter fun s ↦ (s = 0 ∨ s ∈ X) ∧ Disjoint X (Ioc s (s + k));
    (∀ X s, s ∈ starts X → s + 1 ∉ X) ∧ (∀ X ⊆ U, 0 ≤ mass X) ∧
      (∑ X ∈ U.powerset, mass X) = 1 ∧
        ∀ z : ℝ,
          (∑ X ∈ U.powerset, mass X * z ^ (starts X).card) =
            ∑ S ∈ T.powerset,
              if ∀ s ∈ S, ∀ t ∈ S, s < t → s + k < t then
                (z - 1) ^ S.card *
                  ∏ s ∈ S, ((if s = 0 then 1 else p s) * ∏ j ∈ Ioc s (s + k), (1 - p j))
              else 0 :=
  by
  refine ⟨?_, ?_, massNorm _ _, law _ _ K _⟩
  · intro X s H I
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp H).2.2 I
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  intro X H;
  exact
    mul_nonneg (prod_nonneg (fun i I ↦ (hp i (H I)).1))
      (prod_nonneg fun i I ↦ sub_nonneg.mpr (hp i (mem_sdiff.mp I).1).2)

end MetaMathlibExt
