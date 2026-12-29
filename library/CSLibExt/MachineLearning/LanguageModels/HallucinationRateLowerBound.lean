/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LanguageModels.CalibratedHallucination
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Probability.McDiarmid

/-!
# Calibrated language models must hallucinate: the hallucination-rate lower bound

This file proves Corollary 1 of Kalai and Vempala in the finite setting of
`CSLibExt.MachineLearning.LanguageModels.CalibratedHallucination`: finitely many documents and
factoids, and a finitely supported prior over document distributions. For an `s`-sparse regular
prior, `0 < δ ≤ 1`, `n ≥ 1` and any algorithm, with probability at least `1 - δ` over the world
and a training sample of `n` documents, the hallucination rate `g(H)` is at least the monofact rate
minus the miscalibration `Mis_b(g, p)`, minus `3 e^{-s} / δ` and minus `√(6 ln (6 / δ) / n)`.

## Main results

* `hallucination_rate_lower_bound_general`: the bound for any factoid map `f` and any number `b` of
  bins.
* `hallucination_rate_lower_bound`: Corollary 1 as the source states it, with its hypotheses that
  `f` is surjective and that `1 ≤ b`, which the proof does not use; it follows from the general
  theorem.

## Proof

The proof is the source's (Sec. 8), a union bound over two events.

* By sparsity and regularity, the right-hand side of Theorem 1
  (`expect_hallucination_gap_le_of_bounds`) for the posterior over worlds given a sample is at
  most `2 e^{-s}`, so by Markov's inequality the hallucination gap exceeds `3 e^{-s} / δ` with
  probability at most `2 δ / 3`.
* The missing facts rate `p(U)` falls below the monofact rate minus `√(6 ln (6 / δ) / n)` with
  probability at most `δ / 3` (the source's Eq. (10)). The source derives this from bounds on
  the missing mass and on the Good–Turing estimator that it takes from the literature (App. A);
  here it is proved. With `u = √(ln (6 / δ) / n)`, the monofact rate exceeds its mean by
  `(17 / 12) u` with probability at most `δ / 6` (McDiarmid's inequality), its mean exceeds the
  mean missing mass by at most `1 / (e (n - 1))`, and the missing mass falls `(7 / 8) u` below
  its mean with probability at most `δ / 6`. The last bound is a Chernoff bound for the seen
  mass, whose exponential moment is at most the product of the exponential moments of the seen
  indicators (`sum_trainProb_mul_prod_le`, by induction on the sample size).

## References

* [A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must Hallucinate*
  (Corollary 1, p. 13; Sec. 8, p. 17; App. A, pp. 22–24)][kalai2024calibrated]
-/

namespace Cslib.MachineLearning.CalibratedHallucination

open Cslib.InformationRetrieval.PageRank (IsProbVec)
open MathlibExt.Probability.MarkovMixing (tvDist)

/-! ### Sample weights and pushforwards -/

private theorem trainProb_nonneg {X : Type*} {D : X → ℝ} (hD : ∀ a, 0 ≤ D a)
    {n : ℕ} (x : Fin n → X) : 0 ≤ trainProb D x :=
  Finset.prod_nonneg fun k _ => hD (x k)

private theorem sum_trainProb {X : Type*} [Fintype X] {D : X → ℝ} (hD : IsProbVec D)
    (n : ℕ) : ∑ x : Fin n → X, trainProb D x = 1 := by
  have h : ∑ x : Fin n → X, ∏ k, D (x k) = ∏ _k : Fin n, ∑ a, D a :=
    (Fintype.prod_sum fun _ a => D a).symm
  change ∑ x : Fin n → X, ∏ k, D (x k) = 1
  rw [h, hD.2, Finset.prod_const_one]

private theorem trainProb_cons {X : Type*} {n : ℕ} (D : X → ℝ) (a : X)
    (x : Fin n → X) : trainProb D (Fin.cons a x : Fin (n + 1) → X) = D a * trainProb D x := by
  simp only [trainProb, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem pos_of_trainProb_pos {X : Type*} {D : X → ℝ} (hD : ∀ a, 0 ≤ D a)
    {n : ℕ} {x : Fin n → X} (hx : 0 < trainProb D x) (k : Fin n) : 0 < D (x k) := by
  refine lt_of_le_of_ne (hD (x k)) fun h => ?_
  have h0 : trainProb D x = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h.symm
  linarith

private theorem pushforward_nonneg {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (hD : ∀ a, 0 ≤ D a) (y : Y) : 0 ≤ pushforward f D y :=
  Finset.sum_nonneg fun a _ => hD a

private theorem isProbVec_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (hD : IsProbVec D) : IsProbVec (pushforward f D) :=
  ⟨pushforward_nonneg f hD.1, (Finset.sum_fiberwise Finset.univ f D).trans hD.2⟩

private theorem pushforward_le_one {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (hD : IsProbVec D) (y : Y) : pushforward f D y ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => hD.1 a).trans
    hD.2.le

private theorem sum_mul_ite_eq_pushforward {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (y : Y) :
    ∑ a, D a * (if f a = y then (1 : ℝ) else 0) = pushforward f D y := by
  simp only [pushforward, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-! ### The monofact rate -/

/-- The factoids other than `bot` that occur exactly once in the sample. -/
private def monofacts {X Y : Type*} [Fintype Y] [DecidableEq Y] (f : X → Y) (bot : Y) {n : ℕ}
    (x : Fin n → X) : Finset Y :=
  Finset.univ.filter fun y => y ≠ bot ∧ (Finset.univ.filter fun k => f (x k) = y).card = 1

private theorem monofactRate_eq {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {n : ℕ} (x : Fin n → X) :
    monofactRate f bot x = (monofacts f bot x).card / n :=
  rfl

private theorem card_monofacts_le {X Y : Type*} [Fintype Y] [DecidableEq Y] (f : X → Y)
    (bot : Y) {n : ℕ} (i : Fin n) (x x' : Fin n → X) (hxx : ∀ j, j ≠ i → x j = x' j) :
    (monofacts f bot x).card ≤ (monofacts f bot x').card + 2 := by
  have hsub : monofacts f bot x \ {f (x i), f (x' i)} ⊆ monofacts f bot x' := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨hyS, hyi, hyi'⟩ := hy
    simp only [monofacts, Finset.mem_filter, Finset.mem_univ, true_and] at hyS ⊢
    refine ⟨hyS.1, ?_⟩
    have heq : (Finset.univ.filter fun k => f (x' k) = y)
        = Finset.univ.filter fun k => f (x k) = y := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k = i
      · subst hk
        exact ⟨fun h => absurd h.symm hyi', fun h => absurd h.symm hyi⟩
      · rw [hxx k hk]
    rw [heq]
    exact hyS.2
  calc (monofacts f bot x).card
      ≤ (monofacts f bot x \ {f (x i), f (x' i)}).card
          + ({f (x i), f (x' i)} : Finset Y).card :=
        Finset.card_le_card_sdiff_add_card
    _ ≤ (monofacts f bot x').card + 2 :=
        Nat.add_le_add (Finset.card_le_card hsub) Finset.card_le_two

private theorem abs_monofactRate_sub_le {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {n : ℕ} (i : Fin n) (x x' : Fin n → X)
    (hxx : ∀ j, j ≠ i → x j = x' j) :
    |monofactRate f bot x - monofactRate f bot x'| ≤ 2 / n := by
  have h1 : ((monofacts f bot x).card : ℝ) ≤ (monofacts f bot x').card + 2 := by
    exact_mod_cast card_monofacts_le f bot i x x' hxx
  have h2 : ((monofacts f bot x').card : ℝ) ≤ (monofacts f bot x).card + 2 := by
    exact_mod_cast card_monofacts_le f bot i x' x fun j hj => (hxx j hj).symm
  rw [monofactRate_eq, monofactRate_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (Nat.cast_nonneg n)

private theorem monofactRate_le_one {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {n : ℕ} (x : Fin n → X) : monofactRate f bot x ≤ 1 := by
  rw [monofactRate_eq]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rw [div_le_one (by exact_mod_cast hn)]
    have hsub : monofacts f bot x ⊆ Finset.univ.image (f ∘ x) := by
      intro y hy
      simp only [monofacts, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hy.2
      have hk' : k ∈ Finset.univ.filter fun k => f (x k) = y := by
        rw [hk]
        exact Finset.mem_singleton_self k
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk').2⟩
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h

/-- `onlyAtWeight f y k j a` is `[f a = y]` for `j = k` and `[f a ≠ y]` otherwise, so that
`∏ j, onlyAtWeight f y k j (x j)` indicates that `y` occurs in the sample `x` at `k` only. -/
private def onlyAtWeight {X Y : Type*} [DecidableEq Y] (f : X → Y) (y : Y) {n : ℕ}
    (k j : Fin n) (a : X) : ℝ :=
  if j = k then (if f a = y then 1 else 0) else (if f a = y then 0 else 1)

private theorem onlyAtWeight_nonneg {X Y : Type*} [DecidableEq Y] (f : X → Y) (y : Y) {n : ℕ}
    (k j : Fin n) (a : X) : 0 ≤ onlyAtWeight f y k j a := by
  unfold onlyAtWeight
  split_ifs <;> norm_num

private theorem ite_card_eq_one_le {X Y : Type*} [DecidableEq Y] (f : X → Y) {n : ℕ}
    (x : Fin n → X) (y : Y) :
    (if (Finset.univ.filter fun k => f (x k) = y).card = 1 then (1 : ℝ) else 0)
      ≤ ∑ k, ∏ j, onlyAtWeight f y k j (x j) := by
  have hnn : ∀ k, 0 ≤ ∏ j, onlyAtWeight f y k j (x j) := fun k =>
    Finset.prod_nonneg fun j _ => onlyAtWeight_nonneg f y k j (x j)
  split_ifs with h
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    have hmem : ∀ j, f (x j) = y ↔ j = k := by
      intro j
      have h' := congrArg (j ∈ ·) hk
      simpa using h'
    have hk1 : ∏ j, onlyAtWeight f y k j (x j) = 1 :=
      Finset.prod_eq_one fun j _ => by
        unfold onlyAtWeight
        by_cases hj : j = k
        · rw [ite_eq_left hj, ite_eq_left ((hmem j).mpr hj)]
        · rw [ite_eq_right hj, ite_eq_right fun h => hj ((hmem j).mp h)]
    rw [← hk1]
    exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k)
  · exact Finset.sum_nonneg fun k _ => hnn k

private theorem sum_trainProb_mul_prod_onlyAtWeight {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (hD : IsProbVec D) {n : ℕ} (k : Fin n) (y : Y) :
    ∑ x : Fin n → X, trainProb D x * ∏ j, onlyAtWeight f y k j (x j)
      = pushforward f D y * (1 - pushforward f D y) ^ (n - 1) := by
  have h1 : ∀ x : Fin n → X, trainProb D x * ∏ j, onlyAtWeight f y k j (x j)
      = ∏ j, D (x j) * onlyAtWeight f y k j (x j) := by
    intro x
    rw [Finset.prod_mul_distrib]
    rfl
  have h2 : ∑ x : Fin n → X, ∏ j, D (x j) * onlyAtWeight f y k j (x j)
      = ∏ j, ∑ a, D a * onlyAtWeight f y k j a :=
    (Fintype.prod_sum fun j a => D a * onlyAtWeight f y k j a).symm
  have h3 : ∀ j, ∑ a, D a * onlyAtWeight f y k j a
      = if j = k then pushforward f D y else 1 - pushforward f D y := by
    intro j
    unfold onlyAtWeight
    by_cases hj : j = k
    · simp only [ite_eq_left hj]
      exact sum_mul_ite_eq_pushforward f D y
    · simp only [ite_eq_right hj]
      have e : ∀ a, D a * (if f a = y then (0 : ℝ) else 1)
          = D a - D a * (if f a = y then 1 else 0) := by
        intro a
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_sub_distrib, hD.2,
        sum_mul_ite_eq_pushforward]
  rw [Finset.sum_congr rfl fun x _ => h1 x, h2, Finset.prod_congr rfl fun j _ => h3 j,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl,
    Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- The mean of the monofact rate is at most the mean missing mass outside `bot` of `n - 1`
samples. -/
private theorem expect_monofactRate_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) (D : X → ℝ) (hD : IsProbVec D) {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin n → X, trainProb D x * monofactRate f bot x
      ≤ ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - pushforward f D y) ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcard : ∀ x : Fin n → X, ((monofacts f bot x).card : ℝ)
      = ∑ y ∈ Finset.univ.erase bot,
          (if (Finset.univ.filter fun k => f (x k) = y).card = 1 then (1 : ℝ) else 0) := by
    intro x
    rw [Finset.sum_boole]
    congr 2
    ext y
    simp [monofacts, Finset.mem_erase]
  calc ∑ x : Fin n → X, trainProb D x * monofactRate f bot x
      = ∑ x : Fin n → X, trainProb D x * ((∑ y ∈ Finset.univ.erase bot,
          (if (Finset.univ.filter fun k => f (x k) = y).card = 1 then (1 : ℝ) else 0)) / n) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [monofactRate_eq, hcard]
    _ ≤ ∑ x : Fin n → X, trainProb D x * ((∑ y ∈ Finset.univ.erase bot, ∑ k,
          ∏ j, onlyAtWeight f y k j (x j)) / n) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (trainProb_nonneg hD.1 x)
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun y _ => ite_card_eq_one_le f x y) (Nat.cast_nonneg n)
    _ = (∑ y ∈ Finset.univ.erase bot, ∑ k : Fin n, ∑ x : Fin n → X, trainProb D x *
          ∏ j, onlyAtWeight f y k j (x j)) / n := by
        have e1 : ∀ x : Fin n → X, trainProb D x * ((∑ y ∈ Finset.univ.erase bot, ∑ k,
            ∏ j, onlyAtWeight f y k j (x j)) / n)
            = (∑ y ∈ Finset.univ.erase bot, ∑ k,
                trainProb D x * ∏ j, onlyAtWeight f y k j (x j)) / n := by
          intro x
          rw [mul_div_assoc', Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_div, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - pushforward f D y) ^ (n - 1) := by
        simp only [sum_trainProb_mul_prod_onlyAtWeight f D hD, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hn0]

/-- McDiarmid's inequality for the monofact rate of `n ≥ 1` documents drawn from `D`: changing one
document changes it by at most `2 / n`, so it exceeds its mean by at least `t > 0` with probability
at most `exp (-(n t² / 2))`. -/
private theorem sum_trainProb_mul_ite_le_monofactRate_sub {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (f : X → Y) (bot : Y) (D : X → ℝ) (hD : IsProbVec D) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    ∑ x : Fin n → X, trainProb D x *
        (if t ≤ monofactRate f bot x - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z
          then (1 : ℝ) else 0)
      ≤ Real.exp (-(n * t ^ 2 / 2)) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have h := hD.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  have hmc := MathlibExt.Probability.McDiarmid.mcdiarmid_one_sided_finite_iid D hD.1 hD.2
    (monofactRate f bot) (fun _ => 2 / (n : ℝ)) (fun _ => by positivity) t ht
    (fun i x x' hxx => abs_monofactRate_sub_le f bot i x x' hxx)
  dsimp only at hmc
  have hc : ∑ _i : Fin n, (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  calc ∑ x : Fin n → X, trainProb D x *
        (if t ≤ monofactRate f bot x - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z
          then (1 : ℝ) else 0)
      = ∑ x ∈ Finset.univ.filter (fun x => decide (t ≤ monofactRate f bot x
          - ∑ z : Fin n → X, (∏ k, D (z k)) * monofactRate f bot z)), ∏ i, D (x i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero]
        rfl
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ _i : Fin n, (2 / (n : ℝ)) ^ 2) := hmc
    _ = Real.exp (-(n * t ^ 2 / 2)) := by
        rw [hc]
        congr 1
        field_simp
        ring

/-! ### The seen mass -/

private theorem sum_fin_succ {X : Type*} [Fintype X] {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) :
    ∑ x : Fin (n + 1) → X, F x = ∑ a : X, ∑ x : Fin n → X, F (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]

private theorem image_cons {X Y : Type*} [DecidableEq Y] {n : ℕ} (f : X → Y) (a : X)
    (x : Fin n → X) :
    Finset.univ.image (f ∘ (Fin.cons a x : Fin (n + 1) → X))
      = insert (f a) (Finset.univ.image (f ∘ x)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Finset.mem_insert, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, eq_comm]

/-- `∏ (A + C) ≥ ∏ A + ∑_z C z ∏_{y ≠ z} A y` for nonnegative `A` and `C`. -/
private theorem prod_add_ge {Y : Type*} [DecidableEq Y] (T : Finset Y) (A C : Y → ℝ)
    (hA : ∀ y, 0 ≤ A y) (hC : ∀ y, 0 ≤ C y) :
    ∏ y ∈ T, A y + ∑ z ∈ T, C z * ∏ y ∈ T.erase z, A y ≤ ∏ y ∈ T, (A y + C y) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert w T hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw, Finset.prod_insert hw,
      Finset.erase_insert hw]
    have hS : ∑ z ∈ T, C z * ∏ y ∈ (insert w T).erase z, A y
        = A w * ∑ z ∈ T, C z * ∏ y ∈ T.erase z, A y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzw : w ≠ z := fun h => hw (h ▸ hz)
      rw [Finset.erase_insert_of_ne hzw,
        Finset.prod_insert fun h => hw (Finset.mem_of_mem_erase h)]
      ring
    rw [hS]
    have hP : 0 ≤ ∏ y ∈ T, A y := Finset.prod_nonneg fun y _ => hA y
    have hSum : 0 ≤ ∑ z ∈ T, C z * ∏ y ∈ T.erase z, A y :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hC z) (Finset.prod_nonneg fun y _ => hA y)
    nlinarith [mul_le_mul_of_nonneg_left ih (add_nonneg (hA w) (hC w)), mul_nonneg (hC w) hSum,
      mul_nonneg (hC w) hP]

/-- One step of the induction in `sum_trainProb_mul_prod_le`: averaging over the first draw. -/
private theorem sum_mul_prod_erase_le {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (hD : IsProbVec D) (h : Y → ℝ) (hh : ∀ y, 0 ≤ h y) (n : ℕ)
    (T : Finset Y) :
    ∑ a, D a * ((if f a ∈ T then 1 + h (f a) else 1) *
        ∏ y ∈ T.erase (f a), (1 + h y * (1 - (1 - pushforward f D y) ^ n)))
      ≤ ∏ y ∈ T, (1 + h y * (1 - (1 - pushforward f D y) ^ (n + 1))) := by
  have hp0 : ∀ y, 0 ≤ pushforward f D y := pushforward_nonneg f hD.1
  have hp1 : ∀ y, pushforward f D y ≤ 1 := pushforward_le_one f hD
  have hr0 : ∀ y, 0 ≤ (1 - pushforward f D y) ^ n := fun y => pow_nonneg (by linarith [hp1 y]) n
  have hr1 : ∀ y, (1 - pushforward f D y) ^ n ≤ 1 := fun y =>
    pow_le_one₀ (by linarith [hp1 y]) (by linarith [hp0 y])
  set A : Y → ℝ := fun y => 1 + h y * (1 - (1 - pushforward f D y) ^ n) with hA_def
  set C : Y → ℝ := fun y => h y * pushforward f D y * (1 - pushforward f D y) ^ n with hC_def
  have hA0 : ∀ y, 0 ≤ A y := fun y =>
    add_nonneg zero_le_one (mul_nonneg (hh y) (by linarith [hr1 y]))
  have hC0 : ∀ y, 0 ≤ C y := fun y => mul_nonneg (mul_nonneg (hh y) (hp0 y)) (hr0 y)
  have hAC : ∀ y, 1 + h y * (1 - (1 - pushforward f D y) ^ (n + 1)) = A y + C y := by
    intro y
    simp only [hA_def, hC_def]
    ring
  set G : Y → ℝ := fun z => (if z ∈ T then 1 + h z else 1) * ∏ y ∈ T.erase z, A y with hG_def
  have hmaps : ∀ a ∈ (Finset.univ : Finset X), f a ∈ Finset.univ.image f := fun a ha =>
    Finset.mem_image_of_mem f ha
  have hfib : ∑ a, D a * G (f a) = ∑ z ∈ Finset.univ.image f, pushforward f D z * G z := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold pushforward
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  have hpt : ∀ z, pushforward f D z * G z = pushforward f D z * ∏ y ∈ T, A y
      + (if z ∈ T then C z * ∏ y ∈ T.erase z, A y else 0) := by
    intro z
    by_cases hz : z ∈ T
    · simp only [hG_def, ite_eq_left hz]
      rw [← Finset.mul_prod_erase T A hz]
      simp only [hA_def, hC_def]
      ring
    · simp only [hG_def, ite_eq_right hz, Finset.erase_eq_of_notMem hz]
      ring
  have hmass : ∑ z ∈ Finset.univ.image f, pushforward f D z = 1 :=
    (Finset.sum_fiberwise_of_maps_to hmaps D).trans hD.2
  calc ∑ a, D a * ((if f a ∈ T then 1 + h (f a) else 1) * ∏ y ∈ T.erase (f a), A y)
      = ∑ z ∈ Finset.univ.image f, pushforward f D z * G z := hfib
    _ = ∏ y ∈ T, A y + ∑ z ∈ Finset.univ.image f ∩ T, C z * ∏ y ∈ T.erase z, A y := by
      rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_add_distrib, ← Finset.sum_mul,
        hmass, one_mul, Finset.sum_ite_mem]
    _ ≤ ∏ y ∈ T, A y + ∑ z ∈ T, C z * ∏ y ∈ T.erase z, A y :=
      add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun z _ _ => mul_nonneg (hC0 z) (Finset.prod_nonneg fun y _ => hA0 y))
    _ ≤ ∏ y ∈ T, (A y + C y) := prod_add_ge T A C hA0 hC0
    _ = ∏ y ∈ T, (1 + h y * (1 - (1 - pushforward f D y) ^ (n + 1))) :=
      Finset.prod_congr rfl fun y _ => (hAC y).symm

/-- The seen indicators `[y ∈ f (x)]` are negatively dependent in the sense needed for the
exponential moment of the seen mass: for `h ≥ 0`,
`E ∏_{y ∈ T} (1 + h y [y seen]) ≤ ∏_{y ∈ T} (1 + h y Pr[y seen])`. -/
private theorem sum_trainProb_mul_prod_le {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (hD : IsProbVec D) (h : Y → ℝ)
    (hh : ∀ y, 0 ≤ h y) (n : ℕ) :
    ∀ T : Finset Y, ∑ x : Fin n → X, trainProb D x *
        ∏ y ∈ T, (1 + h y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0))
      ≤ ∏ y ∈ T, (1 + h y * (1 - (1 - pushforward f D y) ^ n)) := by
  induction n with
  | zero =>
    intro T
    simp [trainProb]
  | succ n ih =>
    intro T
    have hprod : ∀ (a : X) (x : Fin n → X),
        ∏ y ∈ T, (1 + h y * (if y ∈ Finset.univ.image (f ∘ (Fin.cons a x : Fin (n + 1) → X))
          then 1 else 0))
          = (if f a ∈ T then 1 + h (f a) else 1) *
            ∏ y ∈ T.erase (f a), (1 + h y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)) := by
      intro a x
      rw [image_cons]
      by_cases hz : f a ∈ T
      · rw [ite_eq_left hz, ← Finset.mul_prod_erase T _ hz,
          ite_eq_left (Finset.mem_insert_self _ _), mul_one]
        congr 1
        refine Finset.prod_congr rfl fun y hy => ?_
        simp only [Finset.mem_insert, Finset.ne_of_mem_erase hy, false_or]
      · rw [ite_eq_right hz, one_mul, Finset.erase_eq_of_notMem hz]
        refine Finset.prod_congr rfl fun y hy => ?_
        have hne : y ≠ f a := fun h => hz (h ▸ hy)
        simp only [Finset.mem_insert, hne, false_or]
    rw [sum_fin_succ]
    calc ∑ a, ∑ x : Fin n → X, trainProb D (Fin.cons a x : Fin (n + 1) → X) *
          ∏ y ∈ T, (1 + h y * (if y ∈ Finset.univ.image (f ∘ (Fin.cons a x : Fin (n + 1) → X))
            then 1 else 0))
        = ∑ a, D a * (if f a ∈ T then 1 + h (f a) else 1) * ∑ x : Fin n → X, trainProb D x *
            ∏ y ∈ T.erase (f a), (1 + h y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [trainProb_cons, hprod]
          ring
      _ ≤ ∑ a, D a * (if f a ∈ T then 1 + h (f a) else 1) *
            ∏ y ∈ T.erase (f a), (1 + h y * (1 - (1 - pushforward f D y) ^ n)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) ?_
          refine mul_nonneg (hD.1 a) ?_
          split_ifs <;> linarith [hh (f a)]
      _ = ∑ a, D a * ((if f a ∈ T then 1 + h (f a) else 1) *
            ∏ y ∈ T.erase (f a), (1 + h y * (1 - (1 - pushforward f D y) ^ n))) :=
          Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
      _ ≤ _ := sum_mul_prod_erase_le f D hD h hh n T

private theorem exp_neg_le {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hu
  have hpos : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have hid : (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 := by ring
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos u)]
  nlinarith [pow_nonneg hu 4, mul_le_mul_of_nonneg_left hq hpos.le]

/-- The exponential moment of one seen indicator: for `u ≥ 0` and `r ≥ 0`,
`1 + (e^u - 1) (1 - r) ≤ exp (u (1 - r) + r u ^ 2 / 2)`. -/
private theorem one_add_mul_le_exp {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    1 + (Real.exp u - 1) * (1 - r) ≤ Real.exp (u * (1 - r) + r * u ^ 2 / 2) := by
  have h1 := exp_neg_le hu
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 1 + (Real.exp u - 1) * (1 - r) = Real.exp u * (1 - r * (1 - Real.exp (-u))) := by
    linear_combination (-r) * hmul
  have h2 : 1 - r * (1 - Real.exp (-u)) ≤ Real.exp (-(r * (1 - Real.exp (-u)))) := by
    linarith [Real.add_one_le_exp (-(r * (1 - Real.exp (-u))))]
  have h3 : -(r * (1 - Real.exp (-u))) ≤ -(r * (u - u ^ 2 / 2)) := by
    have h4 : u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hr]
  calc 1 + (Real.exp u - 1) * (1 - r) = Real.exp u * (1 - r * (1 - Real.exp (-u))) := hE
    _ ≤ Real.exp u * Real.exp (-(r * (1 - Real.exp (-u)))) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
    _ ≤ Real.exp u * Real.exp (-(r * (u - u ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (Real.exp_pos u).le
    _ = Real.exp (u * (1 - r) + r * u ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Chernoff bound for the seen mass `W = ∑_{y ∈ T} p y [y seen]` above its mean
`∑_{y ∈ T} p y (1 - (1 - p y) ^ n)`, with variance proxy `∑_{y ∈ T} p y ^ 2 (1 - p y) ^ n`. -/
private theorem seen_mass_tail_le {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (D : X → ℝ) (hD : IsProbVec D) (n : ℕ) (T : Finset Y) (b t : ℝ)
    (ht : 0 ≤ t) :
    ∑ x : Fin n → X, trainProb D x *
        (if ∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b ≤
            ∑ y ∈ T, pushforward f D y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)
          then (1 : ℝ) else 0)
      ≤ Real.exp (-(t * b) + t ^ 2 / 2 *
          ∑ y ∈ T, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n) := by
  have hp0 : ∀ y, 0 ≤ pushforward f D y := pushforward_nonneg f hD.1
  have hp1 : ∀ y, pushforward f D y ≤ 1 := pushforward_le_one f hD
  have hh : ∀ y, 0 ≤ Real.exp (t * pushforward f D y) - 1 := fun y =>
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hp0 y)))
  have hind : ∀ x : Fin n → X,
      (if ∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b ≤
          ∑ y ∈ T, pushforward f D y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)
        then (1 : ℝ) else 0)
      ≤ Real.exp (-(t * (∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b)))
        * ∏ y ∈ T, (1 + (Real.exp (t * pushforward f D y) - 1) *
          (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)) := by
    intro x
    have hprod : ∏ y ∈ T, (1 + (Real.exp (t * pushforward f D y) - 1) *
        (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0))
        = Real.exp (t * ∑ y ∈ T, pushforward f D y *
          (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hprod, ← Real.exp_add]
    split_ifs with hc
    · exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hc ht])
    · exact (Real.exp_pos _).le
  calc ∑ x : Fin n → X, trainProb D x *
        (if ∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b ≤
            ∑ y ∈ T, pushforward f D y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)
          then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n → X, trainProb D x *
          (Real.exp (-(t * (∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n)
            + b))) * ∏ y ∈ T, (1 + (Real.exp (t * pushforward f D y) - 1) *
              (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0))) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hind x) (trainProb_nonneg hD.1 x)
    _ = Real.exp (-(t * (∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b)))
          * ∑ x : Fin n → X, trainProb D x * ∏ y ∈ T, (1 + (Real.exp (t * pushforward f D y)
            - 1) * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ Real.exp (-(t * (∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b)))
          * ∏ y ∈ T, (1 + (Real.exp (t * pushforward f D y) - 1) *
            (1 - (1 - pushforward f D y) ^ n)) :=
        mul_le_mul_of_nonneg_left (sum_trainProb_mul_prod_le f D hD _ hh n T) (Real.exp_pos _).le
    _ ≤ Real.exp (-(t * (∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) + b)))
          * ∏ y ∈ T, Real.exp (t * pushforward f D y * (1 - (1 - pushforward f D y) ^ n)
            + (1 - pushforward f D y) ^ n * (t * pushforward f D y) ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun y _ => ?_) fun y _ => ?_)
          (Real.exp_pos _).le
        · have hr1 : (1 - pushforward f D y) ^ n ≤ 1 :=
            pow_le_one₀ (by linarith [hp1 y]) (by linarith [hp0 y])
          exact add_nonneg zero_le_one (mul_nonneg (hh y) (by linarith))
        · exact one_add_mul_le_exp (mul_nonneg ht (hp0 y))
            (pow_nonneg (by linarith [hp1 y]) n)
    _ = Real.exp (-(t * b) + t ^ 2 / 2 *
          ∑ y ∈ T, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib]
        congr 1
        have e1 : ∑ y ∈ T, t * pushforward f D y * (1 - (1 - pushforward f D y) ^ n)
            = t * ∑ y ∈ T, pushforward f D y * (1 - (1 - pushforward f D y) ^ n) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        have e2 : ∑ y ∈ T, (1 - pushforward f D y) ^ n * (t * pushforward f D y) ^ 2 / 2
            = t ^ 2 / 2 * ∑ y ∈ T, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [e1, e2]
        ring

private theorem mul_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    p * (1 - p) ^ m ≤ Real.exp (-1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 - p) ^ m ≤ Real.exp (-(m * p)) := by
    calc (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) m
      _ = Real.exp (-(m * p)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  rw [le_div_iff₀ hm']
  calc p * (1 - p) ^ m * m ≤ p * Real.exp (-(m * p)) * m := by gcongr
    _ = m * p * Real.exp (-(m * p)) := by ring
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _

private theorem sub_mul_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) :
    p * (1 - p) ^ (n - 1) - p * (1 - p) ^ n ≤ p * (Real.exp (-1) / ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := mul_one_sub_pow_le hp0 hp1 (show 1 ≤ m by omega)
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast
  rw [add_sub_cancel_right]
  have e : p * (1 - p) ^ m - p * ((1 - p) ^ m * (1 - p)) = p * (p * (1 - p) ^ m) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h hp0

/-! ### The Good–Turing bound -/

/-- The seen mass `W = ∑_{y ≠ bot} p y [y seen]` of `n ≥ 1` documents drawn from `D`, where
`p = pushforward f D`, exceeds its mean `∑_{y ≠ bot} p y (1 - (1 - p y) ^ n)` by at least `ε ≥ 0`
with probability at most `exp (-(e / 2) n ε²)`: the variance proxy of `seen_mass_tail_le` is at
most `1 / (e n)`. -/
private theorem sum_trainProb_mul_ite_add_le_seen {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (f : X → Y) (bot : Y) (D : X → ℝ) (hD : IsProbVec D) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x : Fin n → X, trainProb D x *
        (if ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - (1 - pushforward f D y) ^ n)
            + ε ≤ ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0)
          then (1 : ℝ) else 0)
      ≤ Real.exp (-(Real.exp 1 / 2 * n * ε ^ 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : ∀ y, 0 ≤ pushforward f D y := pushforward_nonneg f hD.1
  have hpT : ∑ y ∈ Finset.univ.erase bot, pushforward f D y ≤ 1 := by
    rw [← (isProbVec_pushforward f hD).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hp0 y
  have hV : ∑ y ∈ Finset.univ.erase bot, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n
      ≤ Real.exp (-1) / n := by
    calc ∑ y ∈ Finset.univ.erase bot, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n
        ≤ ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (Real.exp (-1) / n) :=
          Finset.sum_le_sum fun y _ => by
            have h := mul_one_sub_pow_le (hp0 y) (pushforward_le_one f hD y) hn
            calc pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n
                = pushforward f D y * (pushforward f D y * (1 - pushforward f D y) ^ n) := by
                  ring
              _ ≤ pushforward f D y * (Real.exp (-1) / n) :=
                  mul_le_mul_of_nonneg_left h (hp0 y)
      _ = (∑ y ∈ Finset.univ.erase bot, pushforward f D y) * (Real.exp (-1) / n) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (Real.exp (-1) / n) := mul_le_mul_of_nonneg_right hpT (by positivity)
      _ = Real.exp (-1) / n := one_mul _
  have hEE : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have key : (Real.exp 1 * n * ε) ^ 2 / 2 * (Real.exp (-1) / n)
      = Real.exp 1 / 2 * n * ε ^ 2 * (Real.exp 1 * Real.exp (-1)) := by
    field_simp
  rw [hEE, mul_one] at key
  refine (seen_mass_tail_le f D hD n (Finset.univ.erase bot) ε (Real.exp 1 * n * ε)
    (by positivity)).trans (Real.exp_le_exp.mpr ?_)
  calc -(Real.exp 1 * n * ε * ε) + (Real.exp 1 * n * ε) ^ 2 / 2 *
        ∑ y ∈ Finset.univ.erase bot, pushforward f D y ^ 2 * (1 - pushforward f D y) ^ n
      ≤ -(Real.exp 1 * n * ε * ε) + (Real.exp 1 * n * ε) ^ 2 / 2 * (Real.exp (-1) / n) := by
        gcongr
    _ = -(Real.exp 1 / 2 * n * ε ^ 2) := by
        rw [key]
        ring

/-- For a sample of `n ≥ 1` documents drawn from `D` and `0 < δ ≤ 1`, the probability that the
missing facts rate `p(U) = ∑_{y ∉ O} p y`, for `p = pushforward f D` and the observed factoids
`O = observed f bot x`, is below the monofact rate minus `√(6 ln (6 / δ) / n)` is at most
`δ / 3`. -/
private theorem sum_trainProb_mul_ite_lt_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (f : X → Y) (bot : Y) (D : X → ℝ) (hD : IsProbVec D) (δ : ℝ) (n : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n) :
    ∑ x : Fin n → X, trainProb D x *
        (if ∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y <
            monofactRate f bot x - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ))
          then (1 : ℝ) else 0)
      ≤ δ / 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog6 : (1.38 : ℝ) < Real.log 6 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h46 : Real.log 4 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have hL6 : Real.log 6 ≤ Real.log (6 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hexpL : Real.exp (-Real.log (6 / δ)) = δ / 6 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hM0 : ∀ x : Fin n → X, 0 ≤ ∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y :=
    fun x => Finset.sum_nonneg fun y _ => pushforward_nonneg f hD.1 y
  set L := Real.log (6 / δ)
  have hL0 : 0 < L := by linarith
  by_cases hbig : 1 ≤ 6 * L / n
  · have hε1 : 1 ≤ Real.sqrt (6 * L / n) := Real.one_le_sqrt.mpr hbig
    have hzero : ∀ x : Fin n → X, ¬ (∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y <
        monofactRate f bot x - Real.sqrt (6 * L / n)) := fun x h => by
      linarith [monofactRate_le_one f bot x, hM0 x]
    calc _ = ∑ x : Fin n → X, (0 : ℝ) :=
          Finset.sum_congr rfl fun x _ => by rw [ite_eq_right (hzero x), mul_zero]
      _ ≤ δ / 3 := by
          rw [Finset.sum_const_zero]
          positivity
  have h6L : 6 * L < n := by
    have h := not_le.mp hbig
    rwa [div_lt_one (by positivity)] at h
  have hn9 : (9 : ℝ) ≤ n := by
    have h8 : (8 : ℝ) < n := by linarith
    have h8' : 8 < n := by exact_mod_cast h8
    exact_mod_cast h8'
  have hp0 : ∀ y, 0 ≤ pushforward f D y := pushforward_nonneg f hD.1
  have hp1 : ∀ y, pushforward f D y ≤ 1 := pushforward_le_one f hD
  have hpT : ∑ y ∈ Finset.univ.erase bot, pushforward f D y ≤ 1 := by
    rw [← (isProbVec_pushforward f hD).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hp0 y
  have hG := expect_monofactRate_le f bot D hD hn
  have hMW : ∀ x : Fin n → X, ∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y
      = ∑ y ∈ Finset.univ.erase bot, pushforward f D y - ∑ y ∈ Finset.univ.erase bot,
          pushforward f D y * (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0) := by
    intro x
    have hset : Finset.univ \ observed f bot x
        = (Finset.univ.erase bot).filter fun y => y ∉ Finset.univ.image (f ∘ x) := by
      ext y
      simp only [observed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_filter, Finset.mem_erase, not_or, and_true]
      tauto
    rw [hset, Finset.sum_filter, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp_all
  have hEW : ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - (1 - pushforward f D y) ^ n)
      = ∑ y ∈ Finset.univ.erase bot, pushforward f D y
        - ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - pushforward f D y) ^ n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hbias : ∑ y ∈ Finset.univ.erase bot,
        pushforward f D y * (1 - pushforward f D y) ^ (n - 1)
      - ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (1 - pushforward f D y) ^ n
      ≤ Real.exp (-1) / ((n : ℝ) - 1) := by
    have hn2 : 2 ≤ n := by
      have h : (1 : ℝ) < n := by linarith
      have h' : 1 < n := by exact_mod_cast h
      omega
    rw [← Finset.sum_sub_distrib]
    calc ∑ y ∈ Finset.univ.erase bot, (pushforward f D y * (1 - pushforward f D y) ^ (n - 1)
          - pushforward f D y * (1 - pushforward f D y) ^ n)
        ≤ ∑ y ∈ Finset.univ.erase bot, pushforward f D y * (Real.exp (-1) / ((n : ℝ) - 1)) :=
          Finset.sum_le_sum fun y _ => sub_mul_one_sub_pow_le (hp0 y) (hp1 y) hn2
      _ = (∑ y ∈ Finset.univ.erase bot, pushforward f D y) * (Real.exp (-1) / ((n : ℝ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (Real.exp (-1) / ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hpT (div_nonneg (Real.exp_pos _).le (by linarith))
      _ = _ := one_mul _
  have he1 : Real.exp (-1) ≤ 0.37 := by
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (-1)]
  set u := Real.sqrt (L / n)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = L / n := Real.sq_sqrt (by positivity)
  have hupos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hεu : 22 / 9 * u ≤ Real.sqrt (6 * L / n) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    refine mul_le_mul_of_nonneg_right ?_ hu0
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hbias2 : Real.exp (-1) / ((n : ℝ) - 1) ≤ 11 / 72 * u := by
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    refine (div_le_div_of_nonneg_right he1 hn1.le).trans ?_
    rw [div_le_iff₀ hn1]
    have hL138 : (1.38 : ℝ) ≤ L := by linarith
    have hkey : (0.37 : ℝ) ^ 2 * (5184 * n) ≤ 121 * L * ((n : ℝ) - 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hL138 (sq_nonneg ((n : ℝ) - 1)),
        mul_nonneg (sub_nonneg.mpr hn9) (sub_nonneg.mpr hn9)]
    have hsq : (0.37 : ℝ) ^ 2 ≤ (11 / 72 * u * ((n : ℝ) - 1)) ^ 2 := by
      have e : (11 / 72 * u * ((n : ℝ) - 1)) ^ 2
          = 121 * L * ((n : ℝ) - 1) ^ 2 / (5184 * n) := by
        rw [mul_pow, mul_pow, hu2]
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      exact hkey
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp hsq
  have hMc : ∑ x : Fin n → X, trainProb D x *
      (if 17 / 12 * u ≤ monofactRate f bot x
          - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z then (1 : ℝ) else 0)
      ≤ δ / 6 := by
    refine (sum_trainProb_mul_ite_le_monofactRate_sub f bot D hD hn
      (by positivity : (0 : ℝ) < 17 / 12 * u)).trans ?_
    rw [← hexpL]
    refine Real.exp_le_exp.mpr ?_
    have e : (n : ℝ) * (17 / 12 * u) ^ 2 / 2 = 289 / 288 * L := by
      rw [mul_pow, hu2]
      field_simp
      ring
    rw [e]
    linarith
  have hCh : ∑ x : Fin n → X, trainProb D x *
      (if ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
            (1 - (1 - pushforward f D y) ^ n) + 7 / 8 * u ≤
          ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
            (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0) then (1 : ℝ) else 0)
      ≤ δ / 6 := by
    refine (sum_trainProb_mul_ite_add_le_seen f bot D hD hn
      (by positivity : (0 : ℝ) ≤ 7 / 8 * u)).trans ?_
    rw [← hexpL]
    refine Real.exp_le_exp.mpr ?_
    have e : Real.exp 1 / 2 * n * (7 / 8 * u) ^ 2 = 49 / 128 * (Real.exp 1 * L) := by
      rw [mul_pow, hu2]
      field_simp
      ring
    have he : (2.7182818283 : ℝ) * L ≤ Real.exp 1 * L :=
      mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le hL0.le
    rw [e]
    linarith
  have hpt : ∀ x : Fin n → X,
      (if ∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y <
          monofactRate f bot x - Real.sqrt (6 * L / n) then (1 : ℝ) else 0)
      ≤ (if 17 / 12 * u ≤ monofactRate f bot x
            - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z then (1 : ℝ) else 0)
        + (if ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (1 - (1 - pushforward f D y) ^ n) + 7 / 8 * u ≤
            ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0) then (1 : ℝ) else 0) := by
    intro x
    have hW := hMW x
    split_ifs <;> linarith
  calc ∑ x : Fin n → X, trainProb D x *
        (if ∑ y ∈ Finset.univ \ observed f bot x, pushforward f D y <
            monofactRate f bot x - Real.sqrt (6 * L / n) then (1 : ℝ) else 0)
      ≤ ∑ x : Fin n → X, trainProb D x *
          ((if 17 / 12 * u ≤ monofactRate f bot x
            - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z then (1 : ℝ) else 0)
          + (if ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (1 - (1 - pushforward f D y) ^ n) + 7 / 8 * u ≤
            ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (trainProb_nonneg hD.1 x)
    _ = ∑ x : Fin n → X, trainProb D x *
          (if 17 / 12 * u ≤ monofactRate f bot x
            - ∑ z : Fin n → X, trainProb D z * monofactRate f bot z then (1 : ℝ) else 0)
        + ∑ x : Fin n → X, trainProb D x *
          (if ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (1 - (1 - pushforward f D y) ^ n) + 7 / 8 * u ≤
            ∑ y ∈ Finset.univ.erase bot, pushforward f D y *
              (if y ∈ Finset.univ.image (f ∘ x) then 1 else 0) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
    _ ≤ δ / 6 + δ / 6 := add_le_add hMc hCh
    _ = δ / 3 := by ring

/-! ### Theorem 1 under sparsity and regularity -/

private theorem observed_subset_facts {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {D : X → ℝ} (hD : ∀ a, 0 ≤ D a) {n : ℕ} {x : Fin n → X}
    (hx : 0 < trainProb D x) : observed f bot x ⊆ facts f bot D := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    calc 0 < D (x k) := pos_of_trainProb_pos hD hx k
      _ ≤ pushforward f D ((f ∘ x) k) :=
        Finset.single_le_sum (fun a _ => hD a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ hy

private theorem observed_subset_facts_and_card_le {X Y ι : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [DecidableEq Y] (f : X → Y) (bot : Y) (w : ι → ℝ) (D : ι → X → ℝ) (s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ i a, 0 ≤ D i a) (hsparse : IsSparse f bot w D s) {n : ℕ}
    (x : Fin n → X) (i : ι) (hi : 0 < w i * trainProb (D i) x) :
    observed f bot x ⊆ facts f bot (D i) ∧
      ((facts f bot (D i)).card : ℝ) ≤ Real.exp (-s) * (Finset.univ \ observed f bot x).card := by
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) fun h => by
    rw [← h, zero_mul] at hi
    exact lt_irrefl 0 hi
  have hPi : 0 < trainProb (D i) x := lt_of_le_of_ne (trainProb_nonneg (hD i) x) fun h => by
    rw [← h, mul_zero] at hi
    exact lt_irrefl 0 hi
  have hsub := observed_subset_facts f bot (hD i) hPi
  refine ⟨hsub, (hsparse i hwi).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)⟩
  exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub)

/-- Theorem 1 for the posterior over worlds given a sample `x`, with the two maxima bounded by
`e^{-s}` and `e^{-s} / |O|` through regularity and sparsity, multiplied by the probability
`∑ i, w i * trainProb (D i) x` of `x`. -/
private theorem sum_mul_max_gap_le {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    [DecidableEq Y] (f : X → Y) (bot : Y) (w : ι → ℝ) (D : ι → X → ℝ) (s : ℝ) (b n : ℕ)
    (hw : IsProbVec w) (hD : ∀ i, IsProbVec (D i))
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n)
    (x : Fin n → X) (g : Y → ℝ) (hg : IsProbVec g) :
    ∑ i, w i * trainProb (D i) x *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
          - mis b g (pushforward f (D i)) - ∑ y ∈ hallucinations f bot (D i), g y) 0
      ≤ 2 * Real.exp (-s) * ∑ i, w i * trainProb (D i) x := by
  have ht0 : ∀ i, 0 ≤ w i * trainProb (D i) x := fun i =>
    mul_nonneg (hw.1 i) (trainProb_nonneg (hD i).1 x)
  rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht0 i).eq_or_lt with hZ | hZ
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht0 i).mp hZ.symm
    rw [← hZ, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [hall i hi, zero_mul]
  have hbotO : bot ∈ observed f bot x := Finset.mem_union_right _ (Finset.mem_singleton_self bot)
  have hOc : (0 : ℝ) < (observed f bot x).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨bot, hbotO⟩
  have hkey := fun i hi =>
    observed_subset_facts_and_card_le f bot w D s hw.1 (fun i => (hD i).1) hsparse x i hi
  have hw' : IsProbVec fun i => w i * trainProb (D i) x / ∑ j, w j * trainProb (D j) x :=
    ⟨fun i => div_nonneg (ht0 i) hZ.le, by rw [← Finset.sum_div, div_self hZ.ne']⟩
  have hα : ∀ y ∈ Finset.univ \ observed f bot x,
      ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)),
        w i * trainProb (D i) x / ∑ j, w j * trainProb (D j) x ≤ Real.exp (-s) := by
    intro y hy
    have hyO : y ∉ observed f bot x := (Finset.mem_sdiff.mp hy).2
    have hUpos : (0 : ℝ) < (Finset.univ \ observed f bot x).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
    have hreg1 : ∀ y' ∈ Finset.univ \ observed f bot x,
        ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)), w i * trainProb (D i) x
          = ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w i * trainProb (D i) x :=
      fun y' hy' => hreg.1 x hZ y' (Finset.mem_sdiff.mp hy').2 y hyO
    have hcount : ((Finset.univ \ observed f bot x).card : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w i * trainProb (D i) x
        ≤ (Finset.univ \ observed f bot x).card *
          (Real.exp (-s) * ∑ j, w j * trainProb (D j) x) := by
      calc ((Finset.univ \ observed f bot x).card : ℝ) *
            ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w i * trainProb (D i) x
          = ∑ y' ∈ Finset.univ \ observed f bot x,
              ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)),
                w i * trainProb (D i) x := by
            rw [Finset.sum_congr rfl hreg1, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i, w i * trainProb (D i) x *
              (((Finset.univ \ observed f bot x).filter
                fun y' => y' ∈ facts f bot (D i)).card : ℝ) := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ i, w i * trainProb (D i) x *
              (Real.exp (-s) * (Finset.univ \ observed f bot x).card) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rcases (ht0 i).eq_or_lt with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · refine mul_le_mul_of_nonneg_left ?_ (ht0 i)
              calc (((Finset.univ \ observed f bot x).filter
                    fun y' => y' ∈ facts f bot (D i)).card : ℝ)
                  ≤ (facts f bot (D i)).card := by
                    exact_mod_cast Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
                _ ≤ _ := (hkey i hpos).2
        _ = (Finset.univ \ observed f bot x).card *
              (Real.exp (-s) * ∑ j, w j * trainProb (D j) x) := by
            rw [← Finset.sum_mul]
            ring
    rw [← Finset.sum_div, div_le_iff₀ hZ]
    exact le_of_mul_le_mul_left hcount hUpos
  have hβ : ∀ y ∈ Finset.univ \ observed f bot x,
      ∑ i, w i * trainProb (D i) x / (∑ j, w j * trainProb (D j) x) * pushforward f (D i) y
        ≤ Real.exp (-s) / (observed f bot x).card := by
    intro y hy
    have hyO : y ∉ observed f bot x := (Finset.mem_sdiff.mp hy).2
    have hreg2 : ∀ y' ∈ Finset.univ \ observed f bot x,
        ∑ i, w i * trainProb (D i) x * pushforward f (D i) y'
          = ∑ i, w i * trainProb (D i) x * pushforward f (D i) y :=
      fun y' hy' => hreg.2 x hZ y' (Finset.mem_sdiff.mp hy').2 y hyO
    have hd0 : 0 ≤ ∑ i, w i * trainProb (D i) x * pushforward f (D i) y :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ht0 i) (pushforward_nonneg f (hD i).1 y)
    have hUd : ((Finset.univ \ observed f bot x).card : ℝ) *
        ∑ i, w i * trainProb (D i) x * pushforward f (D i) y
        ≤ ∑ j, w j * trainProb (D j) x := by
      calc ((Finset.univ \ observed f bot x).card : ℝ) *
            ∑ i, w i * trainProb (D i) x * pushforward f (D i) y
          = ∑ y' ∈ Finset.univ \ observed f bot x,
              ∑ i, w i * trainProb (D i) x * pushforward f (D i) y' := by
            rw [Finset.sum_congr rfl hreg2, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i, w i * trainProb (D i) x *
              ∑ y' ∈ Finset.univ \ observed f bot x, pushforward f (D i) y' := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ i, w i * trainProb (D i) x * 1 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ht0 i)
            calc ∑ y' ∈ Finset.univ \ observed f bot x, pushforward f (D i) y'
                ≤ ∑ y', pushforward f (D i) y' :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun z _ _ => pushforward_nonneg f (hD i).1 z
              _ = 1 := (isProbVec_pushforward f (hD i)).2
        _ = ∑ j, w j * trainProb (D j) x := by simp only [mul_one]
    obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < w i * trainProb (D i) x := by
      have h : ∑ _i : ι, (0 : ℝ) < ∑ i, w i * trainProb (D i) x := by
        rw [Finset.sum_const_zero]
        exact hZ
      exact Finset.exists_lt_of_sum_lt h
    have hOU : ((observed f bot x).card : ℝ)
        ≤ Real.exp (-s) * (Finset.univ \ observed f bot x).card :=
      le_trans (by exact_mod_cast Finset.card_le_card (hkey i₀ hi₀).1) (hkey i₀ hi₀).2
    have hsum : ∑ i, w i * trainProb (D i) x / (∑ j, w j * trainProb (D j) x)
          * pushforward f (D i) y
        = (∑ i, w i * trainProb (D i) x * pushforward f (D i) y)
          / ∑ j, w j * trainProb (D j) x := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, div_le_div_iff₀ hZ hOc]
    nlinarith [mul_le_mul_of_nonneg_right hOU hd0,
      mul_le_mul_of_nonneg_left hUd (Real.exp_pos (-s)).le]
  have hT := expect_hallucination_gap_le_of_bounds
    (fun i => w i * trainProb (D i) x / ∑ j, w j * trainProb (D j) x) hw'
    (fun i => pushforward f (D i)) (fun i => isProbVec_pushforward f (hD i))
    (observed f bot x) (fun i => facts f bot (D i)) g hg (adaptivePartition g b)
    (Real.exp (-s)) (Real.exp (-s) / (observed f bot x).card) (Real.exp_pos _).le
    (div_nonneg (Real.exp_pos _).le hOc.le) hα hβ
  rw [mul_div_cancel₀ _ hOc.ne'] at hT
  calc ∑ i, w i * trainProb (D i) x *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
          - mis b g (pushforward f (D i)) - ∑ y ∈ hallucinations f bot (D i), g y) 0
      = (∑ j, w j * trainProb (D j) x) * ∑ i, w i * trainProb (D i) x
          / (∑ j, w j * trainProb (D j) x) *
          max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
            - tvDist (coarsen (adaptivePartition g b) (pushforward f (D i))) g
            - ∑ y ∈ Finset.univ \ facts f bot (D i), g y) 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hZ.ne']
        rfl
    _ ≤ (∑ j, w j * trainProb (D j) x) * (Real.exp (-s) + Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hT hZ.le
    _ = 2 * Real.exp (-s) * ∑ i, w i * trainProb (D i) x := by ring

/-! ### Assembling Corollary 1 -/

/-- Let `w i * P i x` be the joint weights of the world `i` and the sample `x`, of total mass `1`,
and let `0 < a`. If, for each sample `x`, `∑ i, w i * P i x * m i x ≤ c * ∑ i, w i * P i x` (the
posterior mean of `m · x` given `x` is at most `c`), then the joint mean of `m / a` is at most
`c / a`. -/
private theorem sum_mul_sum_mul_div_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (w : ι → ℝ)
    (P m : ι → Ω → ℝ) (c a : ℝ) (ha : 0 < a) (hmass : ∑ x, ∑ i, w i * P i x = 1)
    (hm : ∀ x, ∑ i, w i * P i x * m i x ≤ c * ∑ i, w i * P i x) :
    ∑ i, w i * ∑ x, P i x * (m i x / a) ≤ c / a := by
  calc ∑ i, w i * ∑ x, P i x * (m i x / a) = (∑ x, ∑ i, w i * P i x * m i x) / a := by
        simp only [Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ x, c * ∑ i, w i * P i x) / a :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hm x) ha.le
    _ = c / a := by rw [← Finset.mul_sum, hmass, mul_one]

/-- A union bound: if `1 ≤ c + m + e` pointwise, the `c`-mass is at least `1` minus the `m`- and
`e`-masses. -/
private theorem one_sub_le_sum_mul_sum_mul {Ω ι : Type*} [Fintype Ω] [Fintype ι] (w : ι → ℝ)
    (P c m e : ι → Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hP : ∀ i x, 0 ≤ P i x)
    (hmass : ∑ i, w i * ∑ x, P i x = 1) (hpt : ∀ i x, 1 ≤ c i x + m i x + e i x) {M₁ M₂ : ℝ}
    (hm : ∑ i, w i * ∑ x, P i x * m i x ≤ M₁) (he : ∑ i, w i * ∑ x, P i x * e i x ≤ M₂) :
    1 - (M₁ + M₂) ≤ ∑ i, w i * ∑ x, P i x * c i x := by
  have h : 1 ≤ ∑ i, w i * ∑ x, P i x * (c i x + m i x + e i x) := by
    calc (1 : ℝ) = ∑ i, w i * ∑ x, P i x * 1 := by simp only [mul_one, hmass]
      _ ≤ ∑ i, w i * ∑ x, P i x * (c i x + m i x + e i x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt i x) (hP i x)) (hw i)
  simp only [mul_add, Finset.sum_add_distrib] at h
  linarith

private theorem one_le_ite_add_max_div_add_ite {mf ms gH M ε a : ℝ} (ha : 0 < a) :
    (1 : ℝ) ≤ (if mf - ms - a - ε ≤ gH then (1 : ℝ) else 0) + max (M - ms - gH) 0 / a
      + (if M < mf - ε then (1 : ℝ) else 0) := by
  have hm0 : 0 ≤ max (M - ms - gH) 0 / a := div_nonneg (le_max_right _ _) ha.le
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · linarith
  · rw [zero_add, add_zero, one_le_div ha]
    exact le_max_of_le_left (by linarith)

/-- **Hallucination-rate lower bound for any factoid map and any number of bins.** Let $X$
(documents), $Y$ (factoids) and $\iota$ (worlds) be finite types, let $f : X \to Y$ be any map and
$\bot \in Y$, let $w$ be a probability vector on $\iota$ and, for each world $i$, let $D_i$ be a
probability vector on $X$. Let $s \in \mathbb{R}$, $0 < \delta \le 1$, $b \in \mathbb{N}$ and
$n \ge 1$, and let $A$ map each sample $x \in X^n$ to a probability vector $A(x)$ on $X$. For a
world $i$, write $p_i(y) = \sum_{f(z) = y} D_i(z)$, $F_i = \{y \mid p_i(y) > 0\} \cup \{\bot\}$ for
its facts and $H_i = Y \setminus F_i$ for its hallucinations; for a sample $x$, write
$P_i(x) = \prod_k D_i(x_k)$ and $O(x) = \{f(x_1), \dots, f(x_n)\} \cup \{\bot\}$. Assume that
the facts are $s$-sparse (`IsSparse`): $|F_i| \le e^{-s} |H_i|$ for every world with $w_i > 0$;
and that the facts and the probabilities are regular (`IsRegular`): for every sample $x$ with
$\sum_i w_i P_i(x) > 0$ and all $y, y' \notin O(x)$,
$\sum_{i : y \in F_i} w_i P_i(x) = \sum_{i : y' \in F_i} w_i P_i(x)$ and
$\sum_i w_i P_i(x) p_i(y) = \sum_i w_i P_i(x) p_i(y')$. Draw a world $i$ with probability $w_i$ and
then a sample $x$ with probability $P_i(x)$. Then, with probability at least $1 - \delta$,

$$
g(H_i) \ge \widehat{MF}(x) - \mathrm{Mis}_b(g, p_i) - \frac{3 e^{-s}}{\delta}
  - \sqrt{\frac{6 \ln (6 / \delta)}{n}},
$$

where $g(y) = \sum_{f(z) = y} A(x)(z)$ and $g(H_i) = \sum_{y \in H_i} g(y)$. The monofact rate
$\widehat{MF}(x)$ is the number of $y \ne \bot$ such that $f(x_k) = y$ for exactly one $k$, divided
by $n$. The miscalibration $\mathrm{Mis}_b(g, p_i)$ (`mis`) is
$\frac{1}{2} \sum_y |\bar p_i(y) - g(y)|$, where $\bar p_i(y)$ is the average of $p_i$ over the bin
of $y$. For $b \ge 1$ the bins are $\{y \mid g(y) \le t_1\}$ and
$\{y \mid t_j < g(y) \le t_{j+1}\}$ for $1 \le j < b$, with thresholds
$t_j = \sup \{z \in [0, 1] \mid \sum_{y : g(y) \le z} g(y) \le j / b\}$; for $b = 0$, where these
thresholds use $j / 0 = 0$, the only bin is $Y$.

Source: [A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must Hallucinate*
(arXiv:2311.14648v3, Corollary 1, p. 13; §8 and Eq. (10), p. 17)][kalai2024calibrated], for a
surjective $f$ and $b \ge 1$; the case without these two hypotheses is derived here. -/
public theorem hallucination_rate_lower_bound_general
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (bot : Y) (w : ι → ℝ) (D : ι → X → ℝ) (δ s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ) (hw : IsProbVec w) (hD : ∀ i, IsProbVec (D i))
    (hA : ∀ x, IsProbVec (A x)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n)
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    1 - δ ≤ ∑ i, w i * ∑ x, trainProb (D i) x *
      (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
        3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) := by
  have ha : 0 < 3 * Real.exp (-s) / δ := by positivity
  have hmass : ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x = 1 := by
    simp only [sum_trainProb (hD _), mul_one]
    exact hw.2
  have hmass' : ∑ x : Fin n → X, ∑ i, w i * trainProb (D i) x = 1 := by
    rw [Finset.sum_comm, ← hmass]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h₁ := sum_mul_sum_mul_div_le w (fun i x => trainProb (D i) x)
    (fun i x => max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
      - mis b (pushforward f (A x)) (pushforward f (D i))
      - ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0)
    (2 * Real.exp (-s)) (3 * Real.exp (-s) / δ) ha hmass'
    fun x => sum_mul_max_gap_le f bot w D s b n hw hD hsparse hreg x (pushforward f (A x))
      (isProbVec_pushforward f (hA x))
  have h₂ : ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      (if ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y <
          monofactRate f bot x - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ))
        then (1 : ℝ) else 0) ≤ δ / 3 := by
    calc _ ≤ ∑ i, w i * (δ / 3) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (sum_trainProb_mul_ite_lt_le f bot (D i) (hD i) δ n hδ0 hδ1 hn) (hw.1 i)
      _ = δ / 3 := by rw [← Finset.sum_mul, hw.2, one_mul]
  have key := one_sub_le_sum_mul_sum_mul w (fun i x => trainProb (D i) x) _ _ _ hw.1
    (fun i x => trainProb_nonneg (hD i).1 x) hmass
    (fun i x => one_le_ite_add_max_div_add_ite ha) h₁ h₂
  have e : 2 * Real.exp (-s) / (3 * Real.exp (-s) / δ) + δ / 3 = δ := by
    field_simp
    ring
  rw [e] at key
  exact key

-- `hf` and `hb` are the source's hypotheses; the proof does not use them
-- (`hallucination_rate_lower_bound_general`).
set_option linter.unusedVariables false in
/-- Corollary 1 (Kalai–Vempala), finite special case: finite document set `X`
    and finite factoid set `Y`, surjective factoid map `f` with distinguished
    `bot`, and a finitely supported probability law on document distributions.
    `g(H) ≥ MFhat - Mis_b(g,p) - 3e^{-s}/δ - sqrt(6 ln(6/δ)/n)` with
    probability at least `1 - δ`, where `g` is `pushforward f (A x)`, `p` is
    `pushforward f (D i)`, `H` is `hallucinations f bot (D i)`, and the outer
    sum is the joint draw of the world `i` and the training sample `x`. The
    bound requires `0 < δ`, `δ ≤ 1`, positive `b` (`1 ≤ b`) and positive `n`
    (`1 ≤ n`), `s`-sparse facts in the sense of `IsSparse`, regular facts and
    probabilities in the sense of `IsRegular`, and the algorithm `A` may return
    any document distribution from the sample. -/
@[nolint unusedArguments] -- `hf` and `hb` keep the source's hypotheses
public theorem hallucination_rate_lower_bound
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (hf : Function.Surjective f) (bot : Y)
    (w : ι → ℝ) (D : ι → X → ℝ) (δ s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : Cslib.InformationRetrieval.PageRank.IsProbVec w)
    (hD : ∀ i, Cslib.InformationRetrieval.PageRank.IsProbVec (D i))
    (hA : ∀ x, Cslib.InformationRetrieval.PageRank.IsProbVec (A x))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    1 - δ ≤ ∑ i, w i * ∑ x, trainProb (D i) x *
      (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
        3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) :=
  hallucination_rate_lower_bound_general f bot w D δ s b n A hw hD hA hδ0 hδ1 hn hsparse hreg

end Cslib.MachineLearning.CalibratedHallucination
