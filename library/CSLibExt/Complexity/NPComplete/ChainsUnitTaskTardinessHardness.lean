/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times

This module proves `satDec_polyManyOneRed_chainsUnitTaskTardiness`, a polynomial-time many-one
reduction from SAT to `1|chains, pⱼ = 1|∑ Tⱼ`. It composes the repository's reductions from SAT to
3-COLOR (`Cslib.Complexity.Karp.reduceCol`) and from 3-COLOR to exact 4-bin packing
(`MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.colorItems`) with a reduction from
exact 4-bin packing to the scheduling problem. The NP-hardness of this problem is due to Leung and
Young (1990); it is formalized here. The running time is bounded
with the raw polynomial-time maps `Cslib.Complexity.PolynomialEncoding.PolyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

open Finset
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec
  PrecedenceUnitTaskTardinessFeasible)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline
  IsOneProcessorSchedule)

/-! ### Ranks -/

section Rank

variable {J K : Type*} [Fintype J] [LinearOrder K] {key : J → K}

-- The number of elements whose key is below the key of `j`.
private def rank (key : J → K) (j : J) : ℕ := #{i | key i < key j}

private theorem rank_lt_rank {i j : J} (h : key i < key j) : rank key i < rank key j := by
  refine card_lt_card ⟨fun a ha => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha.trans h
  · simpa using hs (mem_filter.2 ⟨mem_univ i, h⟩)

private theorem rank_injective (hk : Function.Injective key) : Function.Injective (rank key) := by
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne (hk.ne hij) with h' | h'
  · exact (rank_lt_rank h').ne h
  · exact (rank_lt_rank h').ne' h

private theorem rank_lt_card (key : J → K) (j : J) : rank key j < Fintype.card J :=
  card_lt_card (filter_ssubset.2 ⟨j, mem_univ j, lt_irrefl _⟩)

private theorem image_eq_range {σ : J → ℕ} (hσ : Function.Injective σ)
    (h : ∀ j, σ j < Fintype.card J) : univ.image σ = range (Fintype.card J) :=
  eq_of_subset_of_card_le (fun a ha => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact mem_range.2 (h j)) (by rw [card_image_of_injective _ hσ, card_range, card_univ])

private theorem sum_rank (hk : Function.Injective key) :
    2 * ∑ j, rank key j + Fintype.card J = Fintype.card J * Fintype.card J := by
  classical
  have h := sum_range_id_mul_two (Fintype.card J)
  rw [← image_eq_range (rank_injective hk) (rank_lt_card key),
    sum_image fun _ _ _ _ h => rank_injective hk h] at h
  rw [mul_comm, h, Nat.mul_sub_one]
  exact Nat.sub_add_cancel (Nat.le_mul_self _)

private theorem rank_le {σ : J → ℕ} (hσ : Function.Injective σ) (j : J) : rank σ j ≤ σ j := by
  classical
  calc rank σ j = #((univ.filter fun i => σ i < σ j).image σ) :=
        (card_image_of_injective _ hσ).symm
    _ ≤ #(range (σ j)) := card_le_card fun a ha => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        exact mem_range.2 (mem_filter.1 hi).2
    _ = σ j := card_range _

end Rank

/-! ### Schedules and bins -/

section Schedule

variable {S p c : ℕ} {o : Fin S → ℕ} {w : Fin p → ℕ} {x y : Fin S → ℕ}

-- There are `S` units, and the unit `s` belongs to the owner `o s`. This is the number of units
-- with the owner of `s`.
private def size (o : Fin S → ℕ) (s : Fin S) : ℕ := #{s' | o s' = o s}

-- Start times `w` of `p` walls, wall `k` due at `(k + 1) (2 c + 1)`, and `x`, `y` of two jobs for
-- each unit, due at the horizon `T = p (2 c + 1)` and at time `1`. The jobs of one owner form a
-- chain, those due at `T` first. The bound is on the total tardiness `t`: twice `t` is at most
-- the number of pairs of units with the same owner plus `S (T - 2)`.
private structure IsSchedule (c : ℕ) (o : Fin S → ℕ) (w : Fin p → ℕ) (x y : Fin S → ℕ) :
    Prop where
  injective : Function.Injective (Sum.elim w (Sum.elim x y))
  wall_lt : ∀ k k', k < k' → w k < w k'
  x_lt : ∀ s s', o s = o s' → s < s' → x s < x s'
  y_lt : ∀ s s', o s = o s' → s < s' → y s < y s'
  x_lt_y : ∀ s s', o s = o s' → x s < y s'
  bound : 2 * (∑ k : Fin p, (w k + 1 - (k + 1) * (2 * c + 1)) +
    (∑ s, (x s + 1 - p * (2 * c + 1)) + ∑ s, y s)) + 2 * S ≤
      ∑ s, size o s + S * (p * (2 * c + 1))

private theorem card_job (hS : S = p * c) :
    Fintype.card (Fin p ⊕ (Fin S ⊕ Fin S)) = p * (2 * c + 1) := by
  simp only [Fintype.card_sum, Fintype.card_fin, hS]
  ring

-- The sum of the times `0, …, T - 1`, in terms of the times `k (2 c + 1) + 2 c` of the walls.
private theorem sum_rank_job {K : Type*} [LinearOrder K] {key : Fin p ⊕ (Fin S ⊕ Fin S) → K}
    (hS : S = p * c) (hk : Function.Injective key) :
    ∑ j, rank key j + 2 * S =
      ∑ k : Fin p, ((k : ℕ) * (2 * c + 1) + 2 * c) + S * (p * (2 * c + 1)) := by
  have hw : 2 * ∑ k : Fin p, ((k : ℕ) * (2 * c + 1) + 2 * c) + p * (2 * c + 1) =
      p * p * (2 * c + 1) + 4 * (p * c) := by
    rw [Fin.sum_univ_eq_sum_range fun k => k * (2 * c + 1) + 2 * c]
    clear hk key hS
    induction p with
    | zero => simp
    | succ p ih => rw [sum_range_succ]; linarith
  have hT : p * (2 * c + 1) * (p * (2 * c + 1)) =
      p * p * (2 * c + 1) + 2 * (S * (p * (2 * c + 1))) := by rw [hS]; ring
  have hr := sum_rank hk
  rw [card_job hS] at hr
  rw [← hS] at hw
  omega

-- A schedule gives the bins: every wall is on time and every chain is contiguous, so each owner
-- has all its jobs between two consecutive walls.
private theorem IsSchedule.bins (hS : S = p * c) (h : IsSchedule c o w x y) :
    ∃ β : ℕ → ℕ, (∀ s, β (o s) < p) ∧ ∀ k < p, #{s | β (o s) = k} = c := by
  classical
  obtain ⟨hσ, -, hx, hy, hxy, hb⟩ := h
  obtain ⟨σ, hσe⟩ : ∃ σ, σ = Sum.elim w (Sum.elim x y) := ⟨_, rfl⟩
  rw [← hσe] at hσ
  have σw (k : Fin p) : σ (.inl k) = w k := by rw [hσe]; rfl
  have σx (s : Fin S) : σ (.inr (.inl s)) = x s := by rw [hσe]; rfl
  have σy (s : Fin S) : σ (.inr (.inr s)) = y s := by rw [hσe]; rfl
  -- the jobs of the chain of `s` that start after `x s` and until `y s`
  let f (s s' : Fin S) : ℕ := if s < s' then x s' else y s'
  have hf (s : Fin S) : Function.Injective (f s) := by
    intro a b h
    dsimp only [f] at h
    simp only [← σx, ← σy] at h
    split_ifs at h <;> simpa using hσ h
  have hmem (s : Fin S) : ({s' | o s' = o s} : Finset (Fin S)).image (f s) ⊆
      Ioc (x s) (y s) := by
    intro a ha
    obtain ⟨s', hs', rfl⟩ := mem_image.1 ha
    have hs' : o s' = o s := (mem_filter.1 hs').2
    dsimp only [f]
    rw [mem_Ioc]
    split_ifs with h
    · exact ⟨hx s s' hs'.symm h, (hxy s' s hs').le⟩
    · refine ⟨hxy s s' hs'.symm, ?_⟩
      rcases (not_lt.1 h).eq_or_lt with rfl | h
      · rfl
      · exact (hy s' s hs' h).le
  have h₁ (s : Fin S) : x s + size o s ≤ y s := by
    have h := card_le_card (hmem s)
    rw [card_image_of_injective _ (hf s), Nat.card_Ioc] at h
    have := hxy s s rfl
    unfold size
    omega
  have h₂ (k : Fin p) : w k ≤ k * (2 * c + 1) + 2 * c +
      2 * (w k + 1 - (k + 1) * (2 * c + 1)) := by
    rw [add_one_mul (k : ℕ)]
    omega
  -- the bound turns these inequalities, and `rank σ j ≤ σ j`, into equalities
  have s₀ := sum_le_sum fun j (_ : j ∈ univ) => rank_le hσ j
  have s₁ := sum_le_sum fun s (_ : s ∈ univ) => h₁ s
  have s₂ := sum_le_sum fun k (_ : k ∈ univ) => h₂ k
  have hr := sum_rank_job hS hσ
  have hsplit : ∑ j, σ j = ∑ k, w k + (∑ s, x s + ∑ s, y s) := by
    simp only [Fintype.sum_sum_type, σw, σx, σy]
  rw [sum_add_distrib] at s₁
  rw [sum_add_distrib, ← mul_sum] at s₂
  have e₀ : ∑ j, rank σ j = ∑ j, σ j := by omega
  have e₁ : ∑ s, (x s + size o s) = ∑ s, y s := by rw [sum_add_distrib]; omega
  have e₂ : ∑ k, w k = ∑ k : Fin p, ((k : ℕ) * (2 * c + 1) + 2 * c +
      2 * (w k + 1 - (k + 1) * (2 * c + 1))) := by rw [sum_add_distrib, ← mul_sum]; omega
  have hlt (j : Fin p ⊕ (Fin S ⊕ Fin S)) : σ j < Fintype.card (Fin p ⊕ (Fin S ⊕ Fin S)) := by
    rw [← (sum_eq_sum_iff_of_le fun j _ => rank_le hσ j).1 e₀ j (mem_univ j)]
    exact rank_lt_card σ j
  have hgap (s : Fin S) := (sum_eq_sum_iff_of_le fun s _ => h₁ s).1 e₁ s (mem_univ s)
  have hwall (k : Fin p) : w k = k * (2 * c + 1) + 2 * c := by
    have h := (sum_eq_sum_iff_of_le fun k _ => h₂ k).1 e₂ k (mem_univ k)
    rw [add_one_mul (k : ℕ)] at h
    omega
  have himg (s : Fin S) : ({s' | o s' = o s} : Finset (Fin S)).image (f s) = Ioc (x s) (y s) := by
    refine eq_of_subset_of_card_le (hmem s) ?_
    rw [card_image_of_injective _ (hf s), Nat.card_Ioc, ← hgap s, Nat.add_sub_cancel_left]
    rfl
  -- so no wall separates the two jobs of a unit
  have hD : 0 < 2 * c + 1 := by omega
  have hdiv (s : Fin S) : x s / (2 * c + 1) < p := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [mul_comm, ← card_job hS, ← σx]
    exact hlt _
  have hblock (s : Fin S) : y s / (2 * c + 1) = x s / (2 * c + 1) := by
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k : Fin p, (k : ℕ) = x s / (2 * c + 1) := ⟨⟨_, hdiv s⟩, rfl⟩
    have hle := Nat.div_le_div_right (c := 2 * c + 1) (hxy s s rfl).le
    have hx₁ : x s < (k + 1) * (2 * c + 1) := Nat.lt_mul_of_div_lt (by omega) hD
    have hy₁ : (k + 1) * (2 * c + 1) ≤ y s := (Nat.le_div_iff_mul_le hD).1 (by omega)
    have hw : w k ∈ Ioc (x s) (y s) := by
      have : σ (.inl k) ≠ σ (.inr (.inl s)) := hσ.ne (by simp)
      rw [σw, σx] at this
      rw [mem_Ioc]
      rw [hwall] at this ⊢
      rw [add_one_mul] at hx₁ hy₁
      omega
    rw [← himg s] at hw
    obtain ⟨s', -, h⟩ := mem_image.1 hw
    dsimp only [f] at h
    simp only [← σw, ← σx, ← σy] at h
    split_ifs at h <;> simpa using hσ h
  -- hence none separates two jobs of an owner
  have hconst : (fun s => x s / (2 * c + 1)).FactorsThrough o := by
    have key (s s' : Fin S) (hs : s < s') (ho : o s = o s') :
        x s / (2 * c + 1) = x s' / (2 * c + 1) := by
      refine le_antisymm (Nat.div_le_div_right (hx s s' ho hs).le) ?_
      rw [← hblock s]
      exact Nat.div_le_div_right (hxy s' s ho.symm).le
    intro s s' ho
    rcases lt_trichotomy s s' with h | rfl | h
    · exact key s s' h ho
    · rfl
    · exact (key s' s h ho.symm).symm
  refine ⟨Function.extend o (fun s => x s / (2 * c + 1)) 0, ?_⟩
  simp only [hconst.extend_apply]
  refine ⟨hdiv, fun k hk => ?_⟩
  -- the `2 c + 1` times of block `k` are those of the wall `k` and of both jobs of its units
  have hcount : #{j | σ j / (2 * c + 1) = k} = 2 * c + 1 := by
    have : ({j | σ j / (2 * c + 1) = k} : Finset (Fin p ⊕ (Fin S ⊕ Fin S))).image σ =
        Ico (k * (2 * c + 1)) ((k + 1) * (2 * c + 1)) := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨j, rfl, rfl⟩
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hD⟩
      · rintro ⟨h, h'⟩
        have ha : a ∈ univ.image σ := by
          rw [image_eq_range hσ hlt, mem_range, card_job hS]
          exact h'.trans_le (Nat.mul_le_mul_right _ hk)
        obtain ⟨j, -, rfl⟩ := mem_image.1 ha
        exact ⟨j, Nat.div_eq_of_lt_le h h', rfl⟩
    rw [← card_image_of_injective _ hσ, this, Nat.card_Ico, add_one_mul, Nat.add_sub_cancel_left]
  have hone : #{k' : Fin p | w k' / (2 * c + 1) = k} = 1 := by
    refine card_eq_one.2 ⟨⟨k, hk⟩, ?_⟩
    ext k'
    have : ((k' : ℕ) * (2 * c + 1) + 2 * c) / (2 * c + 1) = k' := by
      rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega), add_zero]
    simp [hwall, this, Fin.ext_iff]
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcount
  simp only [σw, σx, σy, hblock, ← card_filter, hone] at hcount
  omega

-- Bins give a schedule: block after block, owner after owner, the wall of a block last.
private theorem exists_isSchedule (hS : S = p * c) {β : ℕ → ℕ}
    (hβ : ∀ k < p, #{s | β (o s) = k} = c) :
    ∃ (w : Fin p → ℕ) (x y : Fin S → ℕ), IsSchedule c o w x y := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, o s < M :=
    ⟨∑ s, o s + 1, fun s => Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_univ s))⟩
  let key : Fin p ⊕ (Fin S ⊕ Fin S) → ℕ ×ₗ ℕ ×ₗ ℕ :=
    Sum.elim (fun k => toLex ((k : ℕ), toLex (M, 0)))
      (Sum.elim (fun s => toLex (β (o s), toLex (o s, (s : ℕ))))
        (fun s => toLex (β (o s), toLex (o s, S + (s : ℕ)))))
  have klt {a b a' b' i j : ℕ} : (toLex (a, toLex (b, i)) : ℕ ×ₗ ℕ ×ₗ ℕ) <
      toLex (a', toLex (b', j)) ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ i < j) := by
    simp [Prod.Lex.toLex_lt_toLex]
  have hkey : Function.Injective key := by
    rintro (k | s | s) (k' | s' | s') h <;>
      simp only [key, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq] at h
    · exact congrArg _ (Fin.ext h.1)
    · exact ((hM s').ne' h.2.1).elim
    · exact ((hM s').ne' h.2.1).elim
    · exact ((hM s).ne h.2.1).elim
    · exact congrArg _ (congrArg _ (Fin.ext h.2.2))
    · omega
    · exact ((hM s).ne h.2.1).elim
    · omega
    · exact congrArg _ (congrArg _ (Fin.ext (Nat.add_left_cancel h.2.2)))
  have hle (k : ℕ) (hk : k ≤ p) : #{s | β (o s) < k} = k * c := by
    rw [card_eq_sum_card_fiberwise (f := fun s => β (o s)) (t := range k)
      (fun s hs => by simpa using hs), sum_const_nat (m := c), card_range]
    intro k' hk'
    rw [mem_range] at hk'
    rw [← hβ k' (by omega), filter_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    omega
  have hwall (k : Fin p) : rank key (.inl k) = k * (2 * c + 1) + 2 * c := by
    have h₁ : #{k' : Fin p | key (.inl k') < key (.inl k)} = k := by
      simp [key, klt, filter_gt_eq_Iio]
    have h₂ (s : Fin S) : key (.inr (.inl s)) < key (.inl k) ↔ β (o s) < k + 1 := by
      have := hM s
      simp only [key, Sum.elim_inl, Sum.elim_inr, klt]
      omega
    have h₃ (s : Fin S) : key (.inr (.inr s)) < key (.inl k) ↔ β (o s) < k + 1 := by
      have := hM s
      simp only [key, Sum.elim_inl, Sum.elim_inr, klt]
      omega
    unfold rank
    rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [h₂, h₃, ← card_filter, h₁, hle (k + 1) k.isLt]
    ring
  have hgap (s : Fin S) :
      rank key (.inr (.inr s)) = rank key (.inr (.inl s)) + size o s := by
    unfold rank size
    simp only [card_filter, Fintype.sum_sum_type, add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      have := hM s
      simp only [key, Sum.elim_inl, Sum.elim_inr, klt]
      congr 1
      rw [eq_iff_iff]
      omega
    · refine sum_congr rfl fun s' _ => ?_
      have h (h : o s' = o s) : β (o s') = β (o s) := by rw [h]
      simp only [key, Sum.elim_inl, Sum.elim_inr, klt]
      split_ifs <;> omega
  refine ⟨fun k => rank key (.inl k), fun s => rank key (.inr (.inl s)),
    fun s => rank key (.inr (.inr s)), ?_, fun k k' h => rank_lt_rank ?_,
    fun s s' ho h => rank_lt_rank ?_, fun s s' ho h => rank_lt_rank ?_,
    fun s s' ho => rank_lt_rank ?_, ?_⟩
  · convert rank_injective hkey using 1
    ext (k | s | s) <;> rfl
  · exact klt.2 (.inl h)
  · exact klt.2 (.inr ⟨by rw [ho], .inr ⟨ho, h⟩⟩)
  · exact klt.2 (.inr ⟨by rw [ho], .inr ⟨ho, by simpa using h⟩⟩)
  · exact klt.2 (.inr ⟨by rw [ho], .inr ⟨ho, by omega⟩⟩)
  · have hr := sum_rank_job hS hkey
    have h₀ : ∑ k : Fin p, (rank key (.inl k) + 1 - (k + 1) * (2 * c + 1)) = 0 :=
      sum_eq_zero fun k _ => by rw [hwall, add_one_mul (k : ℕ)]; omega
    have h₁ : ∑ s, (rank key (.inr (.inl s)) + 1 - p * (2 * c + 1)) = 0 :=
      sum_eq_zero fun s _ => Nat.sub_eq_zero_of_le (card_job hS ▸ rank_lt_card key _)
    have h₂ : ∑ s, rank key (.inr (.inr s)) =
        ∑ s, rank key (.inr (.inl s)) + ∑ s, size o s := by
      simp only [hgap, sum_add_distrib]
    simp only [Fintype.sum_sum_type, hwall] at hr
    rw [h₀, h₁]
    omega

end Schedule

/-! ### The instance -/

-- Unit jobs, given by an owner and a due date, with total tardiness at most `K`. The jobs of one
-- owner form a chain, in list order.
private def ofJobs (J : List (ℕ × ℕ)) (K : ℕ) : PrecedenceUnitTaskTardinessInstance :=
  ((J.map fun j => (1, 1, j.2), K), J.zipIdx.flatMap fun a => J.zipIdx.flatMap fun b =>
    if a.1.1 = b.1.1 ∧ a.2 < b.2 then [(a.2, b.2)] else [])

private theorem mem_prec {J : List (ℕ × ℕ)} {K a b : ℕ} :
    (a, b) ∈ (ofJobs J K).2 ↔ ∃ (ha : a < J.length) (hb : b < J.length),
      J[a].1 = J[b].1 ∧ a < b := by
  simp only [ofJobs, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?,
    List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨i, d, a, ha, i', d', b, hb, ⟨h, h'⟩, rfl, rfl⟩
    obtain ⟨ha, hai⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hb, hbi⟩ := List.getElem?_eq_some_iff.1 hb
    exact ⟨ha, hb, by rw [hai, hbi]; exact h, h'⟩
  · rintro ⟨ha, hb, h, h'⟩
    exact ⟨_, _, a, List.getElem?_eq_getElem ha, _, _, b, List.getElem?_eq_getElem hb, ⟨h, h'⟩,
      rfl, rfl⟩

private theorem wellFormed_ofJobs {J : List (ℕ × ℕ)} {K : ℕ} (hJ : ∀ j ∈ J, 0 < j.2)
    (hK : 0 < K) : WellFormed (ofJobs J K) := by
  have hlen (t : Task (ofJobs J K).1) : (t : ℕ) < J.length := by simpa [ofJobs] using t.isLt
  let owner (t : Task (ofJobs J K).1) : ℕ := (J[(t : ℕ)]'(hlen t)).1
  have hprec {t t' : Task (ofJobs J K).1} :
      Prec (ofJobs J K) t t' ↔ owner t = owner t' ∧ t < t' :=
    mem_prec.trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hlen t, hlen t', h⟩⟩
  have horder : IsStrictOrder (Task (ofJobs J K).1) (Prec (ofJobs J K)) :=
    { irrefl := fun t h => lt_irrefl t (hprec.1 h).2
      trans := fun t t' t'' h h' => hprec.2
        ⟨(hprec.1 h).1.trans (hprec.1 h').1, (hprec.1 h).2.trans (hprec.1 h').2⟩ }
  refine ⟨⟨⟨fun a ha => ?_, hK⟩, fun a ha => ?_, fun a ha => ?_, horder⟩,
    fun t a b ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ?_, fun t a b ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact ⟨one_pos, one_pos, hJ j hj⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨rfl, rfl⟩
  · obtain ⟨h, h', -⟩ := mem_prec.1 ha
    simpa [ofJobs] using ⟨h, h'⟩
  · rcases lt_trichotomy a b with h | h | h
    · exact (ha' b ⟨hprec.2 ⟨(hprec.1 ha).1.trans (hprec.1 hb).1.symm, h⟩, hb⟩).elim
    · exact h
    · exact (hb' a ⟨hprec.2 ⟨(hprec.1 hb).1.trans (hprec.1 ha).1.symm, h⟩, ha⟩).elim
  · rcases lt_trichotomy a b with h | h | h
    · exact (hb' a ⟨ha, hprec.2 ⟨(hprec.1 ha).1.symm.trans (hprec.1 hb).1, h⟩⟩).elim
    · exact h
    · exact (ha' b ⟨hb, hprec.2 ⟨(hprec.1 hb).1.symm.trans (hprec.1 ha).1, h⟩⟩).elim

private theorem feasible_ofJobs {J : List (ℕ × ℕ)} {K : ℕ} :
    PrecedenceUnitTaskTardinessFeasible (ofJobs J K) ↔ ∃ σ : Fin J.length → ℕ,
      Function.Injective σ ∧ (∀ t t', J[t].1 = J[t'].1 → t < t' → σ t < σ t') ∧
        ∑ t, (σ t + 1 - J[t].2) ≤ K := by
  let e : Fin J.length ≃ Task (ofJobs J K).1 := finCongr (by simp [ofJobs])
  have hget (t : Fin J.length) : (ofJobs J K).1.1.get (e t) = (1, 1, J[t].2) :=
    List.getElem_map _
  have hl (t : Task (ofJobs J K).1) : taskLength (ofJobs J K).1 t = 1 := by
    obtain ⟨t, rfl⟩ := e.surjective t
    rw [taskLength, hget]
  have hprec {t t' : Fin J.length} : Prec (ofJobs J K) (e t) (e t') ↔
      J[t].1 = J[t'].1 ∧ t < t' :=
    mem_prec.trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨t.isLt, t'.isLt, h⟩⟩
  have hsum (σ : Task (ofJobs J K).1 → ℕ) :
      ∑ t ∈ univ.filter (fun t => deadline (ofJobs J K).1 t < σ t + taskLength (ofJobs J K).1 t),
        (σ t + taskLength (ofJobs J K).1 t - deadline (ofJobs J K).1 t) *
          weight (ofJobs J K).1 t = ∑ t, (σ (e t) + 1 - J[t].2) := by
    rw [sum_filter, ← Equiv.sum_comp e]
    refine sum_congr rfl fun t _ => ?_
    rw [hl, deadline, weight, hget]
    dsimp only
    split_ifs <;> omega
  constructor
  · rintro ⟨σ, ⟨hinj, -⟩, hσ, hs⟩
    refine ⟨σ ∘ e, hinj.comp e.injective, fun t t' h h' => ?_, (hsum σ).symm.trans_le hs⟩
    have := hσ _ _ (hprec.2 ⟨h, h'⟩)
    rwa [hl] at this
  · rintro ⟨σ, hinj, hσ, hs⟩
    refine ⟨σ ∘ e.symm, ⟨hinj.comp e.symm.injective, fun t t' h => ?_⟩, fun t t' h => ?_, ?_⟩
    · rwa [hl]
    · obtain ⟨t, rfl⟩ := e.surjective t
      obtain ⟨t', rfl⟩ := e.surjective t'
      rw [hl]
      simpa using Nat.succ_le_of_lt (hσ t t' (hprec.1 h).1 (hprec.1 h).2)
    · rw [hsum]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact hs

-- The jobs, for a list `o` of units given by their owners: `p` walls with owner `0`, then for each
-- unit a job due at the horizon and a job due at time `1`.
private def jobs (p c : ℕ) (o : List ℕ) : List (ℕ × ℕ) :=
  (List.range p).map (fun k => (0, (k + 1) * (2 * c + 1))) ++
    (o.map (fun i => (i + 1, p * (2 * c + 1))) ++ o.map fun i => (i + 1, 1))

-- The number of pairs of units with the same owner.
private def pairs (o : List ℕ) : ℕ :=
  (o.flatMap fun i => o.flatMap fun j => if j = i then [i] else []).length

-- The instance: these jobs, with the bound of `IsSchedule` on the total tardiness.
private def chains (p c : ℕ) (o : List ℕ) : PrecedenceUnitTaskTardinessInstance :=
  ofJobs (jobs p c o) ((pairs o + o.length * (p * (2 * c + 1) - 2)) / 2)

-- The units fill `p` bins, `c` in each, with all units of an owner in one bin.
private def Bins (p c : ℕ) (o : List ℕ) : Prop :=
  ∃ β : ℕ → ℕ, (∀ s : Fin o.length, β o[s] < p) ∧
    ∀ k < p, #{s : Fin o.length | β o[s] = k} = c

private theorem card_filter_getElem (o : List ℕ) (q : ℕ → Prop) [DecidablePred q] :
    #{s : Fin o.length | q o[s]} = (o.map fun i => if q i then 1 else 0).sum := by
  rw [card_filter]
  exact Fin.sum_univ_fun_getElem o fun i => if q i then 1 else 0

private theorem pairs_eq (o : List ℕ) : pairs o = ∑ s : Fin o.length, size (fun s => o[s]) s := by
  have h (i : ℕ) : (o.flatMap fun j => if j = i then [i] else []).length =
      #{s : Fin o.length | o[s] = i} := by
    rw [card_filter_getElem o (· = i), List.length_flatMap]
    congr 2
    ext j
    split_ifs <;> rfl
  simp only [pairs, List.length_flatMap, h]
  exact (Fin.sum_univ_fun_getElem o fun i => #{s : Fin o.length | o[s] = i}).symm

private theorem wellFormed_chains {p c : ℕ} {o : List ℕ} (hS : o.length = p * c) (hp : 0 < p)
    (hc : 0 < c) : WellFormed (chains p c o) := by
  refine wellFormed_ofJobs (fun j hj => ?_) (Nat.div_pos ?_ two_pos)
  · simp only [jobs, List.mem_append, List.mem_map] at hj
    rcases hj with ⟨k, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> positivity
  · have hpos : 0 < o.length := hS ▸ Nat.mul_pos hp hc
    have h₁ : 1 ≤ pairs o := by
      rw [pairs_eq]
      refine (card_pos.2 ⟨⟨0, hpos⟩, by simp⟩ : 0 < size (fun s => o[s]) ⟨0, hpos⟩).trans_le ?_
      exact single_le_sum (f := size fun s : Fin o.length => o[s]) (fun _ _ => Nat.zero_le _)
        (mem_univ _)
    have h₂ : 1 ≤ o.length * (p * (2 * c + 1) - 2) := by
      have : 1 * (2 * 1 + 1) ≤ p * (2 * c + 1) := Nat.mul_le_mul hp (by omega)
      exact Nat.mul_pos hpos (by omega)
    omega

private theorem feasible_chains {p c : ℕ} {o : List ℕ} (hS : o.length = p * c) (hp : 0 < p)
    (hc : 0 < c) : PrecedenceUnitTaskTardinessFeasible (chains p c o) ↔ Bins p c o := by
  -- the positions of the jobs in the list
  let e : Fin p ⊕ (Fin o.length ⊕ Fin o.length) ≃ Fin (jobs p c o).length :=
    ((Equiv.refl _).sumCongr finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by simp [jobs])))
  have v₁ (k : Fin p) : (e (.inl k) : ℕ) = k := by simp [e]
  have v₂ (s : Fin o.length) : (e (.inr (.inl s)) : ℕ) = p + s := by simp [e]
  have v₃ (s : Fin o.length) : (e (.inr (.inr s)) : ℕ) = p + (o.length + s) := by
    simp [e, add_comm]
  have g₁ (k : Fin p) : (jobs p c o)[e (.inl k)] = (0, (k + 1) * (2 * c + 1)) := by
    simp only [Fin.getElem_fin, v₁]
    simp [jobs]
  have g₂ (s : Fin o.length) :
      (jobs p c o)[e (.inr (.inl s))] = (o[s] + 1, p * (2 * c + 1)) := by
    simp only [Fin.getElem_fin, v₂]
    simp [jobs]
  have g₃ (s : Fin o.length) : (jobs p c o)[e (.inr (.inr s))] = (o[s] + 1, 1) := by
    simp only [Fin.getElem_fin, v₃]
    simp [jobs]
  have hsum (σ : Fin (jobs p c o).length → ℕ) : ∑ t, (σ t + 1 - (jobs p c o)[t].2) =
      ∑ k : Fin p, (σ (e (.inl k)) + 1 - (k + 1) * (2 * c + 1)) +
        (∑ s, (σ (e (.inr (.inl s))) + 1 - p * (2 * c + 1)) + ∑ s, σ (e (.inr (.inr s)))) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [g₁, g₂, g₃, Nat.add_sub_cancel]
  have hle (n : ℕ) : n ≤ (pairs o + o.length * (p * (2 * c + 1) - 2)) / 2 ↔
      2 * n + 2 * o.length ≤ ∑ s, size (fun s : Fin o.length => o[s]) s +
        o.length * (p * (2 * c + 1)) := by
    have hT : 1 * (2 * 1 + 1) ≤ p * (2 * c + 1) := Nat.mul_le_mul hp (by omega)
    have : o.length * (p * (2 * c + 1) - 2) + 2 * o.length = o.length * (p * (2 * c + 1)) := by
      rw [mul_comm 2 o.length, ← mul_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.le_div_iff_mul_le two_pos, ← pairs_eq]
    omega
  refine feasible_ofJobs.trans ⟨?_, ?_⟩
  · rintro ⟨σ, hinj, hσ, hs⟩
    rw [hle, hsum] at hs
    refine IsSchedule.bins hS (w := fun k => σ (e (.inl k))) (x := fun s => σ (e (.inr (.inl s))))
      (y := fun s => σ (e (.inr (.inr s)))) ⟨?_, fun k k' h => ?_, fun s s' ho h => ?_,
        fun s s' ho h => ?_, fun s s' ho => ?_, hs⟩
    · convert hinj.comp e.injective using 1
      ext (k | s | s) <;> rfl
    · exact hσ _ _ (by rw [g₁, g₁]) (Fin.lt_def.2 (by rw [v₁, v₁]; exact h))
    · exact hσ _ _ (by rw [g₂, g₂, ho]) (Fin.lt_def.2 (by rw [v₂, v₂]; omega))
    · exact hσ _ _ (by rw [g₃, g₃, ho]) (Fin.lt_def.2 (by rw [v₃, v₃]; omega))
    · exact hσ _ _ (by rw [g₂, g₃, ho]) (Fin.lt_def.2 (by rw [v₂, v₃]; omega))
  · rintro ⟨β, -, hβ⟩
    obtain ⟨w, x, y, h⟩ := exists_isSchedule hS hβ
    refine ⟨Sum.elim w (Sum.elim x y) ∘ e.symm, h.injective.comp e.symm.injective,
      fun t t' ho ht => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := e.surjective t
      obtain ⟨j', rfl⟩ := e.surjective t'
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [Fin.lt_def] at ht
      rcases j with k | s | s <;> rcases j' with k' | s' | s' <;>
        simp only [g₁, g₂, g₃, v₁, v₂, v₃, Nat.add_right_cancel_iff] at ho ht
      · exact h.wall_lt k k' ht
      · omega
      · omega
      · omega
      · exact h.x_lt s s' ho (by omega)
      · exact h.x_lt_y s s' ho
      · omega
      · omega
      · exact h.y_lt s s' ho (by omega)
    · rw [hle, hsum]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact h.bound

/-! ### Exact 4-bin packing -/

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- Item `i` of size `a` owns `a + M` units, cut off at `W` to keep the list of polynomial length on
-- every input.
private def owners (W M : ℕ) (as : List ℕ) : List ℕ :=
  as.zipIdx.flatMap fun x => List.replicate (min (x.1 + M) W) x.2

private theorem mem_owners {p B i : ℕ} {as : List ℕ} :
    i ∈ owners (2 * (p * B) + 1) (p * B + 1) as ↔ i < as.length := by
  simp only [owners, List.mem_flatMap, List.mem_replicate, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a, _, ha, -, rfl⟩
    exact (List.getElem?_eq_some_iff.1 ha).1
  · exact fun h => ⟨_, i, List.getElem?_eq_getElem h, by omega, rfl⟩

private theorem sum_owners {p B : ℕ} {as : List ℕ} (hsum : as.sum = p * B) (g : ℕ → ℕ) :
    ((owners (2 * (p * B) + 1) (p * B + 1) as).map g).sum =
      ∑ i : Fin as.length, (as[i] + (p * B + 1)) * g i := by
  have h : as.zipIdx = List.ofFn fun i : Fin as.length => (as[i], (i : ℕ)) :=
    List.ext_getElem (by simp) (by simp)
  rw [owners, h, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_ofFn,
    List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  have : as[i] ≤ p * B := hsum ▸ List.single_le_sum (by simp) _ (List.getElem_mem i.isLt)
  simp only [Function.comp_apply, List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [min_eq_left (by omega)]

private theorem card_owners {p B : ℕ} {as : List ℕ} (hsum : as.sum = p * B) (q : ℕ → Prop)
    [DecidablePred q] :
    #{s : Fin (owners (2 * (p * B) + 1) (p * B + 1) as).length |
        q (owners (2 * (p * B) + 1) (p * B + 1) as)[s]} =
      ∑ i ∈ {i : Fin as.length | q i}, as[i] + #{i : Fin as.length | q i} * (p * B + 1) := by
  rw [card_filter_getElem, sum_owners hsum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_add_distrib, sum_const, smul_eq_mul]

private theorem length_owners {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) :
    (owners (2 * (p * B) + 1) (p * B + 1) as).length = p * (B + 4 * (p * B + 1)) := by
  have h := card_owners hsum fun _ => True
  simp only [filter_true, card_univ, Fintype.card_fin, Fin.getElem_fin, Fin.sum_univ_getElem,
    hsum, hlen] at h
  rw [h]
  ring

private theorem bins_iff_exactFourBin {p B : ℕ} {as : List ℕ} (hsum : as.sum = p * B) :
    Bins p (B + 4 * (p * B + 1)) (owners (2 * (p * B) + 1) (p * B + 1) as) ↔
      ExactFourBin p B as := by
  constructor
  · rintro ⟨β, hlt, hβ⟩
    have hβp (i : Fin as.length) : β i < p := by
      obtain ⟨s, hs, h⟩ := List.mem_iff_getElem.1 (mem_owners (p := p) (B := B).2 i.isLt)
      exact h ▸ hlt ⟨s, hs⟩
    have key (k : Fin p) : #{i : Fin as.length | β i = k} = 4 ∧
        ∑ i ∈ {i : Fin as.length | β i = k}, as[i] = B := by
      have h := (card_owners hsum (β · = k)).symm.trans (hβ k k.isLt)
      have h₁ : ∑ i ∈ {i : Fin as.length | β i = k}, as[i] ≤ p * B := by
        rw [← hsum, ← Fin.sum_univ_getElem]
        exact sum_le_sum_of_subset (filter_subset _ _)
      have h₂ : B ≤ p * B := Nat.le_mul_of_pos_left _ k.pos
      have h₃ := congrArg (· / (p * B + 1)) h
      simp only [Nat.add_mul_div_right _ _ (Nat.succ_pos _), zero_add,
        Nat.div_eq_of_lt (Nat.lt_succ_of_le h₁), Nat.div_eq_of_lt (Nat.lt_succ_of_le h₂)] at h₃
      rw [h₃] at h
      exact ⟨h₃, by omega⟩
    exact ⟨fun i => ⟨β i, hβp i⟩, fun k => by simpa [Fin.ext_iff] using (key k).1,
      fun k => by simpa [Fin.ext_iff] using (key k).2⟩
  · rintro ⟨bin, hcard, hbin⟩
    let β (i : ℕ) : ℕ := if h : i < as.length then bin ⟨i, h⟩ else 0
    have hβ (i : Fin as.length) : β i = bin i := by simp [β]
    refine ⟨β, fun s => ?_, fun k hk => ?_⟩
    · have h := hβ ⟨_, mem_owners.1 (List.getElem_mem s.isLt)⟩
      exact h.trans_lt (Fin.isLt _)
    · have h₁ := hcard ⟨k, hk⟩
      have h₂ := hbin ⟨k, hk⟩
      simp only [Fin.ext_iff, List.get_eq_getElem] at h₁ h₂
      rw [card_owners hsum (β · = k)]
      simp only [hβ, h₁, Fin.getElem_fin, h₂]

/-! ### Graphs -/

-- The instance of a graph with vertices `0, …, n - 1` and edges `es`.
private def ofGraph (n : ℕ) (es : List (ℕ × ℕ)) : PrecedenceUnitTaskTardinessInstance :=
  let p := (9 * n + 3) * es.length
  let B := binTarget ((4 * n + 1) * es.length)
  chains p (B + 4 * (p * B + 1)) (owners (2 * (p * B) + 1) (p * B + 1) (colorItems n es))

open Cslib.Complexity.Karp in
private theorem ofGraph_correct {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (ofGraph n es) ∧
      (PrecedenceUnitTaskTardinessFeasible (ofGraph n es) ↔ (edgeGraph n es).Colorable 3) := by
  have hp : 0 < (9 * n + 3) * es.length := Nat.mul_pos (by omega) hm
  have hq : 1 ≤ (4 * n + 1) * es.length := Nat.mul_pos (by omega) hm
  have hcut : 3 * n * es.length ≤ (4 * n + 1) * es.length := Nat.mul_le_mul_right _ (by omega)
  have hl := length_colorTriples n es
  have hl' : (colorTriples n es).length =
      3 * ((4 * n + 1) * es.length) - 3 * n * es.length := by
    have : 3 * ((4 * n + 1) * es.length) = (9 * n + 3) * es.length + 3 * n * es.length := by ring
    omega
  have hb := colorTriples_bounds n es hn hm hes
  obtain ⟨hx, hy, hz⟩ := colorTriples_mults n es hn hm hes
  have hlen := (fourBinItems_length_and_pos _ _ _ hq hcut hl').1
  have hsum := fourBinItems_sum _ _ _ hq hcut hl' hb hx hy hz
  have h₄ := threeDM_iff_exactFourBin _ _ (colorTriples n es) hq hb hx hy hz
  rw [hl] at hlen hsum h₄
  have hS := length_owners hlen hsum
  exact ⟨wellFormed_chains hS hp (by omega), (feasible_chains hS hp (by omega)).trans
    ((bins_iff_exactFourBin hsum).trans
      (h₄.symm.trans (colorable_iff_threeDM n es hn hm hes).symm))⟩

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open MetaMathlibExt.TM2Composition (eval_mono)
open PolyRaw (fst snd pair const natAdd natMul natSub cons singleton append nil listFlatMap
  listFlatMapIdx listMap)

section Poly

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- Numbers computed in polynomial time whose values, not only their sizes, are polynomial.
private def Small (g : α → ℕ) : Prop :=
  PolyRaw g ∧ ∃ r : Polynomial ℕ, ∀ a, g a ≤ r.eval (bitEncode a).length

private theorem Small.const (k : ℕ) : Small fun _ : α => k := ⟨PolyRaw.const k, .C k, by simp⟩

private theorem Small.add {f g : α → ℕ} (hf : Small f) (hg : Small g) :
    Small fun a => f a + g a := by
  obtain ⟨hf, r, hr⟩ := hf
  obtain ⟨hg, r', hr'⟩ := hg
  exact ⟨natAdd hf hg, r + r', fun a => by
    rw [Polynomial.eval_add]
    exact add_le_add (hr a) (hr' a)⟩

private theorem Small.mul {f g : α → ℕ} (hf : Small f) (hg : Small g) :
    Small fun a => f a * g a := by
  obtain ⟨hf, r, hr⟩ := hf
  obtain ⟨hg, r', hr'⟩ := hg
  exact ⟨natMul hf hg, r * r', fun a => by
    rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul (hr a) (hr' a)⟩

private theorem Small.pow {f : α → ℕ} (hf : Small f) (k : ℕ) : Small fun a => f a ^ k := by
  induction k with
  | zero => exact Small.const 1
  | succ k ih => exact ih.mul hf

private theorem Small.mono {f g : α → ℕ} (hg : Small g) (hf : PolyRaw f) (h : ∀ a, f a ≤ g a) :
    Small f :=
  ⟨hf, hg.2.imp fun _ hr a => (h a).trans (hr a)⟩

private theorem Small.length {l : α → List β} (hl : PolyRaw l) : Small fun a => (l a).length := by
  refine ⟨hl.comp PolyRaw.length, ?_⟩
  obtain ⟨F, hF, he⟩ := hl
  obtain ⟨r, hr⟩ := ComplexityTheory.IsPolyTime.length_bound hF
  exact ⟨r, fun a => (PolyRaw.length_le_encode_list _).trans (he a ▸ hr _)⟩

private theorem Small.comp_fst {g : α → ℕ} (hg : Small g) : Small fun x : α × β => g x.1 := by
  obtain ⟨hg, r, hr⟩ := hg
  refine ⟨fst.comp hg, r, fun x => (hr x.1).trans (eval_mono r ?_)⟩
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem Small.range {g : α → ℕ} (hg : Small g) : PolyRaw fun a => List.range (g a) :=
  PolyRaw.range hg.1 _ hg.2.choose_spec

private theorem polyPow {f : α → ℕ} (hf : PolyRaw f) (k : ℕ) : PolyRaw fun a => f a ^ k := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact natMul ih hf

private theorem polyIteLt {a b : α → ℕ} {f g : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => if a x < b x then f x else g x :=
  (PolyRaw.ite ((pair ha hb).comp PolyRaw.natLt) hf hg).congr fun _ => by simp

private theorem polyIteEq {a b : α → ℕ} {f g : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => if a x = b x then f x else g x :=
  (PolyRaw.ite ((pair ha hb).comp PolyRaw.natEq) hf hg).congr fun _ => by simp

private theorem polyGetD {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) (d : β) :
    PolyRaw fun a => (l a).getD (i a) d := by
  obtain ⟨F, hF, he⟩ := (pair hl hi).comp PolyRaw.dropTakeOne
  refine ⟨fun x => if (F x).isEmpty then bitEncode d else firstFrame (F x),
    polyIte (hF.comp polyIsEmpty) (polyConst _) (hF.comp polyFirstFrame), fun a => ?_⟩
  simp only [he]
  by_cases h : i a < (l a).length
  · have h' : ((l a).drop (i a)).take 1 = [(l a)[i a]] := by
      rw [List.drop_eq_getElem_cons h]
      rfl
    have := frames_cons_isEmpty (bitEncode (l a)[i a]) []
    rw [h', PolyRaw.encode_cons, PolyRaw.encode_nil, List.getD_eq_getElem _ _ h,
      ite_eq_right (by simp_all), firstFrame_delimit]
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem polyReplicateSmall {g : α → ℕ} {f : α → β} (hg : Small g) (hf : PolyRaw f) :
    PolyRaw fun a => List.replicate (g a) (f a) :=
  (listMap (f := fun a (_ : ℕ) => f a) hg.range (fst.comp hf)).congr fun a => by simp

private theorem polyOwners {W M : α → ℕ} {as : α → List ℕ} (hW : Small W) (hM : PolyRaw M)
    (has : PolyRaw as) : PolyRaw fun a => owners (W a) (M a) (as a) := by
  have h : PolyRaw fun x : α × (ℕ × ℕ) => x.2.1 + M x.1 := natAdd PolyRaw.snd_fst (fst.comp hM)
  have hmin : Small fun x : α × (ℕ × ℕ) => min (x.2.1 + M x.1) (W x.1) :=
    hW.comp_fst.mono ((polyIteLt h (fst.comp hW.1) h (fst.comp hW.1)).congr fun x => by
      split_ifs <;> omega) fun _ => min_le_right _ _
  exact listFlatMapIdx (f := fun a x => List.replicate (min (x.1 + M a) (W a)) x.2) has
    (polyReplicateSmall hmin PolyRaw.snd_snd)

private theorem polyOfJobs {J : α → List (ℕ × ℕ)} {K : α → ℕ} (hJ : PolyRaw J) (hK : PolyRaw K) :
    PolyRaw fun a => ofJobs (J a) (K a) := by
  refine pair (pair (listMap (f := fun _ j => (1, 1, j.2)) hJ
    (pair (const 1) (pair (const 1) PolyRaw.snd_snd))) hK) ?_
  refine listFlatMapIdx (f := fun a x => (J a).zipIdx.flatMap fun y =>
    if x.1.1 = y.1.1 ∧ x.2 < y.2 then [(x.2, y.2)] else []) hJ ?_
  refine listFlatMapIdx (h := fun p : α × ((ℕ × ℕ) × ℕ) => J p.1) (f := fun p y =>
    if p.2.1.1 = y.1.1 ∧ p.2.2 < y.2 then [(p.2.2, y.2)] else []) (fst.comp hJ) ?_
  have h₁ : PolyRaw fun q : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => q.1.2.2 :=
    fst.comp PolyRaw.snd_snd
  have h₂ : PolyRaw fun q : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => q.2.2 := PolyRaw.snd_snd
  have h₃ : PolyRaw fun q : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => q.1.2.1.1 :=
    (fst.comp PolyRaw.snd_fst).comp fst
  have h₄ : PolyRaw fun q : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => q.2.1.1 :=
    PolyRaw.snd_fst.comp fst
  exact (polyIteEq h₃ h₄ (polyIteLt h₁ h₂ (singleton (pair h₁ h₂)) nil) nil).congr
    fun _ => (ite_and _ _ _ _).symm

private theorem polyChains {p c : α → ℕ} {o : α → List ℕ} (hp : Small p) (hc : PolyRaw c)
    (ho : PolyRaw o) : PolyRaw fun a => chains (p a) (c a) (o a) := by
  have hT : PolyRaw fun a => p a * (2 * c a + 1) :=
    natMul hp.1 (natAdd (natMul (const 2) hc) (const 1))
  have hpairs : PolyRaw fun a => (o a).flatMap fun i => (o a).flatMap fun j =>
      if j = i then [i] else [] :=
    listFlatMap (f := fun a i => (o a).flatMap fun j => if j = i then [i] else []) ho
      (listFlatMap (h := fun p : α × ℕ => o p.1)
        (f := fun p j => if j = p.2 then [p.2] else []) (fst.comp ho)
        (polyIteEq snd (fst.comp snd) (singleton (fst.comp snd)) nil))
  refine polyOfJobs (append (listMap (f := fun a k => (0, (k + 1) * (2 * c a + 1))) hp.range ?_)
    (append (listMap (f := fun a i => (i + 1, p a * (2 * c a + 1))) ho ?_)
      (listMap (f := fun _ i => (i + 1, 1)) ho ?_)))
    (PolyRaw.natDiv (natAdd (hpairs.comp PolyRaw.length)
      (natMul (ho.comp PolyRaw.length) (natSub hT (const 2)))) (const 2))
  · exact pair (const 0) (natMul (natAdd snd (const 1))
      (natAdd (natMul (const 2) (fst.comp hc)) (const 1)))
  · exact pair (natAdd snd (const 1)) (fst.comp hT)
  · exact pair (natAdd snd (const 1)) (const 1)

-- Arithmetic on numbers in binary, comparisons, pairs and explicit lists.
local macro "poly" : tactic => `(tactic| with_reducible repeat' first
  | assumption
  | exact const _
  | refine polyIteLt ?_ ?_ ?_ ?_
  | refine polyIteEq ?_ ?_ ?_ ?_
  | refine pair ?_ ?_
  | refine cons ?_ ?_
  | refine natAdd ?_ ?_
  | refine natMul ?_ ?_
  | refine natSub ?_ ?_
  | refine polyPow ?_ _)

private theorem polyFourBinItems {q cut : α → ℕ} {ts : α → List (ℕ × ℕ × ℕ)} (hq : Small q)
    (hcut : PolyRaw cut) (hts : PolyRaw ts) :
    PolyRaw fun a => fourBinItems (q a) (cut a) (ts a) := by
  have h₁ : PolyRaw fun x : α × ℕ => q x.1 := fst.comp hq.1
  have h₂ : PolyRaw fun x : α × ℕ => cut x.1 := fst.comp hcut
  have h₃ : PolyRaw fun x : α × ℕ => x.2 := snd
  refine append (append (append ?_ ?_) ?_) ?_
  · refine listFlatMap hq.range ?_
    dsimp only [binVal]
    poly
  · refine listFlatMap hq.range ?_
    dsimp only [binVal]
    poly
  · refine listFlatMap hq.range ?_
    dsimp only [binVal]
    poly
  · have h₁ : PolyRaw fun x : α × (ℕ × ℕ × ℕ) => q x.1 := fst.comp hq.1
    have h₂ : PolyRaw fun x : α × (ℕ × ℕ × ℕ) => x.2.1 := PolyRaw.snd_fst
    have h₃ : PolyRaw fun x : α × (ℕ × ℕ × ℕ) => x.2.2.1 := PolyRaw.snd_snd.comp fst
    have h₄ : PolyRaw fun x : α × (ℕ × ℕ × ℕ) => x.2.2.2 := PolyRaw.snd_snd.comp snd
    refine listMap hts ?_
    dsimp only [binVal]
    poly

private theorem polyColorTriples {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : Small n)
    (hes : PolyRaw es) : PolyRaw fun a => colorTriples (n a) (es a) := by
  have hm := Small.length hes
  have hfree (c : ℕ) : PolyRaw fun a => freeTriples (n a) (es a).length c := by
    have h₁ : PolyRaw fun x : α × ℕ => n x.1 := fst.comp hn.1
    have h₂ : PolyRaw fun x : α × ℕ => (es x.1).length := fst.comp hm.1
    have h₃ : PolyRaw fun x : α × ℕ => x.2 := snd
    refine listMap hm.range ?_
    poly
  have h₁ : PolyRaw fun x : (α × ℕ) × ℕ => n x.1.1 := fst.comp (fst.comp hn.1)
  have h₂ : PolyRaw fun x : (α × ℕ) × ℕ => (es x.1.1).length := fst.comp (fst.comp hm.1)
  have h₃ : PolyRaw fun x : (α × ℕ) × ℕ => x.1.2 := fst.comp snd
  have h₄ : PolyRaw fun x : (α × ℕ) × ℕ => x.2 := snd
  have hpass (c : ℕ) : PolyRaw fun a => passTriples (n a) (es a).length c := by
    refine listFlatMap hn.range (listMap hm.comp_fst.range ?_)
    poly
  have habsorb (c : ℕ) : PolyRaw fun a => absorbTriples (n a) (es a).length c := by
    have h₅ : PolyRaw fun x : (α × ℕ) × ℕ => (x.2 + 1) % (es x.1.1).length :=
      (pair (natAdd h₄ (const 1)) h₂).comp BinaryNatArith.natMod_raw
    refine listFlatMap hn.range (listMap hm.comp_fst.range ?_)
    poly
  have hport (c : ℕ) : PolyRaw fun a => portTriples (n a) (es a) c := by
    have h := polyGetD (fst.comp (fst.comp hes)) h₄ (0, 0)
    have h₅ := h.comp fst
    have h₆ := h.comp snd
    refine listFlatMap hn.range (listMap hm.comp_fst.range ?_)
    dsimp only [dummyRank]
    poly
  exact append (append (append (append (append (hfree 0) (hfree 1)) (hfree 2))
    (append (append (hpass 0) (hpass 1)) (hpass 2)))
    (append (append (habsorb 0) (habsorb 1)) (habsorb 2)))
    (append (append (hport 0) (hport 1)) (hport 2))

private theorem polyOfGraph {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : Small n)
    (hes : PolyRaw es) : PolyRaw fun a => ofGraph (n a) (es a) := by
  have hm := Small.length hes
  have hp : Small fun a => (9 * n a + 3) * (es a).length :=
    (((Small.const 9).mul hn).add (.const 3)).mul hm
  have hq : Small fun a => (4 * n a + 1) * (es a).length :=
    (((Small.const 4).mul hn).add (.const 1)).mul hm
  have hq' : Small fun a => (4 * n a + 1) * (es a).length - 1 :=
    hq.mono (natSub hq.1 (const 1)) fun _ => Nat.sub_le _ _
  have hR := (Small.const 4).mul hq
  have hB : Small fun a => binTarget ((4 * n a + 1) * (es a).length) :=
    ((((Small.const 85).mul ((Small.const 9).mul (hR.pow 3))).add
      (hq'.mul ((Small.const 9).mul (hR.pow 2)))).add (hq'.mul ((Small.const 9).mul hR))).add
        (hq'.mul (.const 9)) |>.add (.const 5)
  have hpB := hp.mul hB
  exact polyChains hp (natAdd hB.1 (natMul (const 4) (natAdd hpB.1 (const 1))))
    (polyOwners (((Small.const 2).mul hpB).add (.const 1)) (natAdd hpB.1 (const 1))
      (polyFourBinItems hq (natMul (natMul (const 3) hn.1) hm.1) (polyColorTriples hn hes)))

end Poly

-- The word `x.1` bounds the number of vertices. An extra edge on two new vertices makes the edge
-- list nonempty.
private def build (x : List Bool × GraphColoring.GraphColoringInstance) :
    PrecedenceUnitTaskTardinessInstance :=
  let n := x.1.length + x.2.2.1.length
  ofGraph (n + 3) ((n, n + 1) :: x.2.2.1)

private theorem polyBuild : PolyRaw build := by
  have hes : PolyRaw fun x : List Bool × GraphColoring.GraphColoringInstance => x.2.2.1 :=
    snd.comp PolyRaw.snd_fst
  have hn : Small fun x : List Bool × GraphColoring.GraphColoringInstance =>
      x.1.length + x.2.2.1.length := (Small.length fst).add (Small.length hes)
  exact polyOfGraph (hn.add (.const 3)) (cons (pair hn.1 (natAdd hn.1 (const 1))) hes)

/-! ### The reduction -/

open Cslib.Complexity.Karp GraphColoring.Hardness GraphColoring.Transducer

private theorem length_gad (es : List (ℕ × ℕ)) (c : ℕ) : (gad c es).length = 6 * es.length := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [gad, List.length_append, ih, List.length_cons]
    simp only [gadget, List.length_cons, List.length_nil]
    omega

private theorem build_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (build (encodeE n es, target n es)) ∧
      (PrecedenceUnitTaskTardinessFeasible (build (encodeE n es, target n es)) ↔
        (edgeGraph n es).Colorable 3) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (gad_good n es n le_rfl hb').2
  have hgN : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (encodeE n es).length + (gad n es).length := ⟨_, rfl⟩
  have hle : n + 3 * es.length ≤ N := by
    rw [hN, length_gad, encodeE, List.length_append, List.length_replicate]
    omega
  have hes : ∀ e ∈ (N, N + 1) :: gad n es, e.1 < N + 3 ∧ e.2 < N + 3 ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · dsimp only
      omega
    · have := hgN e he
      omega
  have h : build (encodeE n es, target n es) = ofGraph (N + 3) ((N, N + 1) :: gad n es) := by
    rw [hN]
    rfl
  rw [h]
  refine (ofGraph_correct (by omega) (by simp) hes).imp_right fun h => h.trans ?_
  rw [← colorable_target_iff hb]
  change _ ↔ (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3
  rw [colorable_iff_exists_colProper hes, colorable_iff_exists_colProper hgN]
  refine ⟨fun ⟨c, hc⟩ => ⟨c, hc.mono (List.subset_cons_self _ _)⟩, fun ⟨c, hc⟩ =>
    ⟨fun v => if v = N then 0 else if v = N + 1 then 1 else c v, fun e he => ?_⟩⟩
  rcases List.mem_cons.1 he with rfl | he
  · simp
  · have := hgN e he
    simpa [show e.1 ≠ N by omega, show e.1 ≠ N + 1 by omega, show e.2 ≠ N by omega,
      show e.2 ≠ N + 1 by omega] using hc e he

/-- **SAT reduces to SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Leung and Young (1990) (abstract). The scheduling model and
the chain-like precedence relation are those of Lenstra and Rinnooy Kan (1980), Section 1, who leave
the $\sum T_j$ case open. -/
public theorem satDec_polyManyOneRed_chainsUnitTaskTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitTaskTardinessDec := by
  obtain ⟨F, hF, henc⟩ := polyBuild
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp (polyPack polyEncode isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  obtain ⟨hw, hf⟩ := build_correct hb
  have h : delimit (bitEncode (encodeE n es)) ++ bitEncode (target n es) =
      bitEncode (encodeE n es, target n es) := rfl
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, h, henc, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true]
  simp only [chainsUnitTaskTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨hw, hf.2 h.2⟩,
    fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, hf.1 h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
