/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheRegularizedLeader
import MathlibExt.Analysis.Convex.StrongConvexMinimizer
public import Mathlib.Tactic.NormNum

/-!
# Follow the regularized leader tests

Concrete checks on the reals. A one-round run has regret `1` against the
comparator `-1`, verified against the be-the-leader bound `3 / 2` and the
tight main bound `1`. With zero losses, every constant minimizing sequence
is a run and the be-the-leader bound is the regularizer gap. One-dimensional
lazy descent takes the nearest-point iterate `-1`, the clamped lazy point
`-2`, through the pinned equivalence. A two-round oscillating linear example
has regret `1`, while the unregularized round-two objective vanishes
identically. At step `1 / 2` the one-round RFTL run takes `-1 / 2` with
tight regret `1 / 2`, and the scaled round-one objective separates `-1 / 2`
from `-1`. A two-gradient lazy sequence transfers through the equivalence
at round index `1` to the two-loss minimizer `-1 / 2`.
-/

namespace Cslib.MachineLearning.FollowTheRegularizedLeader

open MathlibExt.Analysis.Convex.StrongConvexMinimizer
open scoped InnerProductSpace

/-- Test set: the interval `[-1, 1]`. -/
private def K1 : Set ℝ := Set.Icc (-1) 1

/-- Test regularizer: half the squared distance to the origin. -/
private noncomputable def psi2 : ℝ → ℝ := fun x => ‖x - 0‖ ^ 2 / 2

private lemma hK1 : Convex ℝ K1 := convex_Icc _ _

private lemma hpsi2 : StrongConvexOn K1 1 psi2 := strongConvexOn_half_sq_dist 0 hK1

private lemma K1_mem0 : (0 : ℝ) ∈ K1 := by
  simp only [K1, Set.mem_Icc]
  constructor <;> norm_num

private lemma K1_mem_neg1 : (-1 : ℝ) ∈ K1 := by
  simp only [K1, Set.mem_Icc]
  constructor <;> norm_num

private lemma K1_mem_half : (1 / 2 : ℝ) ∈ K1 := by
  simp only [K1, Set.mem_Icc]
  constructor <;> norm_num

private lemma psi2_zero : psi2 0 = 0 := by
  simp only [psi2, sub_self, norm_zero]
  norm_num

private lemma psi2_neg1 : psi2 (-1) = 1 / 2 := by
  simp only [psi2, sub_zero, norm_neg, norm_one]
  norm_num

private lemma min_psi2 : IsMinOn psi2 K1 0 := by
  rw [isMinOn_iff]
  intro y _
  have hnn : (0 : ℝ) ≤ psi2 y := by
    simp only [psi2]
    positivity
  rw [psi2_zero]
  exact hnn

private lemma min_cumObj_zero (ell : ℕ → ℝ → ℝ) :
    IsMinOn (cumObj psi2 ell 0) K1 0 := by
  have hfun : cumObj psi2 ell 0 = psi2 := by
    funext y
    simp [cumObj]
  rw [hfun]
  exact min_psi2

private lemma min_plus_id : IsMinOn (fun y => psi2 y + y) K1 (-1) := by
  rw [isMinOn_iff]
  intro y _
  change psi2 (-1) + -1 ≤ psi2 y + y
  have e : psi2 y = ‖y‖ ^ 2 / 2 := by simp only [psi2, sub_zero]
  have hnorm : ‖y‖ ^ 2 = y ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_abs y
  rw [psi2_neg1, e, hnorm]
  nlinarith [sq_nonneg (y + 1)]

/-! ## One-round run on the reals -/

/-- One-round linear loss: the identity at round zero, zero after. -/
private def ell1 : ℕ → ℝ → ℝ := fun t => if t = 0 then id else 0

/-- FTRL iterates for `ell1`: `0`, then `-1` forever. -/
private def x1 : ℕ → ℝ := fun t => if t = 0 then 0 else -1

private lemma x1_0 : x1 0 = 0 := rfl

private lemma x1_ne0 : ∀ t, t ≠ 0 → x1 t = -1 := fun t ht => by simp [x1, ht]

private lemma e10 : ∀ y, ell1 0 y = y := fun _ => rfl

private lemma ell1_van : ∀ s y, s ≠ 0 → ell1 s y = 0 := fun s y hs0 => by simp [ell1, hs0]

private lemma sum_ell1 (t : ℕ) (ht : t ≠ 0) (y : ℝ) :
    ∑ s ∈ Finset.range t, ell1 s y = y := by
  have ht1 : 1 ≤ t := by omega
  have hsub : Finset.range 1 ⊆ Finset.range t := by
    intro s hs
    simp only [Finset.mem_range] at hs ⊢
    omega
  have hvan : ∀ s ∈ Finset.range t, s ∉ Finset.range 1 → ell1 s y = 0 := by
    intro s _ hs1
    simp only [Finset.mem_range, not_lt] at hs1
    exact ell1_van s y (by omega)
  have hsplit := Finset.sum_subset hsub hvan
  rw [← hsplit, Finset.sum_range_one]
  exact e10 y

private lemma run1 : IsFTRLRun K1 psi2 ell1 x1 := by
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [x1_0]
    exact ⟨K1_mem0, min_cumObj_zero _⟩
  · have hx1 := x1_ne0 t ht
    rw [hx1]
    refine ⟨K1_mem_neg1, ?_⟩
    have hfun : cumObj psi2 ell1 t = fun y => psi2 y + y := by
      funext y
      simp only [cumObj]
      rw [sum_ell1 t ht y]
    rw [hfun]
    exact min_plus_id

/-- The computed one-round iterates. -/
example : x1 0 = 0 := rfl

example : x1 1 = -1 := rfl

/-- The one-round regret against `-1` is `1`. -/
private lemma regret1 :
    (∑ t ∈ Finset.range 1, (ell1 t (x1 t) - ell1 t (-1))) = 1 := by
  rw [Finset.sum_range_one]
  simp only [x1_0, e10]
  norm_num

private lemma rhs_btl1 : psi2 (-1) - psi2 (x1 0) +
    ∑ t ∈ Finset.range 1, (ell1 t (x1 t) - ell1 t (x1 (t + 1))) = 3 / 2 := by
  have x11 : x1 (0 + 1) = -1 := x1_ne0 _ (by norm_num)
  rw [Finset.sum_range_one]
  simp only [psi2_neg1, x1_0, psi2_zero, x11, e10]
  norm_num

/-- The be-the-leader bound holds with numbers: `1 ≤ 3 / 2`. -/
example : (1 : ℝ) ≤ 3 / 2 := by
  have hbtl := be_the_leader run1 K1_mem_neg1 1
  simp only [regret1, rhs_btl1] at hbtl
  exact hbtl

private lemma conv_ell1 : ∀ t, ConvexOn ℝ K1 (ell1 t) := by
  intro t
  by_cases ht : t = 0
  · subst ht
    have e0 : ell1 0 = id := rfl
    rw [e0]
    exact convexOn_id hK1
  · have hfun : ell1 t = fun _ => 0 := by
      funext y
      exact ell1_van t y ht
    rw [hfun]
    exact convexOn_const 0 hK1

private lemma lips_ell1 :
    ∀ t, ∀ y ∈ K1, ell1 t (x1 t) - ell1 t y ≤ 1 * ‖x1 t - y‖ := by
  intro t y _
  by_cases ht : t = 0
  · subst ht
    have hx0 : x1 0 = 0 := rfl
    have he0 : ∀ z, ell1 0 z = z := fun z => rfl
    rw [hx0]
    simp only [he0]
    have e1 : (0 : ℝ) - y = -y := zero_sub y
    have e2 : ‖(0 : ℝ) - y‖ = ‖y‖ := by
      rw [e1, norm_neg]
    rw [e2, e1, Real.norm_eq_abs]
    have hneg := neg_le_abs y
    linarith [hneg]
  · have he : ∀ z, ell1 t z = 0 := fun z => ell1_van t z ht
    rw [he, he]
    simp only [sub_self]
    positivity

private lemma rhs_main1 : psi2 (-1) - psi2 (x1 0) +
    ∑ _ ∈ Finset.range 1, ((1 : ℝ) ^ 2 / (2 * 1)) = 1 := by
  rw [Finset.sum_range_one]
  simp only [psi2_neg1, x1_0, psi2_zero]
  norm_num

/-- The main bound holds with numbers, tightly: `1 ≤ 1`. -/
example : (1 : ℝ) ≤ 1 := by
  have hmain :=
    regret_le_of_strongConvexOn run1 one_pos hpsi2 conv_ell1 lips_ell1 K1_mem_neg1 1
  simp only [regret1, rhs_main1] at hmain
  exact hmain

/-! ## Zero losses -/

/-- With zero losses, every constant minimizing sequence is a run. -/
private lemma zero_is_run (K : Set ℝ) (psi : ℝ → ℝ) (c : ℝ) (hc : c ∈ K)
    (hmin : IsMinOn psi K c) :
    IsFTRLRun K psi (fun _ _ => 0) (fun _ => c) := by
  intro t
  refine ⟨hc, ?_⟩
  have hfun : cumObj psi (fun _ _ => 0) t = psi := by
    funext y
    simp [cumObj]
  rw [hfun]
  exact hmin

/-- With zero losses the regret sum vanishes. -/
example (c u : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, ((fun _ _ => (0 : ℝ)) t c - (fun _ _ => 0) t u)) = 0 := by
  simp

/-- With zero losses the be-the-leader bound is the regularizer gap. -/
example (K : Set ℝ) (psi : ℝ → ℝ) (c : ℝ) (hc : c ∈ K) (hmin : IsMinOn psi K c)
    (u : ℝ) (hu : u ∈ K) (T : ℕ) : (0 : ℝ) ≤ psi u - psi c := by
  have hbtl := be_the_leader (zero_is_run K psi c hc hmin) hu T
  simpa using hbtl

/-! ## Euclidean lazy descent in one dimension -/

/-- One-dimensional gradients: `2` at round zero, zero after. -/
private def g3 : ℕ → ℝ := fun s => if s = 0 then 2 else 0

private lemma hg3_0 : g3 0 = 2 := rfl

/-- The lazy point after one round is `-2`. -/
private lemma lazy_pt : (0 : ℝ) - (1 : ℝ) • ∑ s ∈ Finset.range 1, g3 s = -2 := by
  rw [Finset.sum_range_one, hg3_0, smul_eq_mul]
  norm_num

/-- The nearest point in `K1` to the lazy point is `-1`. -/
private lemma near_pt : IsMinOn
    (fun y => ‖y - ((0 : ℝ) - (1 : ℝ) • ∑ s ∈ Finset.range 1, g3 s)‖ ^ 2 / 2)
    K1 (-1) := by
  rw [lazy_pt, isMinOn_iff]
  intro y hy
  obtain ⟨hylo, -⟩ := Set.mem_Icc.mp hy
  have ept : (-1 : ℝ) - (-2) = 1 := by norm_num
  have hL : ‖(-1 : ℝ) - (-2)‖ ^ 2 / 2 = 1 / 2 := by
    rw [ept, Real.norm_eq_abs, abs_one]
    norm_num
  rw [hL]
  have h1 : (1 : ℝ) ≤ y + 2 := by linarith [hylo]
  have h2 : (1 : ℝ) ^ 2 ≤ (y + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [one_pow] at h2
  have hR : ‖y - (-2)‖ ^ 2 / 2 = (y + 2) ^ 2 / 2 := by
    rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (by linarith [hylo])]
  rw [hR]
  linarith [h2]

/-- The RFTL iterate is `-1` too, through the pinned equivalence. -/
private lemma rftl_pt : IsMinOn
    (fun y => 1 * ∑ s ∈ Finset.range 1, innerSL ℝ (g3 s) y + ‖y - 0‖ ^ 2 / 2)
    K1 (-1) := by
  have hiff := rftl_eq_lazyProjGD (K := K1) (η := 1) (g := g3) (x0 := 0) (x := -1) 1
  exact hiff.mpr near_pt

/-- The iterate `-1` is the lazy point `-2` clamped to `[-1, 1]`. -/
example : (-1 : ℝ) = min 1 (max (-1) (-2)) := by
  rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]

/-! ## Two-round oscillating linear example -/

/-- Oscillating linear losses: `y`, then `-y`, then zero. -/
private def ell4 : ℕ → ℝ → ℝ :=
  fun t => if t = 0 then id else if t = 1 then (fun y => -y) else 0

/-- FTRL iterates: `0`, `-1`, then `0` forever. -/
private def x4 : ℕ → ℝ := fun t => if t = 1 then -1 else 0

private lemma x40 : x4 0 = 0 := rfl

private lemma x41 : x4 1 = -1 := rfl

private lemma x4n : ∀ t, t ≠ 1 → x4 t = 0 := fun t ht => by simp [x4, ht]

private lemma e40 : ∀ y, ell4 0 y = y := fun _ => rfl

private lemma e41 : ∀ y, ell4 1 y = -y := fun _ => rfl

private lemma ell4_van : ∀ s y, s ≠ 0 → s ≠ 1 → ell4 s y = 0 :=
  fun s y hs0 hs1 => by simp [ell4, hs0, hs1]

private lemma sum_ell4_two (y : ℝ) : ∑ s ∈ Finset.range 2, ell4 s y = 0 := by
  have e2 : (2 : ℕ) = 1 + 1 := by norm_num
  rw [e2, Finset.sum_range_succ, Finset.sum_range_one, e40 y, e41 y]
  ring

private lemma run4 : IsFTRLRun K1 psi2 ell4 x4 := by
  intro t
  by_cases ht1 : t = 1
  · subst ht1
    rw [x41]
    refine ⟨K1_mem_neg1, ?_⟩
    have hfun : cumObj psi2 ell4 1 = fun y => psi2 y + y := by
      funext y
      simp only [cumObj, Finset.sum_range_one, e40]
    rw [hfun]
    exact min_plus_id
  · by_cases ht0 : t = 0
    · subst ht0
      rw [x40]
      exact ⟨K1_mem0, min_cumObj_zero _⟩
    · have hx4 := x4n t ht1
      rw [hx4]
      refine ⟨K1_mem0, ?_⟩
      have ht2 : 2 ≤ t := by omega
      have hsum : ∀ y, ∑ s ∈ Finset.range t, ell4 s y = 0 := by
        intro y
        have hsub : Finset.range 2 ⊆ Finset.range t := by
          intro s hs
          simp only [Finset.mem_range] at hs ⊢
          omega
        have hvan : ∀ s ∈ Finset.range t, s ∉ Finset.range 2 → ell4 s y = 0 := by
          intro s _ hs1
          simp only [Finset.mem_range, not_lt] at hs1
          exact ell4_van s y (by omega) (by omega)
        have hsplit := Finset.sum_subset hsub hvan
        rw [← hsplit]
        exact sum_ell4_two y
      have hfun : cumObj psi2 ell4 t = psi2 := by
        funext y
        simp only [cumObj]
        rw [hsum y, add_zero]
      rw [hfun]
      exact min_psi2

/-- The two-round regret against `1 / 2` is `1`. -/
private lemma regret4 :
    (∑ t ∈ Finset.range 2, (ell4 t (x4 t) - ell4 t (1 / 2))) = 1 := by
  have e2 : (2 : ℕ) = 1 + 1 := by norm_num
  rw [e2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [x40, x41, e40, e41]
  norm_num

private lemma hpsi_half : psi2 (1 / 2) = 1 / 8 := by
  have h1 : ((1 / 2 : ℝ) - 0) = 1 / 2 := by norm_num
  have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  simp only [psi2]
  rw [h1, h2]
  norm_num

private lemma rhs_btl4 : psi2 (1 / 2) - psi2 (x4 0) +
    ∑ t ∈ Finset.range 2, (ell4 t (x4 t) - ell4 t (x4 (t + 1))) = 17 / 8 := by
  have e2 : (2 : ℕ) = 1 + 1 := by norm_num
  have x401 : x4 (0 + 1) = -1 := by
    rw [zero_add]
    exact x41
  have x411 : x4 (1 + 1) = 0 := x4n _ (by norm_num)
  rw [e2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hpsi_half, x40, psi2_zero, x401, x411, e40, e41]
  norm_num

/-- The be-the-leader bound holds with numbers: `1 ≤ 17 / 8`. -/
example : (1 : ℝ) ≤ 17 / 8 := by
  have hbtl := be_the_leader run4 K1_mem_half 2
  simp only [regret4, rhs_btl4] at hbtl
  exact hbtl

/-- Without the regularizer the round-two objective vanishes identically,
so plain follow-the-leader has nothing pinning down its iterate. -/
example : ∀ y, cumObj (fun _ => 0) ell4 2 y = 0 := by
  intro y
  simp only [cumObj, sum_ell4_two, add_zero]

/-! ## RFTL run on the one-round fixtures -/

/-- One-round RFTL gradient vectors: `1` at round zero, zero after. -/
private def g1v : ℕ → ℝ := fun s => if s = 0 then 1 else 0

/-- One-round RFTL linear losses: `innerSL` of the gradient vectors. -/
private noncomputable def g1 : ℕ → ℝ →L[ℝ] ℝ := fun s => innerSL ℝ (g1v s)

private lemma hg1v_0 : g1v 0 = 1 := rfl

private lemma g1v_van (s : ℕ) (hs0 : s ≠ 0) : g1v s = 0 := by simp [g1v, hs0]

private lemma innerSL_one_apply (y : ℝ) : innerSL ℝ 1 y = y := by
  simp only [coe_innerSL_apply, RCLike.inner_apply, conj_trivial, mul_one]

private lemma g1_0y (y : ℝ) : g1 0 y = y := by
  simp only [g1, hg1v_0]
  exact innerSL_one_apply y

private lemma g1_van (s : ℕ) (y : ℝ) (hs0 : s ≠ 0) : g1 s y = 0 := by
  simp [g1, g1v, hs0]

private lemma nrm_g1_0 : ‖g1 0‖ = 1 := by
  have e : g1 0 = innerSL ℝ 1 := rfl
  rw [e, innerSL_apply_norm, norm_one]

private lemma nrm_g1_le (t : ℕ) : ‖g1 t‖ ≤ 1 := by
  by_cases ht : t = 0
  · subst ht
    simp [nrm_g1_0]
  · have e : g1 t = innerSL ℝ 0 := by
      have ev : g1v t = 0 := g1v_van t ht
      simp only [g1]
      rw [ev]
    rw [e, innerSL_apply_norm, norm_zero]
    exact zero_le_one

private lemma sum_g1 (t : ℕ) (ht : t ≠ 0) (y : ℝ) :
    ∑ s ∈ Finset.range t, g1 s y = y := by
  have ht1 : 1 ≤ t := by omega
  have hsub : Finset.range 1 ⊆ Finset.range t := by
    intro s hs
    simp only [Finset.mem_range] at hs ⊢
    omega
  have hvan : ∀ s ∈ Finset.range t, s ∉ Finset.range 1 → g1 s y = 0 := by
    intro s _ hs1
    simp only [Finset.mem_range, not_lt] at hs1
    exact g1_van s y (by omega)
  have hsplit := Finset.sum_subset hsub hvan
  rw [← hsplit, Finset.sum_range_one]
  exact g1_0y y

private lemma runRFTL1 : IsRFTLRun K1 psi2 1 g1 x1 := by
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [x1_0]
    refine ⟨K1_mem0, ?_⟩
    have hfun : (fun y => (1:ℝ) * ∑ s ∈ Finset.range 0, g1 s y + psi2 y) = psi2 := by
      funext y
      simp
    rw [hfun]
    exact min_psi2
  · have hx1 := x1_ne0 t ht
    rw [hx1]
    refine ⟨K1_mem_neg1, ?_⟩
    have hfun : (fun y => (1:ℝ) * ∑ s ∈ Finset.range t, g1 s y + psi2 y) =
        fun y => psi2 y + y := by
      funext y
      rw [sum_g1 t ht y]
      ring
    rw [hfun]
    exact min_plus_id

private lemma runFTRL1 : IsFTRLRun K1 (fun y => psi2 y / 1) (fun t y => g1 t y) x1 :=
  IsRFTLRun.isFTRLRun one_pos runRFTL1

/-- The FTRL run starts in the set. -/
example : (0:ℝ) ∈ K1 := (runFTRL1 0).1

/-- The FTRL run minimizes the regularizer at round zero. -/
example : IsMinOn psi2 K1 0 := by
  have h0 := (runFTRL1 0).2
  rw [x1_0] at h0
  have hfun : cumObj (fun y => psi2 y / 1) (fun t y => g1 t y) 0 = psi2 := by
    funext y
    simp [cumObj]
  rw [hfun] at h0
  exact h0

private lemma regretRFTL1 :
    (∑ t ∈ Finset.range 1, g1 t (x1 t - (-1))) = 1 := by
  have e : (0:ℝ) - (-1) = 1 := by norm_num
  rw [Finset.sum_range_one, x1_0, e]
  exact g1_0y 1

private lemma rhs_rftl1 : (psi2 (-1) - psi2 (x1 0)) / 1 +
    1 / (2 * 1) * ∑ t ∈ Finset.range 1, ‖g1 t‖ ^ 2 = 1 := by
  rw [Finset.sum_range_one, nrm_g1_0, psi2_neg1, x1_0, psi2_zero]
  norm_num

/-- The RFTL bound holds with numbers, tightly: `1 ≤ 1`. -/
example : (1:ℝ) ≤ 1 := by
  have h := rftl_regret_le one_pos one_pos hpsi2 runRFTL1 K1_mem_neg1 1
  simp only [regretRFTL1, rhs_rftl1] at h
  exact h

private lemma regretOGD1 :
    (∑ t ∈ Finset.range 1, ⟪g1v t, x1 t - (-1)⟫_ℝ) = 1 := by
  have e1 : (0:ℝ) - (-1) = 1 := by norm_num
  rw [Finset.sum_range_one, x1_0]
  show innerSL ℝ (g1v 0) (0 - -1) = 1
  rw [hg1v_0, e1]
  exact innerSL_one_apply 1

private lemma rhs_ogd1 : ‖(-1:ℝ) - 0‖ ^ 2 / (2 * 1) +
    1 / 2 * ∑ t ∈ Finset.range 1, ‖g1v t‖ ^ 2 = 1 := by
  rw [Finset.sum_range_one, hg1v_0]
  simp only [sub_zero, norm_neg, norm_one]
  norm_num

/-- The lazy gradient bound holds with numbers, tightly: `1 ≤ 1`. -/
example : (1:ℝ) ≤ 1 := by
  have h := lazyOGD_regret_le one_pos hK1 runRFTL1 K1_mem_neg1 1
  simp only [regretOGD1, rhs_ogd1] at h
  exact h

private lemma hpsi2_div1 : StrongConvexOn K1 1 (fun y => psi2 y / 1) := by
  have hfun : (fun y => psi2 y / 1) = psi2 := by
    funext y
    simp
  rw [hfun]
  exact hpsi2

private lemma conv_g1 : ∀ t, ConvexOn ℝ K1 (g1 t) := by
  intro t
  refine ⟨hK1, fun y hy z hz a b ha hb hab => ?_⟩
  have hlin : g1 t (a • y + b • z) = a • g1 t y + b • g1 t z := by
    rw [map_add, map_smul, map_smul]
  linarith [hlin]

private lemma hL0_g1 : ∀ _ : ℕ, (0:ℝ) ≤ 1 := fun _ => zero_le_one

private lemma lips_g1 :
    ∀ t, ∀ y ∈ K1, g1 t (x1 t) - g1 t y ≤ 1 * ‖x1 t - y‖ := by
  intro t y _
  rw [← map_sub]
  have hnorm := (g1 t).le_opNorm (x1 t - y)
  rw [Real.norm_eq_abs] at hnorm
  have habs := (le_abs_self _).trans hnorm
  have hle := nrm_g1_le t
  have h7 : ‖g1 t‖ * ‖x1 t - y‖ ≤ 1 * ‖x1 t - y‖ :=
    mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  linarith [habs, h7]

private lemma stab_norm1 : ‖x1 0 - x1 (0 + 1)‖ = 1 := by
  have e : x1 (0 + 1) = -1 := x1_ne0 _ (by norm_num)
  rw [x1_0, e, sub_neg_eq_add, zero_add, norm_one]

private lemma stab_cost1 : g1 0 (x1 0) - g1 0 (x1 (0 + 1)) = 1 := by
  have e : x1 (0 + 1) = -1 := x1_ne0 _ (by norm_num)
  simp only [x1_0, e, g1_0y]
  norm_num

/-- The stability bound holds with numbers at round zero: `1 ≤ 1` twice. -/
example : (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 := by
  have hstab := stability runFTRL1 one_pos hpsi2_div1 conv_g1 hL0_g1 lips_g1 0
  simp only [stab_norm1, stab_cost1, div_one, one_pow] at hstab
  exact hstab

/-! ## RFTL run at step `1 / 2` -/

/-- RFTL iterates at step `1 / 2`: `0`, then `-1 / 2` forever. -/
private noncomputable def xhalf : ℕ → ℝ := fun t => if t = 0 then 0 else -1 / 2

private lemma xhalf_0 : xhalf 0 = 0 := rfl

private lemma xhalf_ne0 : ∀ t, t ≠ 0 → xhalf t = -1 / 2 := fun t ht => by simp [xhalf, ht]

private lemma K1_mem_neghalf : (-1 / 2 : ℝ) ∈ K1 := by
  simp only [K1, Set.mem_Icc]
  constructor <;> norm_num

private lemma psi2_neghalf : psi2 (-1 / 2) = 1 / 8 := by
  have h1 : ((-1 / 2 : ℝ) - 0) = -1 / 2 := by norm_num
  have h2 : ‖(-1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by norm_num)]
    norm_num
  simp only [psi2]
  rw [h1, h2]
  norm_num

private lemma min_half_step : IsMinOn (fun y => (1 / 2 : ℝ) * y + psi2 y) K1 (-1 / 2) := by
  rw [isMinOn_iff]
  intro y _
  show (1 / 2 : ℝ) * (-1 / 2) + psi2 (-1 / 2) ≤ (1 / 2) * y + psi2 y
  have e : psi2 y = ‖y‖ ^ 2 / 2 := by simp only [psi2, sub_zero]
  have hnorm : ‖y‖ ^ 2 = y ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_abs y
  rw [psi2_neghalf, e, hnorm]
  nlinarith [sq_nonneg (y + 1 / 2)]

private lemma runRFTLhalf : IsRFTLRun K1 psi2 (1 / 2) g1 xhalf := by
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [xhalf_0]
    refine ⟨K1_mem0, ?_⟩
    have hfun : (fun y => (1 / 2 : ℝ) * ∑ s ∈ Finset.range 0, g1 s y + psi2 y) = psi2 := by
      funext y
      simp
    rw [hfun]
    exact min_psi2
  · have hx := xhalf_ne0 t ht
    rw [hx]
    refine ⟨K1_mem_neghalf, ?_⟩
    have hfun : (fun y => (1 / 2 : ℝ) * ∑ s ∈ Finset.range t, g1 s y + psi2 y) =
        fun y => (1 / 2 : ℝ) * y + psi2 y := by
      funext y
      rw [sum_g1 t ht y]
    rw [hfun]
    exact min_half_step

/-- The computed step-`1 / 2` iterates. -/
example : xhalf 0 = 0 := rfl

example : xhalf 1 = -1 / 2 := rfl

private lemma runFTRLhalf :
    IsFTRLRun K1 (fun y => psi2 y / (1 / 2)) (fun t y => g1 t y) xhalf :=
  IsRFTLRun.isFTRLRun (by norm_num : (0 : ℝ) < 1 / 2) runRFTLhalf

private lemma cumObj_half_one : cumObj (fun y => psi2 y / (1 / 2)) (fun t y => g1 t y) 1
    = fun z => z + z ^ 2 := by
  have hps : ∀ z, psi2 z / (1 / 2 : ℝ) = z ^ 2 := by
    intro z
    have e : psi2 z = ‖z‖ ^ 2 / 2 := by simp only [psi2, sub_zero]
    have hnorm : ‖z‖ ^ 2 = z ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_abs z
    rw [e, hnorm]
    ring
  funext z
  simp only [cumObj, Finset.sum_range_one, g1_0y, hps]
  ring

/-- The converted run minimizes the explicit round-one objective at `-1 / 2`. -/
example : IsMinOn (fun z => z + z ^ 2) K1 (-1 / 2) := by
  have h1 := (runFTRLhalf 1).2
  have hx : xhalf 1 = -1 / 2 := xhalf_ne0 _ (by norm_num)
  rw [hx, cumObj_half_one] at h1
  exact h1

/-- At `-1` the converted objective is strictly larger than at `-1 / 2`. -/
example : ((-1 / 2 : ℝ) + (-1 / 2) ^ 2) < ((-1 : ℝ) + (-1) ^ 2) := by norm_num

private lemma regretRFTLhalf :
    (∑ t ∈ Finset.range 1, g1 t (xhalf t - (-1 / 2))) = 1 / 2 := by
  have e : ((0 : ℝ) - (-1 / 2)) = 1 / 2 := by norm_num
  rw [Finset.sum_range_one, xhalf_0, e]
  exact g1_0y (1 / 2)

private lemma gap_half : (psi2 (-1 / 2) - psi2 (xhalf 0)) / (1 / 2) = 1 / 4 := by
  rw [psi2_neghalf, xhalf_0, psi2_zero]
  norm_num

private lemma grad_half :
    (1 / 2 : ℝ) / (2 * 1) * ∑ t ∈ Finset.range 1, ‖g1 t‖ ^ 2 = 1 / 4 := by
  rw [Finset.sum_range_one, nrm_g1_0]
  norm_num

/-- The step-`1 / 2` RFTL bound holds with numbers, tightly: `1 / 2 ≤ 1 / 2`. -/
example : (1 / 2 : ℝ) ≤ 1 / 2 := by
  have h := rftl_regret_le one_pos (by norm_num : (0 : ℝ) < 1 / 2) hpsi2
    runRFTLhalf K1_mem_neghalf 1
  simp only [regretRFTLhalf, gap_half, grad_half] at h
  simp only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at h
  exact h

/-! ## FTRL run existence on the fixtures -/

private lemma K1_compact : IsCompact K1 := isCompact_Icc

private lemma K1_nonempty : K1.Nonempty := ⟨0, K1_mem0⟩

private lemma psi2_cont : ContinuousOn psi2 K1 := by
  have h : Continuous psi2 := by
    unfold psi2
    continuity
  exact h.continuousOn

private lemma ell1_cont : ∀ t, ContinuousOn (ell1 t) K1 := by
  intro t
  by_cases ht : t = 0
  · subst ht
    have e0 : ell1 0 = id := rfl
    rw [e0]
    exact continuous_id.continuousOn
  · have hfun : ell1 t = fun _ => 0 := by
      funext y
      exact ell1_van t y ht
    rw [hfun]
    exact continuous_const.continuousOn

/-- An FTRL run exists on the fixtures, starting in the set. -/
example : ∃ x, IsFTRLRun K1 psi2 ell1 x ∧ x 0 ∈ K1 := by
  obtain ⟨x, hx⟩ := exists_isFTRLRun K1_compact K1_nonempty psi2_cont ell1_cont
  exact ⟨x, hx, (hx 0).1⟩

/-! ## Lazy mirror descent equals RFTL on the reals -/

/-- Derivative selection for the mirror descent check: inner product with
the point itself. -/
private noncomputable def Rp3 : ℝ → ℝ →L[ℝ] ℝ := fun y => innerSL ℝ y

/-- Lazy sequence for the mirror descent check: the negated step size
times the cumulative gradient sum. -/
private def y3 : ℕ → ℝ := fun t => -((1:ℝ) * ∑ s ∈ Finset.range t, g3 s)

private lemma innerSL_neg2_apply (w : ℝ) : innerSL ℝ (-2) w = -2 * w := by
  have e : (-2:ℝ) = ((-2):ℝ) • (1:ℝ) := by simp
  nth_rewrite 1 [e]
  rw [map_smul, smul_apply, innerSL_one_apply, smul_eq_mul]

private lemma y3_step (t : ℕ) : y3 (t + 1) = y3 t - g3 t := by
  simp only [y3, Finset.sum_range_succ]
  ring

private lemma hinit3 : Rp3 (y3 0) = 0 := by simp [Rp3, y3]

private lemma hdual3 :
    ∀ t, Rp3 (y3 (t + 1)) = Rp3 (y3 t) - (1:ℝ) • innerSL ℝ (g3 t) := by
  intro t
  rw [y3_step t]
  simp only [Rp3]
  rw [map_sub, one_smul]

private lemma bregman_min3 : IsMinOn (fun z =>
    MathlibExt.Analysis.Convex.MirrorDescent.bregman (fun x => x ^ 2 / 2) Rp3 (y3 1) z)
    K1 (-1) := by
  have hy3 : y3 1 = -2 := by
    simp only [y3, Finset.sum_range_one, hg3_0]
    norm_num
  rw [hy3, isMinOn_iff]
  intro z hz
  obtain ⟨hylo, -⟩ := Set.mem_Icc.mp hz
  simp only [MathlibExt.Analysis.Convex.MirrorDescent.bregman, Rp3, innerSL_neg2_apply]
  nlinarith [sq_nonneg (z + 1), hylo]

/-- The mirror descent equivalence returns the RFTL minimizer condition. -/
example : IsMinOn
    (fun z => (1:ℝ) * ∑ s ∈ Finset.range 1, innerSL ℝ (g3 s) z + z ^ 2 / 2)
    K1 (-1) := by
  have hiff := lazyMD_eq_rftl (K := K1) (R := fun x => x ^ 2 / 2) (R' := Rp3) (y := y3)
    (g := fun s => innerSL ℝ (g3 s)) (η := 1) hinit3 hdual3 0 (-1)
  exact hiff.mp bregman_min3

/-! ## Two gradients in the lazy equivalence -/

/-- Two-round scalar gradients: `2` at round zero, `-1` at round one, zero after. -/
private def g4 : ℕ → ℝ := fun s => if s = 0 then 2 else if s = 1 then -1 else 0

private lemma hg4_0 : g4 0 = 2 := rfl

private lemma hg4_1 : g4 1 = -1 := rfl

/-- Lazy sequence at step `1 / 2`: the negated step size times the cumulative sum. -/
private noncomputable def y4 : ℕ → ℝ := fun t => -((1 / 2 : ℝ) * ∑ s ∈ Finset.range t, g4 s)

private lemma y4_two : y4 2 = -1 / 2 := by
  have e2 : (2 : ℕ) = 1 + 1 := by norm_num
  have hsum : ∑ s ∈ Finset.range 2, g4 s = 1 := by
    rw [e2, Finset.sum_range_succ, Finset.sum_range_one, hg4_0, hg4_1]
    norm_num
  simp only [y4, hsum]
  norm_num

private lemma y4_step (t : ℕ) : y4 (t + 1) = y4 t - (1 / 2 : ℝ) • g4 t := by
  simp only [y4, Finset.sum_range_succ, smul_eq_mul]
  ring

private lemma hinit4 : Rp3 (y4 0) = 0 := by simp [Rp3, y4]

private lemma hdual4 :
    ∀ t, Rp3 (y4 (t + 1)) = Rp3 (y4 t) - (1 / 2 : ℝ) • innerSL ℝ (g4 t) := by
  intro t
  rw [y4_step t]
  simp only [Rp3, map_sub, map_smul]

private lemma innerSL_neghalf_apply (w : ℝ) : innerSL ℝ (-1 / 2) w = (-1 / 2) * w := by
  have e : (-1 / 2 : ℝ) = (-1 / 2 : ℝ) • (1 : ℝ) := by simp
  nth_rewrite 1 [e]
  rw [map_smul, smul_apply, innerSL_one_apply, smul_eq_mul]

private lemma bregman_min4 : IsMinOn (fun z =>
    MathlibExt.Analysis.Convex.MirrorDescent.bregman (fun x => x ^ 2 / 2) Rp3 (y4 2) z)
    K1 (-1 / 2) := by
  rw [y4_two, isMinOn_iff]
  intro z _
  simp only [MathlibExt.Analysis.Convex.MirrorDescent.bregman, Rp3, innerSL_neghalf_apply]
  nlinarith [sq_nonneg (z + 1 / 2)]

private lemma innerSL_two_apply (w : ℝ) : innerSL ℝ 2 w = 2 * w := by
  have e : (2 : ℝ) = (2 : ℝ) • (1 : ℝ) := by simp
  nth_rewrite 1 [e]
  rw [map_smul, smul_apply, innerSL_one_apply, smul_eq_mul]

private lemma innerSL_negone_apply (w : ℝ) : innerSL ℝ (-1) w = (-1) * w := by
  have e : (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) := by simp
  nth_rewrite 1 [e]
  rw [map_smul, smul_apply, innerSL_one_apply, smul_eq_mul]

private lemma rftl_obj_two :
    (fun z => (1 / 2 : ℝ) * ∑ s ∈ Finset.range 2, innerSL ℝ (g4 s) z + z ^ 2 / 2)
      = fun z => z ^ 2 / 2 + z / 2 := by
  funext z
  have e2 : (2 : ℕ) = 1 + 1 := by norm_num
  rw [e2, Finset.sum_range_succ, Finset.sum_range_one, hg4_0, hg4_1,
    innerSL_two_apply, innerSL_negone_apply]
  ring

/-- The equivalence at round index `1` gives the two-loss minimizer `-1 / 2`. -/
example : IsMinOn (fun z => z ^ 2 / 2 + z / 2) K1 (-1 / 2) := by
  have hiff := lazyMD_eq_rftl (K := K1) (R := fun x => x ^ 2 / 2) (R' := Rp3) (y := y4)
    (g := fun s => innerSL ℝ (g4 s)) (η := 1 / 2) hinit4 hdual4 1 (-1 / 2)
  have hmin : IsMinOn
      (fun z => (1 / 2 : ℝ) * ∑ s ∈ Finset.range 2, innerSL ℝ (g4 s) z + z ^ 2 / 2)
      K1 (-1 / 2) :=
    hiff.mp bregman_min4
  rw [rftl_obj_two] at hmin
  exact hmin

/-- At `-1 / 2` the two-loss objective is `-1 / 8`. -/
example : ((-1 / 2 : ℝ) ^ 2 / 2 + (-1 / 2) / 2) = -1 / 8 := by norm_num

/-- That value is strictly below `3 / 8` at `1 / 2`. -/
example : ((-1 / 2 : ℝ) ^ 2 / 2 + (-1 / 2) / 2) < ((1 / 2 : ℝ) ^ 2 / 2 + (1 / 2) / 2) := by
  norm_num

/-- The last loss alone would select `1 / 2`. -/
example : IsMinOn (fun z => z ^ 2 / 2 + (-1) * z / 2) K1 (1 / 2) := by
  rw [isMinOn_iff]
  intro z _
  show (1 / 2 : ℝ) ^ 2 / 2 + (-1) * (1 / 2) / 2 ≤ z ^ 2 / 2 + (-1) * z / 2
  nlinarith [sq_nonneg (z - 1 / 2)]

/-! Closed checks: axioms of the production theorems -/

#print axioms exists_isFTRLRun
#print axioms regret_eq
#print axioms be_the_leader
#print axioms MathlibExt.Analysis.Convex.StrongConvexMinimizer.strongConvexOn_add_convexOn
#print axioms MathlibExt.Analysis.Convex.StrongConvexMinimizer.add_sq_le_of_isMinOn
#print axioms strongConvexOn_cumObj
#print axioms stability
#print axioms regret_le_of_strongConvexOn
#print axioms IsRFTLRun.isFTRLRun
#print axioms rftl_regret_le
#print axioms rftl_regret_le_hazan
#print axioms regret_le_linearized
#print axioms rftl_regret_le_tuned
#print axioms rftl_regret_le_tuned_hazan
#print axioms lazyDual_telescope
#print axioms lazyMD_eq_rftl
#print axioms lazyOGD_regret_le
#print axioms MathlibExt.Analysis.Convex.StrongConvexMinimizer.strongConvexOn_half_sq_dist
#print axioms rftl_eq_lazyProjGD
#print axioms lazyOGD_regret_le_hazan

end Cslib.MachineLearning.FollowTheRegularizedLeader

