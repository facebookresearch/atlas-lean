/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Itinerary
public import MathlibExt.Dynamics.HenonWanderingDomain.Polynomials
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The choice of the itinerary and of the parameters

For a family of polynomials close to the prescribed functions on the cells there are an itinerary
with infinitely many tangencies and values of the sixteen parameters for which the defects at the
critical times are much smaller than the inverse of the expansion over the following segments
(`IsFamily.exists_words`).
-/

@[expose] public section

open Filter Topology Polynomial

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- The defect of the pseudo-orbit with itinerary `ι` at the critical time `n`, for the critical
point `c` with critical value `v`. -/
noncomputable def chainDefect (E E' : ℝ → ℝ) (v c : ℝ) (ι : ℤ → Site) (n : ℤ) : ℝ :=
  v + 10 * ((chainSol E E' ι n).1 - c) ^ 2 + E (chainSol E E' ι n).1 -
    (chainSol E E' ι (n + 1)).1 - jac * (chainSol E E' ι (n - 1)).1

/-- The index of the parameter which moves the critical value of the block with index `k`. -/
def paramIndex (k : ℕ) : Fin 16 := ⟨k % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The defect, for the parameters `t`, of the pseudo-orbit with itinerary `ι` at the critical time
of the block with index `k`. -/
noncomputable def blockDefect (E E' : (Fin 16 → ℝ) → ℝ → ℝ) (N₀ k : ℕ) (t : Fin 16 → ℝ)
    (ι : ℤ → Site) : ℝ :=
  chainDefect (E t) (E' t) (3 + t (paramIndex k)) (critPoint k) ι (critTime N₀ k + 1)

variable {P : (Fin 16 → ℝ) → ℝ[X]} {E E' : (Fin 16 → ℝ) → ℝ → ℝ}

private theorem dist_fst_le {a b : ℝ × ℝ × ℝ} : |a.1 - b.1| ≤ dist a b := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_left _ _

-- The defect without the parameter depends little on the parameters and on the itinerary far away.
private theorem defect_sub_le (h : IsFamily P E E') {t t' : Fin 16 → ℝ} (ht : ∀ i, |t i| ≤ 1)
    (ht' : ∀ i, |t' i| ≤ 1) {ι ι' : ℤ → Site} (hι : ∀ n, (ι n).Bounded)
    (hι' : ∀ n, (ι' n).Bounded) (N₀ k d : ℕ)
    (hd : ∀ n : ℤ, critTime N₀ k + 1 - d - 1 ≤ n → n ≤ critTime N₀ k + 1 + d → ι n = ι' n) :
    |(blockDefect E E' N₀ k t ι - t (paramIndex k)) -
      (blockDefect E E' N₀ k t' ι' - t' (paramIndex k))| ≤
      400 * (20 * (1 / 8 : ℝ) ^ d + 3 * (tiny * ‖t - t'‖)) := by
  have hE := h.pert t ht
  have hE' := h.pert t' ht'
  set n₀ : ℤ := critTime N₀ k + 1 with hn₀
  set M := 20 * (1 / 8 : ℝ) ^ d + 3 * (tiny * ‖t - t'‖) with hM
  have hη : 0 ≤ tiny * ‖t - t'‖ := mul_nonneg tiny_pos.le (norm_nonneg _)
  have hp : (0 : ℝ) ≤ 20 * (1 / 8 : ℝ) ^ d := by positivity
  have key : ∀ m : ℤ, n₀ - 1 ≤ m → m ≤ n₀ + 1 →
      |(chainSol (E t) (E' t) ι m).1 - (chainSol (E t') (E' t') ι' m).1| ≤ M := by
    intro m hm hm'
    refine dist_fst_le.trans ((dist_chainSol_le hE hE' hι hι' (d := d) ?_
      (h.lipschitz t t') (h.lipschitz_deriv t t')).trans (by linarith))
    intro n hn
    rw [abs_lt] at hn
    exact ⟨hd n (by omega) (by omega), hd (n - 1) (by omega) (by omega)⟩
  have h0 := key n₀ (by omega) (by omega)
  have h1 := key (n₀ + 1) (by omega) le_rfl
  have h2 := key (n₀ - 1) le_rfl (by omega)
  have b0 := abs_le.mp ((isChain_chainSol hE hι).pos_le n₀)
  have b0' := abs_le.mp ((isChain_chainSol hE' hι').pos_le n₀)
  have hc := critPoint_mem k
  rw [blockDefect, blockDefect, chainDefect, chainDefect, ← hn₀]
  generalize (chainSol (E t) (E' t) ι n₀).1 = z at *
  generalize (chainSol (E t') (E' t') ι' n₀).1 = z' at *
  generalize (chainSol (E t) (E' t) ι (n₀ + 1)).1 = y at *
  generalize (chainSol (E t') (E' t') ι' (n₀ + 1)).1 = y' at *
  generalize (chainSol (E t) (E' t) ι (n₀ - 1)).1 = x at *
  generalize (chainSol (E t') (E' t') ι' (n₀ - 1)).1 = x' at *
  have e1 : 3 + t (paramIndex k) + 10 * (z - critPoint k) ^ 2 + E t z - y - jac * x -
        t (paramIndex k) -
      (3 + t' (paramIndex k) + 10 * (z' - critPoint k) ^ 2 + E t' z' - y' - jac * x' -
        t' (paramIndex k)) =
      10 * (z + z' - 2 * critPoint k) * (z - z') + ((E t z - E t z') + (E t z' - E t' z')) -
        ((y - y') + jac * (x - x')) := by ring
  rw [e1]
  have k1 : |10 * (z + z' - 2 * critPoint k) * (z - z')| ≤ 320 * M := by
    rw [abs_mul]
    refine mul_le_mul ?_ h0 (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b0'.1, b0'.2, hc.1, hc.2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
  have k2 : |E t z - E t z'| ≤ M := by
    refine (hE.abs_sub_le z' z).trans ?_
    calc tiny * |z - z'| ≤ 1 * M := by
          have : tiny ≤ 1 := by norm_num [tiny]
          exact mul_le_mul this h0 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have k3 : |E t z' - E t' z'| ≤ M := (h.lipschitz t t' z').trans (by linarith)
  have k4 : |jac * (x - x')| ≤ M := by
    rw [abs_mul, abs_of_pos jac_pos]
    calc jac * |x - x'| ≤ 1 * M := by
          have : jac ≤ 1 := by norm_num [jac]
          exact mul_le_mul this h2 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have k5 := abs_sub (10 * (z + z' - 2 * critPoint k) * (z - z') +
    ((E t z - E t z') + (E t z' - E t' z'))) ((y - y') + jac * (x - x'))
  have k6 := abs_add_le (10 * (z + z' - 2 * critPoint k) * (z - z'))
    ((E t z - E t z') + (E t z' - E t' z'))
  have k7 := abs_add_le (E t z - E t z') (E t z' - E t' z')
  have k8 := abs_add_le (y - y') (jac * (x - x'))
  linarith

-- The defect without the parameter is a contraction of the parameters.
private theorem defect_lipschitz (h : IsFamily P E E') {t t' : Fin 16 → ℝ} (ht : ∀ i, |t i| ≤ 1)
    (ht' : ∀ i, |t' i| ≤ 1) {ι : ℤ → Site} (hι : ∀ n, (ι n).Bounded) (N₀ k : ℕ) :
    |(blockDefect E E' N₀ k t ι - t (paramIndex k)) -
      (blockDefect E E' N₀ k t' ι - t' (paramIndex k))| ≤ 1 / 2 * ‖t - t'‖ := by
  have h1 : ∀ d : ℕ, |(blockDefect E E' N₀ k t ι - t (paramIndex k)) -
      (blockDefect E E' N₀ k t' ι - t' (paramIndex k))| ≤
      1200 * (tiny * ‖t - t'‖) + 8000 * (1 / 8 : ℝ) ^ d := by
    intro d
    refine (defect_sub_le h ht ht' hι hι N₀ k d fun _ _ _ => rfl).trans (le_of_eq ?_)
    ring
  refine (le_of_forall_le_add_geom (by norm_num) (by norm_num) h1).trans ?_
  have h2 : 1200 * tiny ≤ 1 / 2 := by norm_num [tiny]
  calc 1200 * (tiny * ‖t - t'‖) = 1200 * tiny * ‖t - t'‖ := by ring
    _ ≤ _ := by gcongr

-- Simultaneous solution of almost decoupled equations.
private theorem solve_defects {g : Fin 16 → (Fin 16 → ℝ) → ℝ} {t : Fin 16 → ℝ} {a : ℝ}
    (A : Fin 16 → Prop) (hlip : ∀ i, A i → ∀ s ∈ Metric.closedBall t (2 * a),
      ∀ s' ∈ Metric.closedBall t (2 * a), |(g i s - s i) - (g i s' - s' i)| ≤ 1 / 2 * ‖s - s'‖)
    (h0 : 0 ≤ a) (ha : ∀ i, A i → |g i t| ≤ a) :
    ∃ t' ∈ Metric.closedBall t (2 * a), (∀ i, A i → g i t' = 0) := by
  classical
  let Θ : (Fin 16 → ℝ) → Fin 16 → ℝ := fun s i => if A i then s i - g i s else t i
  have hΘ : ∀ s ∈ Metric.closedBall t (2 * a), ∀ s' ∈ Metric.closedBall t (2 * a),
      ‖Θ s - Θ s'‖ ≤ 1 / 2 * ‖s - s'‖ := by
    intro s hs s' hs'
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    by_cases hi : A i
    · simp only [Θ, Pi.sub_apply, hi, ite_true, Real.norm_eq_abs]
      have e1 : s i - g i s - (s' i - g i s') = -((g i s - s i) - (g i s' - s' i)) := by ring
      rw [e1, abs_neg]
      exact hlip i hi s hs s' hs'
    · simp only [Θ, Pi.sub_apply, hi, ite_false, sub_self, norm_zero]
      positivity
  have ht : t ∈ Metric.closedBall t (2 * a) := Metric.mem_closedBall_self (by linarith)
  have hΘt : ‖Θ t - t‖ ≤ a := by
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    by_cases hi : A i
    · simp only [Θ, Pi.sub_apply, hi, ite_true, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg]
      exact ha i hi
    · simp only [Θ, Pi.sub_apply, hi, ite_false, sub_self, norm_zero]
      exact h0
  have hmaps : Set.MapsTo Θ (Metric.closedBall t (2 * a)) (Metric.closedBall t (2 * a)) := by
    intro s hs
    rw [mem_closedBall_iff_norm]
    have h1 := hΘ s hs t ht
    have h2 : ‖s - t‖ ≤ 2 * a := by rwa [mem_closedBall_iff_norm] at hs
    calc ‖Θ s - t‖ = ‖(Θ s - Θ t) + (Θ t - t)‖ := by rw [sub_add_sub_cancel]
      _ ≤ 1 / 2 * ‖s - t‖ + a := (norm_add_le _ _).trans (add_le_add h1 hΘt)
      _ ≤ 2 * a := by linarith
  have hcon : ContractingWith (1 / 2) (hmaps.restrict Θ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun s s' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := hΘ s s.2 s' s'.2
    simpa using this
  obtain ⟨t', ht', hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    ht (edist_ne_top _ _)
  refine ⟨t', ht', fun i hi => ?_⟩
  have := congrFun hfix i
  simp only [Θ, hi, ite_true] at this
  linarith

private theorem IsChain.shift {E E' : ℝ → ℝ} {ι : ℤ → Site} {z s r : ℤ → ℝ}
    (h : IsChain E E' ι z s r) (n₀ : ℤ) : IsChain E E' (fun n => ι (n₀ + n))
      (fun n => z (n₀ + n)) (fun n => s (n₀ + n)) (fun n => r (n₀ + n)) where
  pos_reg := fun n β hn => by
    rw [← add_assoc, ← add_sub_assoc]; exact h.pos_reg _ _ hn
  pos_crit := fun n p hn => by
    rw [← add_assoc]; exact h.pos_crit _ _ hn
  stable_reg := fun n β hn => by
    rw [← add_assoc]; exact h.stable_reg _ _ hn
  stable_crit := fun n p hn => h.stable_crit _ _ hn
  unstable_reg := fun n β hn => by
    rw [← add_assoc]; exact h.unstable_reg _ _ hn
  unstable_crit := fun n p hn => by
    rw [← add_assoc]; exact h.unstable_crit _ _ hn
  pos_le := fun n => h.pos_le _
  stable_le := fun n => h.stable_le _
  unstable_le := fun n => h.unstable_le _

-- The size of the change of the parameters after the choice of the block `K`.
private noncomputable def stepSize (N₀ K : ℕ) : ℝ := 70000 * (1 / 8 : ℝ) ^ wordLen N₀ K

private theorem stepSize_pos (N₀ K : ℕ) : 0 < stepSize N₀ K := by
  rw [stepSize]; positivity

private theorem stepSize_succ {N₀ : ℕ} (hN : 1000 ≤ N₀) (K : ℕ) :
    stepSize N₀ (K + 1) ≤ stepSize N₀ K / 8 := by
  have h1 := wordLen_lt_succ hN K
  have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) h1
  rw [pow_succ] at h2
  rw [stepSize, stepSize]
  linarith

private theorem stepSize_add_le {N₀ : ℕ} (hN : 1000 ≤ N₀) (K j : ℕ) :
    stepSize N₀ (K + j) ≤ stepSize N₀ K * (1 / 8 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := stepSize_succ hN (K + j)
    rw [← add_assoc, pow_succ]
    linarith

private theorem stepSize_le_pow {N₀ : ℕ} (hN : 1000 ≤ N₀) (K : ℕ) :
    stepSize N₀ K ≤ stepSize N₀ 0 * (1 / 8 : ℝ) ^ K := by
  simpa using stepSize_add_le hN 0 K

-- The state after the choice of the first `K` blocks.
private structure IsStage (E E' : (Fin 16 → ℝ) → ℝ → ℝ) (N₀ K : ℕ) (X : ℕ → ℕ → Bool)
    (Y : ℕ → ℕ → ℕ) (t : Fin 16 → ℝ) : Prop where
  digits : ∀ k i, Y k i ≤ 99
  size : ‖t‖ ≤ 16 / 7 * (stepSize N₀ 0 * (1 - (1 / 8 : ℝ) ^ K))
  exact : ∀ k < K, K ≤ k + 16 → blockDefect E E' N₀ k t (itin N₀ X Y K) = 0

private theorem stepSize_zero_le {N₀ : ℕ} (hN : 1000 ≤ N₀) : 16 / 7 * stepSize N₀ 0 ≤ 1 / 100 := by
  have h1 : 100 ≤ wordLen N₀ 0 := by
    change 100 ≤ N₀ / 10
    omega
  have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) h1
  have h3 : (70000 : ℝ) * (1 / 8 : ℝ) ^ 100 ≤ 1 / 1000 := by norm_num
  rw [stepSize]
  linarith

private theorem IsStage.norm_le {N₀ K : ℕ} (hN : 1000 ≤ N₀) {X : ℕ → ℕ → Bool} {Y : ℕ → ℕ → ℕ}
    {t : Fin 16 → ℝ} (h : IsStage E E' N₀ K X Y t) : ‖t‖ ≤ 1 / 100 := by
  have h1 := h.size
  have h2 := stepSize_zero_le hN
  have h3 := stepSize_pos N₀ 0
  have h4 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ K := by positivity
  nlinarith

private theorem abs_le_of_norm {t : Fin 16 → ℝ} {a : ℝ} (h : ‖t‖ ≤ a) (i : Fin 16) : |t i| ≤ a :=
  (norm_le_pi_norm t i).trans h

private theorem lt_critTime {N₀ : ℕ} (hN : 1000 ≤ N₀) {k K : ℕ} (hk : k < K) :
    (critTime N₀ k : ℤ) + 1 + wordLen N₀ K < blockStart N₀ K := by
  obtain ⟨j, rfl⟩ : ∃ j, K = k + 1 + j := ⟨K - (k + 1), by omega⟩
  induction j with
  | zero =>
    have h1 := le_segLen N₀ k
    rw [add_zero, blockStart_succ, wordLen, segLen_succ]
    omega
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := le_segLen N₀ (k + 1 + j)
    rw [← add_assoc, blockStart_succ, wordLen, segLen_succ]
    rw [blockStart, wordLen] at h1
    omega

-- The choice of one more block.
private theorem IsStage.exists_succ (h : IsFamily P E E') {N₀ K : ℕ} (hN : 1000 ≤ N₀)
    {X : ℕ → ℕ → Bool} {Y : ℕ → ℕ → ℕ} {t : Fin 16 → ℝ} (H : IsStage E E' N₀ K X Y t) :
    ∃ χ ω t', IsStage E E' N₀ (K + 1) (Function.update X K χ) (Function.update Y K ω) t' ∧
      ‖t' - t‖ ≤ 2 * stepSize N₀ K := by
  have htn := H.norm_le hN
  have ht1 : ∀ i, |t i| ≤ 1 := fun i => (abs_le_of_norm htn i).trans (by norm_num)
  have hE := h.pert t ht1
  have hc := critPoint_mem K
  have hc' : critPoint K ∈ Set.Icc (51 / 10 : ℝ) (64 / 10) :=
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- the words of the new block
  obtain ⟨χ, m, ω, l, hlink, hm, hl⟩ := Linked.exists_long hE (v := 3 + t (paramIndex K))
    (c := critPoint K) (by
      rw [add_sub_cancel_left]
      exact (abs_le_of_norm htn _).trans (by norm_num))
    ⟨by linarith [hc.1], by linarith [hc.2]⟩ (wordLen N₀ K)
  have hYu : ∀ k i, Function.update Y K ω k i ≤ 99 := by
    intro k i
    rcases eq_or_ne k K with rfl | hk
    · rw [Function.update_self]; exact hlink.digits i
    · rw [Function.update_of_ne hk]; exact H.digits k i
  set ι := itin N₀ (Function.update X K χ) (Function.update Y K ω) (K + 1) with hι
  have hιb : ∀ n, (ι n).Bounded := itin_bounded hYu (K + 1)
  have hιo : ∀ n < blockStart N₀ K, ι n = itin N₀ X Y K n := by
    intro n hn
    rw [hι, itin_of_lt hn]
    exact congrFun (itin_congr (fun k hk => Function.update_of_ne hk.ne _ _)
      (fun k hk => Function.update_of_ne hk.ne _ _)) n
  have hpw : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ wordLen N₀ K := by positivity
  have hstep := stepSize_pos N₀ K
  -- the defects at the old parameters
  have hold : ∀ k ≤ K, K + 1 ≤ k + 16 → |blockDefect E E' N₀ k t ι| ≤ stepSize N₀ K := by
    intro k hk hk'
    rcases hk.lt_or_eq with hk | rfl
    · have h1 := defect_sub_le h ht1 ht1 hιb (itin_bounded H.digits K) N₀ k (wordLen N₀ K) (by
        intro n _ hn
        exact hιo n (lt_of_le_of_lt hn (lt_critTime hN hk)))
      rw [H.exact k hk (by omega)] at h1
      simp only [sub_self, norm_zero, mul_zero, add_zero, zero_sub, sub_neg_eq_add,
        sub_add_cancel] at h1
      refine h1.trans ?_
      rw [stepSize]
      linarith
    · -- the new block
      set n₀ : ℤ := critTime N₀ k + 1 with hn₀
      let ι₂ : ℤ → Site := fun n => block (critPoint k) χ ω (wordLen N₀ k) (n - n₀)
      have hι₂ : ∀ n, (ι₂ n).Bounded := fun n => block_bounded hc' hlink.digits _
      have h1 := (isChain_chainSol hE hι₂).shift n₀
      have e1 : (fun n => ι₂ (n₀ + n)) = block (critPoint k) χ ω (wordLen N₀ k) := by
        funext n
        simp only [ι₂, add_sub_cancel_left]
      rw [e1] at h1
      have h2 := abs_block_defect_le hE hlink hc' hm hl h1
      rw [add_zero, ← sub_eq_add_neg] at h2
      have h3 : |blockDefect E E' N₀ k t ι₂| ≤ 21 * (1 / 8 : ℝ) ^ wordLen N₀ k := h2
      have hw : 1 ≤ wordLen N₀ k := by
        have := le_segLen N₀ k
        rw [wordLen]
        omega
      have h4 := defect_sub_le h ht1 ht1 hιb hι₂ N₀ k (wordLen N₀ k - 1) (by
        intro n hn _
        have hd : -(wordLen N₀ k : ℤ) ≤ n - n₀ := by omega
        have h5 := itin_last (X := Function.update X k χ) (Y := Function.update Y k ω) hd
        rw [← hn₀, add_sub_cancel, Function.update_self, Function.update_self] at h5
        exact h5)
      have e2 : (1 / 8 : ℝ) ^ (wordLen N₀ k - 1) = 8 * (1 / 8 : ℝ) ^ wordLen N₀ k := by
        obtain ⟨j, hj⟩ : ∃ j, wordLen N₀ k = j + 1 := ⟨wordLen N₀ k - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, pow_succ]
        ring
      simp only [sub_self, norm_zero, mul_zero, add_zero, sub_sub_sub_cancel_right, e2] at h4
      have h5 := abs_le.mp h3
      have h6 := abs_le.mp h4
      rw [stepSize, abs_le]
      constructor <;> linarith
  -- the new parameters
  have hball : ∀ s ∈ Metric.closedBall t (2 * stepSize N₀ K), ∀ i, |s i| ≤ 1 := by
    intro s hs i
    rw [mem_closedBall_iff_norm] at hs
    have h1 : stepSize N₀ K ≤ stepSize N₀ 0 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
        (wordLen_mono N₀ (Nat.zero_le K))
      rw [stepSize, stepSize]
      gcongr
    have h2 := stepSize_zero_le hN
    have h3 : ‖s‖ ≤ ‖s - t‖ + ‖t‖ := by
      simpa using norm_add_le (s - t) t
    exact abs_le_of_norm (by linarith) i
  -- the last critical time whose parameter is `i`
  let κ : Fin 16 → ℕ := fun i => K - (K % 16 + 16 - i) % 16
  have hκ : ∀ i : Fin 16, (K % 16 + 16 - i) % 16 ≤ K → paramIndex (κ i) = i := by
    intro i hi
    rw [paramIndex, Fin.ext_iff]
    have := i.isLt
    simp only [κ]
    omega
  have hκ' : ∀ k ≤ K, K + 1 ≤ k + 16 → κ (paramIndex k) = k ∧
      (K % 16 + 16 - (paramIndex k : ℕ)) % 16 ≤ K := by
    intro k hk hk'
    simp only [κ, paramIndex]
    omega
  obtain ⟨t', ht', hsol⟩ := solve_defects (g := fun i s => blockDefect E E' N₀ (κ i) s ι) (t := t)
    (a := stepSize N₀ K) (fun i => (K % 16 + 16 - i) % 16 ≤ K ∧ paramIndex (κ i) = i) (by
      rintro i ⟨-, hi⟩ s hs s' hs'
      have := defect_lipschitz h (hball s hs) (hball s' hs') hιb N₀ (κ i)
      rwa [hi] at this) hstep.le (by
      rintro i ⟨hi, -⟩
      refine hold _ (Nat.sub_le _ _) ?_
      have := Nat.mod_lt (K % 16 + 16 - i) (by norm_num : 0 < 16)
      simp only [κ]
      omega)
  refine ⟨χ, ω, t', ⟨hYu, ?_, ?_⟩, by rwa [mem_closedBall_iff_norm] at ht'⟩
  · have h1 := H.size
    have h2 := stepSize_le_pow hN K
    rw [mem_closedBall_iff_norm] at ht'
    have h3 : ‖t'‖ ≤ ‖t' - t‖ + ‖t‖ := by simpa using norm_add_le (t' - t) t
    have h4 : (1 / 8 : ℝ) ^ (K + 1) = (1 / 8 : ℝ) ^ K / 8 := by ring
    rw [h4]
    linarith
  · intro k hk hk'
    obtain ⟨h1, h2⟩ := hκ' k (by omega) (by omega)
    have := hsol (paramIndex k) ⟨h2, by rw [h1]⟩
    simpa only [h1] using this

private theorem segLen_growth (N₀ k : ℕ) : 656 * segLen N₀ k ≤ segLen N₀ (k + 16) := by
  have h : ∀ j, 3 ^ j * segLen N₀ k ≤ 2 ^ j * segLen N₀ (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : 3 * segLen N₀ (k + j) ≤ 2 * segLen N₀ (k + (j + 1)) := by
        rw [← add_assoc, segLen_succ]
        omega
      calc 3 ^ (j + 1) * segLen N₀ k = 3 * (3 ^ j * segLen N₀ k) := by ring
        _ ≤ 3 * (2 ^ j * segLen N₀ (k + j)) := by gcongr
        _ = 2 ^ j * (3 * segLen N₀ (k + j)) := by ring
        _ ≤ 2 ^ j * (2 * segLen N₀ (k + (j + 1))) := by gcongr
        _ = _ := by ring
  have h1 := h 16
  norm_num at h1
  omega

-- The final defects are much smaller than the inverse of the expansion over a segment.
private theorem final_bound {N₀ : ℕ} (hN : 1000 ≤ N₀) (k : ℕ) :
    5 * stepSize N₀ (k + 16) ≤ (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by
  have h1 := segLen_growth N₀ k
  have h2 := le_segLen N₀ k
  have h3 : 48 * segLen N₀ k + 2 * (8 * segLen N₀ k) ≤ wordLen N₀ (k + 16) := by
    rw [wordLen]
    omega
  have h4 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) h3
  rw [pow_add, pow_mul (1 / 8 : ℝ) 2] at h4
  have h5 : ((1 / 8 : ℝ) ^ 2) ^ (8 * segLen N₀ k) ≤ (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by
    gcongr
    norm_num
  have h6 : (1 / 8 : ℝ) ^ (48 * segLen N₀ k) ≤ (1 / 8 : ℝ) ^ 100 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h7 : (5 * 70000 : ℝ) * (1 / 8 : ℝ) ^ 100 ≤ 1 := by norm_num
  have h8 : (0 : ℝ) ≤ (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by positivity
  have h9 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (48 * segLen N₀ k) := by positivity
  rw [stepSize]
  calc 5 * (70000 * (1 / 8 : ℝ) ^ wordLen N₀ (k + 16))
      ≤ 5 * (70000 * ((1 / 8 : ℝ) ^ (48 * segLen N₀ k) *
          (1 / 22 : ℝ) ^ (8 * segLen N₀ k))) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = ((5 * 70000 : ℝ) * (1 / 8 : ℝ) ^ (48 * segLen N₀ k)) *
          (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by ring
    _ ≤ 1 * (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by
        gcongr
        exact le_trans (by gcongr) h7
    _ = _ := one_mul _

/-- The choice of the itinerary and of the parameters. For a family of polynomials satisfying
`IsFamily` and for `N₀ ≥ 1000` there are digits at most `99`, letters, and parameters at most `1` in
absolute value such that, for the itinerary with infinitely many tangencies given by these words,
the defect at the critical time with index `k` is at most `(1 / 22) ^ (8 * segLen N₀ k)` in absolute
value for every `k`. -/
theorem IsFamily.exists_words (h : IsFamily P E E') {N₀ : ℕ} (hN : 1000 ≤ N₀) :
    ∃ X Y t, (∀ k i, Y k i ≤ 99) ∧ (∀ i, |t i| ≤ 1) ∧
      ∀ k, |blockDefect E E' N₀ k t (itinLim N₀ X Y)| ≤ (1 / 22 : ℝ) ^ (8 * segLen N₀ k) := by
  classical
  let S := (ℕ → ℕ → Bool) × (ℕ → ℕ → ℕ) × (Fin 16 → ℝ)
  let Stage : ℕ → Type := fun K => {x : S // IsStage E E' N₀ K x.1 x.2.1 x.2.2}
  let init : Stage 0 := ⟨(fun _ _ => false, fun _ _ => 0, 0), fun _ _ => Nat.zero_le _, by simp,
    fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have step : ∀ K (x : Stage K), ∃ y : Stage (K + 1), (∀ k ≠ K, y.1.1 k = x.1.1 k ∧
      y.1.2.1 k = x.1.2.1 k) ∧ ‖y.1.2.2 - x.1.2.2‖ ≤ 2 * stepSize N₀ K := by
    rintro K ⟨⟨X, Y, t⟩, hx⟩
    obtain ⟨χ, ω, t', h1, h2⟩ := IsStage.exists_succ h hN hx
    exact ⟨⟨(Function.update X K χ, Function.update Y K ω, t'), h1⟩,
      fun k hk => ⟨Function.update_of_ne hk _ _, Function.update_of_ne hk _ _⟩, h2⟩
  choose f hf hf' using step
  let seq : ∀ K, Stage K := fun K => Nat.rec init (fun K x => f K x) K
  have hseq : ∀ K, seq (K + 1) = f K (seq K) := fun _ => rfl
  let X : ℕ → ℕ → Bool := fun k => (seq (k + 1)).1.1 k
  let Y : ℕ → ℕ → ℕ := fun k => (seq (k + 1)).1.2.1 k
  let t : ℕ → Fin 16 → ℝ := fun K => (seq K).1.2.2
  have hstage : ∀ K, IsStage E E' N₀ K (seq K).1.1 (seq K).1.2.1 (t K) := fun K => (seq K).2
  have hagree : ∀ k K, k + 1 ≤ K → (seq K).1.1 k = X k ∧ (seq K).1.2.1 k = Y k := by
    intro k K hk
    induction K, hk using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ K hK ih =>
      have := hf K (seq K) k (by omega)
      rw [hseq, this.1, this.2]
      exact ih
  have hstep : ∀ K, ‖t (K + 1) - t K‖ ≤ 2 * stepSize N₀ K := fun K => hf' K (seq K)
  -- convergence of the parameters
  have hadd : ∀ K j, ‖t (K + j) - t K‖ ≤ 16 / 7 * (stepSize N₀ K * (1 - (1 / 8 : ℝ) ^ j)) := by
    intro K j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep (K + j)
      have h2 := stepSize_add_le hN K j
      have h3 : ‖t (K + (j + 1)) - t K‖ ≤ ‖t (K + j + 1) - t (K + j)‖ + ‖t (K + j) - t K‖ := by
        rw [← add_assoc]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h4 : (1 / 8 : ℝ) ^ (j + 1) = (1 / 8 : ℝ) ^ j / 8 := by ring
      rw [h4]
      linarith
  have hcau : CauchySeq t := by
    refine cauchySeq_of_le_geometric (1 / 8) (2 * stepSize N₀ 0) (by norm_num) fun K => ?_
    rw [dist_comm, dist_eq_norm]
    have := stepSize_le_pow hN K
    linarith [hstep K]
  obtain ⟨tl, htl⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim : ∀ K, ‖tl - t K‖ ≤ 16 / 7 * stepSize N₀ K := by
    intro K
    have h1 : Tendsto (fun j => ‖t (K + j) - t K‖) atTop (𝓝 ‖tl - t K‖) := by
      have h2 : Tendsto (fun j => t (K + j)) atTop (𝓝 tl) := by
        have := (tendsto_add_atTop_iff_nat K).mpr htl
        simpa only [add_comm] using this
      exact (h2.sub_const _).norm
    refine le_of_tendsto' h1 fun j => (hadd K j).trans ?_
    have h3 := stepSize_pos N₀ K
    have h4 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ j := by positivity
    nlinarith
  have htl1 : ∀ i, |tl i| ≤ 1 := by
    have h1 := hlim 0
    have h2 := stepSize_zero_le hN
    have h3 := (hstage 0).norm_le hN
    have h4 : ‖tl‖ ≤ ‖tl - t 0‖ + ‖t 0‖ := by simpa using norm_add_le (tl - t 0) (t 0)
    exact abs_le_of_norm (by linarith)
  have hY : ∀ k i, Y k i ≤ 99 := fun k i => (hstage (k + 1)).digits k i
  refine ⟨X, Y, tl, hY, htl1, fun k => ?_⟩
  -- the defect vanishes at the stage `k + 16`
  set K := k + 16 with hK
  have hex := (hstage K).exact k (by omega) (by omega)
  have hitin : itin N₀ (seq K).1.1 (seq K).1.2.1 K = itin N₀ X Y K :=
    itin_congr (fun j hj => (hagree j K hj).1) (fun j hj => (hagree j K hj).2)
  rw [hitin] at hex
  have hKn := (hstage K).norm_le hN
  have h1 := defect_sub_le h htl1 (fun i => (abs_le_of_norm hKn i).trans (by norm_num))
    (itinLim_bounded (N₀ := N₀) (X := X) hY) (itin_bounded (N₀ := N₀) (X := X) hY K) N₀ k
    (wordLen N₀ K) (by
      intro n _ hn
      exact itinLim_eq hN (lt_of_le_of_lt hn (lt_critTime hN (by omega))))
  rw [hex] at h1
  have h2 := hlim K
  have h3 : |tl (paramIndex k) - t K (paramIndex k)| ≤ ‖tl - t K‖ :=
    norm_le_pi_norm (tl - t K) (paramIndex k)
  have h4 := final_bound hN k
  rw [← hK] at h4
  have h5 : 400 * (3 * (tiny * ‖tl - t K‖)) ≤ 1 / 100 * ‖tl - t K‖ := by
    have h6 : 1200 * tiny ≤ 1 / 100 := by norm_num [tiny]
    have h7 := norm_nonneg (tl - t K)
    nlinarith
  have h8 : 400 * (20 * (1 / 8 : ℝ) ^ wordLen N₀ K) ≤ stepSize N₀ K / 8 := by
    rw [stepSize]
    have : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ wordLen N₀ K := by positivity
    linarith
  have h9 := abs_le.mp h1
  have h10 := abs_le.mp h3
  have h11 := stepSize_pos N₀ K
  rw [abs_le]
  constructor <;> linarith

end MathlibExt.Dynamics.HenonWanderingDomain
