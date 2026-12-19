/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.HybridObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual hybrid objective in one ordered DIMINISH pass

Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763, Algorithm 2 and Lemma 20. The
ordered updates are those of `innerCurveEq`, including zero shares and retirement.
The proof connects the checked (E1) inequality at each index to the actual P1 integral.
It does not identify that integral with a mechanism-level optimum or prove termination.
-/

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw
open OddsCurve (odds)

private theorem updated_curve_data_positive_support {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub lam γ : ℝ}
    {k : ℕ} (hr : ConcaveOn ℝ (Icc 0 1) (rr k))
    (hc : ContinuousOn (rr k) (Icc 0 1)) (hr0 : rr k 0 = 0)
    (hv1 : 1 < vv k) (hvub : vv k ≤ ub) (hlam : 0 < lam)
    (hF : 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam)
    (hrev : 0 < d k → ∀ p ∈ Ioo (vv k) ub, p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ)
    (hcap : 0 < d k → ub ≤ γ)
    (hsel : 0 < d k → ∀ q < ub, d k ≤ buyerPotC (rr k) (vv k) q) :
    let r := innerCurveEq rr vv d ub k
    ConcaveOn ℝ (Icc 0 1) r ∧ ContinuousOn r (Icc 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ) := by
  dsimp only
  by_cases hd : 0 < d k
  · rcases lt_or_eq_of_le hvub with hlt | heq
    · have hltPot := share_lt_pot hr hc hr0 hv1 hlt hlam (hF hd) hlin (hrev hd) hd (hsel hd)
      obtain ⟨-, hdenom, hpot, -⟩ :=
        share_consequences hr hc hr0 hv1 hlt hlam (hF hd) hlin (hrev hd) hd (hsel hd)
      obtain ⟨ha, hb, -, -, -, -, -, -, hγ⟩ :=
        diminishBuyer_data hr hc hr0 hv1 hlt (hcap hd) hlam hd.le hdenom
          (hF hd) hlin (hrev hd) hpot hC1
      rw [innerCurveEq_of_lt hd hltPot]
      exact ⟨ha, hb, hγ⟩
    · by_cases hfull : buyerPot (rr k) (vv k) ≤ d k
      · rw [innerCurveEq_of_ge hd hfull]
        refine ⟨concaveOn_const 0 (convex_Icc 0 1), continuousOn_const, fun u _ => ?_⟩
        have hγ : 0 ≤ γ := by linarith [hcap hd, hvub, hv1]
        have hs : rightSlope (fun _ : ℝ => (0 : ℝ)) u = 0 := by
          exact ((hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt (s := Ioi u)).derivWithin
            (uniqueDiffWithinAt_Ioi u)
        rw [hs]
        exact hγ
      · have hlin' : ∀ p ∈ Ioc 0 ub, odds (rr k) p = p / lam := by rw [← heq]; exact hlin
        have hpot := buyerPot_eq_log_of_odds hr hc hr0.ge
          (show 0 < vv k by linarith) hlam (hlin (vv k) ⟨by linarith, le_rfl⟩)
        have hdlt : d k < Real.log (1 + lam) := by rw [← hpot]; exact lt_of_not_ge hfull
        obtain ⟨ha, hb, -, -, -, -, -, -, -, -, -, -, -, hγ⟩ :=
          JQTopAtom.diminishTop_data hr hc hr0 (heq ▸ hv1) (hcap hd) hlam hd.le
            (hl_of_lt_log hlam hdlt) hlin'
        rw [innerCurveEq_of_lt hd (lt_of_not_ge hfull)]
        exact ⟨ha, hb, hγ⟩
  · rw [innerCurveEq_of_nonpos (not_lt.mp hd)]
    exact ⟨hr, hc, htop⟩

/-- If `d k = 0`, `1 < γ k`, `1 < γ (k + 1)` and `R (γ (k + 1)) = R (γ k) + d k`, then
`hybridP1Objective (Finset.range n) (hybridCurveEq rr vv d ub k) (γ k) = hybridP1Objective
(Finset.range n) (hybridCurveEq rr vv d ub (k + 1)) (γ (k + 1))`. -/
theorem orderedHybridObjective_zeroShare {n k : ℕ} (rr : ℕ → ℝ → ℝ)
    (vv d γ : ℕ → ℝ) (ub : ℝ) (hzero : d k = 0)
    (hγ : 1 < γ k) (hγ' : 1 < γ (k + 1)) (hR : R (γ (k + 1)) = R (γ k) + d k) :
    hybridP1Objective (Finset.range n) (hybridCurveEq rr vv d ub k) (γ k) =
      hybridP1Objective (Finset.range n) (hybridCurveEq rr vv d ub (k + 1)) (γ (k + 1)) := by
  have hEq := gamma_eq_of_zero hγ hγ' (by rwa [hzero] at hR)
  have he : hybridCurveEq rr vv d ub (k + 1) = hybridCurveEq rr vv d ub k := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [hybridCurveEq, innerCurveEq_of_nonpos hzero.le]
    · have hlt : i < k + 1 ↔ i < k := by omega
      simp [hybridCurveEq, hlt]
  rw [hEq, he]

private theorem zeroCurve_CDF {x : ℝ} (hx : 0 < x) :
    virtualCDF (fun _ : ℝ => (0 : ℝ)) x = 1 := by
  unfold virtualCDF
  rw [virtualLaw_real_Iio (concaveOn_const 0 (convex_Icc 0 1)),
    virtualQuantile_eq_zero (γ := 0) (fun u _ => by simp [rightSlope]) hx, sub_zero]

/-- For `k < n`, `0 < d k`, `d k = buyerPot (rr k) (vv k)`, and `x > 0`, `hybridCDFProduct
(Finset.range n) (hybridCurveEq rr vv d ub (k + 1)) x = hybridCDFProduct ((Finset.range n).erase
k) (hybridCurveEq rr vv d ub k) x`. -/
theorem orderedHybridCDF_fullShare {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub x : ℝ}
    {n k : ℕ} (hk : k < n) (hd : 0 < d k) (hfull : d k = buyerPot (rr k) (vv k))
    (hx : 0 < x) :
    hybridCDFProduct (Finset.range n) (hybridCurveEq rr vv d ub (k + 1)) x =
      hybridCDFProduct ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k) x := by
  unfold hybridCDFProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hk)]
  have hnew : hybridCurveEq rr vv d ub (k + 1) k = fun _ => 0 := by
    simp only [hybridCurveEq, Nat.lt_succ_self, ↓reduceIte]
    exact innerCurveEq_of_ge hd hfull.ge
  rw [hnew, zeroCurve_CDF hx, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  have hik := Finset.ne_of_mem_erase hi
  have he : i < k + 1 ↔ i < k := by omega
  simp only [hybridCurveEq, he]

/- Compose local (E1) certificates for the actual ordered buyer updates. The support
and regularity inputs concern single curves, rather than the objective or its difference. -/
theorem orderedHybridObjective_le_of_E1 {n : ℕ} {rr : ℕ → ℝ → ℝ} {vv d γ : ℕ → ℝ}
    {ub : ℝ} (hγ : ∀ k ≤ n, 1 < γ k)
    (hR : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd : ∀ k < n, 0 ≤ d k)
    (hbefore : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k) ∧ ContinuousOn (rr k) (Icc 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k))
    (hafter : ∀ k < n, let r := innerCurveEq rr vv d ub k
      ConcaveOn ℝ (Icc 0 1) r ∧ ContinuousOn r (Icc 0 1) ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ k))
    (hE1 : ∀ k < n, (∫ x in γ (k + 1)..γ k,
        (Real.exp (-Q x) - Real.exp (-Q (γ (k + 1))))) ≤
      ∫ x in (1 : ℝ)..γ k, (∏ i ∈ (Finset.range n).erase k,
        virtualCDF (hybridCurveEq rr vv d ub k i) x) *
        (virtualCDF (rr k) x * Real.exp (-Q (γ k)) -
          virtualCDF (innerCurveEq rr vv d ub k) x * Real.exp (-Q (γ (k + 1))))) :
    hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) (innerCurveEq rr vv d ub) (γ n) := by
  let s := Finset.range n
  let h := hybridCurveEq rr vv d ub
  have hshape (k i : ℕ) (hi : i ∈ s) :
      ConcaveOn ℝ (Icc 0 1) (h k i) ∧ ContinuousOn (h k i) (Icc 0 1) := by
    have hin : i < n := Finset.mem_range.mp hi
    by_cases hik : i < k
    · exact (by simpa only [h, hybridCurveEq, hik, ↓reduceIte] using
        And.intro (hafter i hin).1 (hafter i hin).2.1)
    · exact (by simpa only [h, hybridCurveEq, hik, ↓reduceIte] using
        And.intro (hbefore i hin).1 (hbefore i hin).2.1)
  have hstep (k : ℕ) (hk : k < n) :
      hybridP1Objective s (h k) (γ k) ≤ hybridP1Objective s (h (k + 1)) (γ (k + 1)) := by
    have hγk := hγ k hk.le
    have hγk' := hγ (k + 1) (Nat.succ_le_of_lt hk)
    rcases eq_or_lt_of_le (hd k hk) with hz | hp
    · exact (orderedHybridObjective_zeroShare rr vv d γ ub hz.symm hγk hγk' (hR k hk)).le
    have hold : h k k = rr k := by simp [h, hybridCurveEq]
    have hnew : h (k + 1) k = innerCurveEq rr vv d ub k := by simp [h, hybridCurveEq]
    apply hybridP1Objective_le_of_E1 s (Finset.mem_range.mpr hk) hγk'
      (gamma_lt_of_pos hγk hγk' (hR k hk) hp).le
      (fun i hi => (hshape k i hi).1) (fun i hi => (hshape k i hi).2)
      (fun i hi => (hshape (k + 1) i hi).1) (fun i hi => (hshape (k + 1) i hi).2)
    · intro i hi
      have hik := Finset.ne_of_mem_erase hi
      have he : i < k + 1 ↔ i < k := by omega
      simp only [h, hybridCurveEq, he]
    · intro x hx
      rw [hold, hnew]
      rw [virtualCDF_eq_one_of_gt (hbefore k hk).1
        (fun u hu => ((hbefore k hk).2.2 u hu).trans_lt hx),
        virtualCDF_eq_one_of_gt (hafter k hk).1
          (fun u hu => ((hafter k hk).2.2 u hu).trans_lt hx)]
    · simpa only [hold, hnew, hybridCDFProduct] using hE1 k hk
  have hpass : ∀ k ≤ n, hybridP1Objective s (h 0) (γ 0) ≤ hybridP1Objective s (h k) (γ k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep k (by omega))
  have hstart : h 0 = rr := by funext i; simp [h, hybridCurveEq]
  have hend : hybridCDFProduct s (h n) = hybridCDFProduct s (innerCurveEq rr vv d ub) := by
    funext x
    apply Finset.prod_congr rfl
    intro i hi
    simp [h, hybridCurveEq, Finset.mem_range.mp hi]
  have hfin := hpass n le_rfl
  unfold hybridP1Objective at hfin ⊢
  rw [hstart, hend] at hfin
  exact hfin


/- The branch-local ordered inner pass does not decrease the hybrid P1 objective.
Constraint slack at `ub` and the share balance give the local slope cap needed by the
objective bridge. The result has no objective inequality among its premises. -/
theorem orderedHybridObjective_le_positive_support {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, 0 < d k → ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) (innerCurveEq rr vv d ub) (γ n) := by
  have hsumR : ∀ k ≤ n, R (γ k) = R (γ 0) + ∑ i ∈ Finset.range k, d i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hRstep k (by omega), ih (by omega), Finset.sum_range_succ]
      ring
  have hshare (i : ℕ) (hi : i < n) : d i ≤ buyerPot (rr i) ub := by
    have hub : 0 < ub := by linarith [hv1 i hi, hvub i hi]
    by_cases hpos : 0 < d i
    · rcases lt_or_eq_of_le (hvub i hi) with hlt | heq
      · have he := buyerPot_share_Ioc (hr i hi) (hc i hi) (hr0 i hi) (hv1 i hi)
          hlt (hlam i hi) (hF i hi hpos) (hlin i hi) (hrev i hi hpos) hpos (hsel i hi hpos)
          (show ub ∈ Ioc (0 : ℝ) ub from ⟨hub, le_rfl⟩)
        linarith [buyerPot_nonneg_all (diminishCurve (rr i) (d i) ub) hub.le]
      · rw [← heq]
        exact share_le_pot (hvub i hi) (hsel i hi hpos)
    · exact (not_lt.mp hpos).trans (buyerPot_nonneg_all (rr i) hub.le)
  have hcap (k : ℕ) (hk : k < n) : ub ≤ γ k := by
    have hub : 1 < ub := (hv1 k hk).trans_le (hvub k hk)
    have hle : ∑ i ∈ Finset.range k, d i ≤ ∑ i ∈ Finset.range n, buyerPot (rr i) ub := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, d i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk.le)
            (fun i hi _ => hd0 i (Finset.mem_range.mp hi))
        _ ≤ _ := Finset.sum_le_sum fun i hi => hshare i (Finset.mem_range.mp hi)
    have hsl := h33 ub ⟨hub, le_rfl⟩
    by_contra! h
    have hRlt := strictAntiOn_R (hγpos k hk.le) hub h
    rw [hsumR k hk.le] at hRlt
    linarith
  apply orderedHybridObjective_le_of_E1 hγpos hRstep hd0
  · exact fun k hk => ⟨hr k hk, hc k hk, htop k hk⟩
  · intro k hk
    exact updated_curve_data_positive_support (hr k hk) (hc k hk) (hr0 k hk) (hv1 k hk) (hvub k hk)
      (hlam k hk) (hF k hk) (hlin k hk) (hrev k hk) (hC1 k hk) (htop k hk)
      (fun _ => hcap k hk) (hsel k hk)
  · exact innerPass_le_positive_support hvs hδ0 hδ1 hκ0 hκ1 hDs_def hγpos hγ0 hRstep hd0 hdDs
      hsel hbey h33 hr hc hr0 hmax hC1 htop hv1 hvvs hvγs hvub hlam hF hlin hrev
      hold1 hnew1 hqold hqnew hqs0 hqs1 hκ

/- The general checked inner pass does not decrease the hybrid P1 objective.
Constraint slack at `ub` and the share balance give the local slope cap needed by the
objective bridge. The result has no objective inequality among its premises. -/
theorem orderedHybridObjective_le_after_pass {n : ℕ} {rr : ℕ → ℝ → ℝ}
    {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    hybridP1Objective (Finset.range n) rr (γ 0) ≤
      hybridP1Objective (Finset.range n) (innerCurveEq rr vv d ub) (γ n) := by
  exact orderedHybridObjective_le_positive_support hvs hδ0 hδ1 hκ0 hκ1 hDs_def hγpos hγ0 hRstep hd0
    hdDs hsel hbey h33 hr hc hr0 hmax hC1 htop hv1 hvvs hvγs hvub hlam (fun k hk _ => hF k hk) hlin
    (fun k hk _ => hrev k hk) hold1 hnew1 hqold hqnew hqs0 hqs1 hκ

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
