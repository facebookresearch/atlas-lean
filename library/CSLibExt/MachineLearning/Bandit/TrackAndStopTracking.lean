/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.Trajectory
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Real.Sqrt

/-!
# Direct tracking with forced exploration

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 (PDF pp. 7–8) and Appendix B.2, Lemma 17 (PDF p. 22).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} [NeZero k]

private noncomputable abbrev firstMax (f : Fin k → ℝ) := ((List.finRange k).argmax f).getD 0

private lemma max_some (f : Fin k → ℝ) : ∃ m, (List.finRange k).argmax f = some m :=
  Option.ne_none_iff_exists'.mp fun h ↦ by
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
    exact NeZero.ne k h

private lemma le_firstMax (f : Fin k → ℝ) (a : Fin k) : f a ≤ f (firstMax f) := by
  obtain ⟨m,hm⟩ := max_some f
  simpa only [firstMax, hm, Option.getD_some] using List.le_of_mem_argmax (List.mem_finRange a) hm

private lemma measurable_firstMax {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Fin k → ℝ)
    (hf : ∀ a, Measurable fun ω ↦ f ω a) : Measurable fun ω ↦ firstMax (f ω) := by
  refine measurable_to_countable' fun a ↦ ?_
  have eq : (fun ω ↦ firstMax (f ω)) ⁻¹' {a} = {ω | (∀ b, f ω b ≤ f ω a) ∧
      ∀ b, f ω a ≤ f ω b → (List.finRange k).idxOf a ≤ (List.finRange k).idxOf b} := by
    ext ω; obtain ⟨m,hm⟩ := max_some (f ω)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, firstMax, hm, Option.getD_some,
      Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      obtain ⟨_,h1,h2⟩ := List.argmax_eq_some_iff.mp hm
      exact ⟨fun b ↦ h1 b (List.mem_finRange b), fun b ↦ h2 b (List.mem_finRange b)⟩
    · rintro ⟨h1,h2⟩
      have e := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange a, fun b _ ↦ h1 b,
        fun b _ ↦ h2 b⟩
      rw [hm] at e; exact Option.some_injective _ e
  rw [eq]
  exact measurableSet_setOfPred.mpr <| Measurable.and
    (Measurable.forall fun b ↦ measurableSet_setOfPred.mp (measurableSet_le (hf b) (hf a)))
    (Measurable.forall fun b ↦ Measurable.imp
      (measurableSet_setOfPred.mp (measurableSet_le (hf a) (hf b))) measurable_const)

/-- **Direct-tracking arm choice.** After $t$ draws let $N_i$ count arm $i$ and let $w$ be the
current target probability vector on the $k>0$ arms. If any count is less than $\sqrt{t}-k/2$,
choose a least-sampled arm. Otherwise choose an arm maximizing $t w_i-N_i$. Break either tie
in increasing arm order. At $t=0$ the threshold is nonpositive and the tracking scores are zero.
This is the allocation rule with a supplied target, not a stopping or recommendation rule.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def dTrackingArm (t : ℕ) (N : Fin k → ℕ) (w : PMF (Fin k)) : Fin k := by
  classical
  exact if ∃ a, (N a : ℝ) < Real.sqrt t - k / 2 then
    ((List.finRange k).argmax fun a ↦ -(N a : ℝ)).getD 0
  else ((List.finRange k).argmax fun a ↦ (t : ℝ) * (w a).toReal - N a).getD 0

/-- **Least count during forced exploration.** If any count is below the square-root threshold,
the selected arm’s count is no larger than any other count.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma dTrackingArm_min_of_forced (t : ℕ) (N : Fin k → ℕ) (w : PMF (Fin k))
    (h : ∃ i, (N i : ℝ) < Real.sqrt t - k / 2) (a : Fin k) :
    N (dTrackingArm t N w) ≤ N a := by
  classical
  have hm := le_firstMax (fun i ↦ -(N i : ℝ)) a
  rw [dTrackingArm, ite_eq_left h]
  exact_mod_cast neg_le_neg_iff.mp hm

/-- **Largest deficit outside forced exploration.** If every count meets the threshold, the
selected arm maximizes target draws minus actual draws among the arms.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma dTrackingArm_max_of_unforced (t : ℕ) (N : Fin k → ℕ) (w : PMF (Fin k))
    (h : ¬ ∃ a, (N a : ℝ) < Real.sqrt t - k / 2) (i : Fin k) :
    (t : ℝ) * (w i).toReal - N i ≤
      (t : ℝ) * (w (dTrackingArm t N w)).toReal - N (dTrackingArm t N w) := by
  classical
  rw [dTrackingArm, ite_eq_right h]
  exact le_firstMax (fun a ↦ (t : ℝ) * (w a).toReal - N a) i

omit [NeZero k] in
private lemma sum_weights (w : PMF (Fin k)) : ∑ i, (w i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ ↦ w.apply_ne_top i)]
  simpa [tsum_fintype] using congrArg ENNReal.toReal w.tsum_coe

/-- **Count of the selected arm.** For counts totaling $t$, the count of the chosen arm $i$
is at most the larger of $\sqrt t$ and $t w_i$, for current sampling proportions $w$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Appendix B.2, proof of Lemma 17, PDF p. 23.
The source uses a related bound on excess counts, not this inequality verbatim.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma dTrackingArm_count_le (t : ℕ) (N : Fin k → ℕ) (w : PMF (Fin k)) (hN : ∑ a, N a = t) :
    (N (dTrackingArm t N w) : ℝ) ≤
      max (Real.sqrt t) ((t : ℝ) * (w (dTrackingArm t N w)).toReal) := by
  classical
  by_cases h : ∃ i, (N i : ℝ) < Real.sqrt t - k / 2
  · obtain ⟨i,hi⟩ := h
    have le := dTrackingArm_min_of_forced t N w ⟨i, hi⟩ i
    apply le_trans _ (le_max_left _ _)
    exact (Nat.cast_le.mpr le).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · apply le_trans _ (le_max_right _ _)
    have hsum : (∑ i, (N i : ℝ)) ≤ ∑ i, (t : ℝ) * (w i).toReal := by
      rw [← mul_sum, sum_weights, mul_one, ← Nat.cast_sum, hN]
    obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hsum
    have hm := le_firstMax (fun j ↦ (t : ℝ) * (w j).toReal - N j) i
    rw [dTrackingArm, ite_eq_right h]
    change _ ≤ (t : ℝ) * (w (firstMax _)).toReal
    linarith

/-- **Measurability of direct-tracking arm selection.** If every target coordinate is a
measurable function of the past history, the arm selected after any fixed number of rounds
is a measurable function of that history.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma measurable_dTrackingArm (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) (n : ℕ) :
    Measurable fun h : History k n ↦ dTrackingArm n (fun a ↦ pullCount a h) (w n h) := by
  classical
  have mc (a : Fin k) : Measurable (fun h : History k n ↦ (pullCount a h : ℝ)) :=
    (measurable_of_countable (fun j : ℕ ↦ (j : ℝ))).comp (measurable_pullCount a)
  unfold dTrackingArm
  apply Measurable.ite
  · exact measurableSet_setOfPred.mpr (Measurable.exists fun a ↦ measurableSet_setOfPred.mp
      (measurableSet_lt (mc a) measurable_const))
  · exact measurable_firstMax _ (fun a ↦ (mc a).neg)
  · exact measurable_firstMax _ (fun a ↦ (measurable_const.mul (hw n a)).sub
      (mc a))

/-- **Direct-tracking policy.** Given a target probability vector after each finite history,
whose coordinates depend measurably on that history, this policy selects the direct-tracking
arm with probability one, using the observed pull counts.
It is the probability-kernel representation of the sampling rule, with fixed tie breaking.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source uses estimated optimal proportions. -/
noncomputable def dTrackingPolicy (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) : Policy k where
  kernel n := Kernel.deterministic (fun h ↦ dTrackingArm n (fun a ↦ pullCount a h) (w n h))
    (measurable_dTrackingArm w hw n)
  isMarkovKernel_kernel _ := inferInstance

private lemma ae_follows (ν : StochasticBandit k) (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ n,
      (ω n).1 = dTrackingArm n (fun a ↦ pullCount a (Trajectory.prefix n ω))
        (w n (Trajectory.prefix n ω)) := by
  classical
  rw [ae_all_iff]; intro n
  let π := dTrackingPolicy w hw
  let f := fun h : History k n ↦ dTrackingArm n (fun a ↦ pullCount a h) (w n h)
  let s := {p : History k n × Fin k | p.2 ≠ f p.1}
  have ms : MeasurableSet s := (measurableSet_eq_fun measurable_snd
    ((measurable_dTrackingArm w hw n).comp measurable_fst)).compl
  let g (ω : Trajectory k) := (Trajectory.prefix n ω, (ω n).1)
  have mg : Measurable g := (Trajectory.measurable_prefix n).prodMk (measurable_pi_apply n).fst
  have hmap : (trajectoryLaw ν π).map g = canonicalLaw ν π n ⊗ₘ π.kernel n := by
    let t := Fin.last n
    change _ = canonicalLaw ν π t ⊗ₘ π.kernel t
    rw [← map_take_action_canonicalLaw ν π t, ← map_prefix_trajectoryLaw ν π (n + 1),
      Measure.map_map (History.measurable_take_action t) (Trajectory.measurable_prefix _)]
    rfl
  rw [ae_iff]; change trajectoryLaw ν π (g ⁻¹' s) = 0
  rw [← Measure.map_apply mg ms, hmap, Measure.compProd_apply ms]
  suffices ∀ h, π.kernel n h (Prod.mk h ⁻¹' s) = 0 by simp [this]
  intro h
  change Measure.dirac (f h) (Prod.mk h ⁻¹' s) = 0
  rw [Measure.dirac_apply' _ (measurable_prodMk_left ms)]; simp [s, Set.indicator]

omit [NeZero k] in
private lemma prefix_succ {n : ℕ} (ω : Trajectory k) : Trajectory.prefix (n + 1) ω =
    Fin.snoc (Trajectory.prefix n ω) (ω n) := by
  funext i; induction i using Fin.lastCases with
  | last => simp [Trajectory.prefix]
  | cast i => simp [Trajectory.prefix]

private lemma clear_deficit (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (m B : ℕ) (hB : ∀ t ≥ B, ∀ v : ℕ, v < m → (v : ℝ) < Real.sqrt t - k / 2)
    (n : ℕ) (hn : B + ∑ i, (m - N B i) ≤ n) (a : Fin k) : m ≤ N n a := by
  classical
  let d (t : ℕ) := ∑ i, (m - N t i)
  have dec (t : ℕ) (ht : B ≤ t) : d (t + 1) ≤ d t - 1 := by
    let j := dTrackingArm t (N t) (u t)
    by_cases hd : ∀ i, m ≤ N t i
    · have hd' i : m ≤ N (t + 1) i := (hd i).trans (by rw [step]; omega)
      simp [d, Nat.sub_eq_zero_of_le (hd' _)]
    · push Not at hd
      obtain ⟨i,hi⟩ := hd
      have hf : ∃ b, (N t b : ℝ) < Real.sqrt t - k / 2 := by
        exact ⟨i, hB t ht (N t i) hi⟩
      have hj : N t j < m := (dTrackingArm_min_of_forced t (N t) (u t) hf i).trans_lt hi
      have eq (b : Fin k) : m - N (t + 1) b + (if j = b then 1 else 0) = m - N t b := by
        rw [step]; change m - (N t b + (if j = b then 1 else 0)) + _ = _
        by_cases hb : j = b
        · subst b; simp; omega
        · simp [hb]
      have e := Finset.sum_congr (s₁ := univ) rfl (fun b _ ↦ eq b)
      simp only [sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
      change d (t + 1) + 1 = d t at e; omega
  have drain (s : ℕ) : d (B+s) ≤ d B - s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← Nat.add_assoc]; have := dec (B+s) (by omega); omega
  change B + d B ≤ n at hn
  have he := drain (n-B)
  rw [Nat.add_sub_of_le (by omega : B ≤ n)] at he
  have hb : m - N n a ≤ d n :=
    single_le_sum (f := fun i ↦ m - N n i) (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  omega

private lemma exploration_floor (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (t : ℕ) (a : Fin k) : Real.sqrt t - k / 2 - 1 ≤ N t a := by
  classical
  let S (m : ℕ) := ⌊((m : ℝ) + k / 2) ^ 2⌋₊ + 1
  have slower (m : ℕ) : ((m : ℝ) + k / 2) ^ 2 < (S m : ℝ) := by
    simpa [S] using Nat.lt_floor_add_one (((m : ℝ) + k / 2)^2)
  have faster (m : ℕ) : (S m : ℝ) ≤ ((m : ℝ) + k / 2)^2 + 1 := by
    simpa [S] using add_le_add_right (Nat.floor_le (sq_nonneg ((m : ℝ) + k / 2))) 1
  have spaced (m : ℕ) : S m + k ≤ S (m+1) := by
    have h := slower (m+1)
    push_cast at h
    exact_mod_cast (show (S m : ℝ) + k ≤ S (m+1) by
      nlinarith [faster m, Nat.cast_nonneg (α := ℝ) m])
  have floor_count (m : ℕ) : ∀ n, S m ≤ n → ∀ i, m ≤ N n i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro n hn
      have cap : ∑ i, (m+1-N (S m) i) ≤ k := by
        calc ∑ i, (m+1-N (S m) i) ≤ ∑ _ : Fin k, 1 :=
               sum_le_sum fun i _ ↦ by have := ih (S m) le_rfl i; omega
             _ = k := by simp
      apply clear_deficit N u step (m+1) (S m) _ n (by have := spaced m; omega)
      intro j hj b hb
      have hs := (slower m).trans_le (Nat.cast_le.mpr hj)
      have hl : (m : ℝ) + k / 2 < Real.sqrt j := by
        have hm : 0 ≤ (m : ℝ) + k / 2 := by positivity
        nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ j), Real.sqrt_nonneg (j:ℝ)]
      have hb' : (b : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ hb
      linarith
  have ht : t < S (N t a+1) := by
    by_contra! h
    have := floor_count (N t a+1) t h a; omega
  have ht' : (t : ℝ) ≤ (((N t a + 1 : ℕ) : ℝ) + k / 2)^2 := by
    let g := (((N t a + 1 : ℕ) : ℝ) + k / 2)^2
    have e : t ≤ ⌊g⌋₊ := Nat.le_of_lt_succ ht
    exact (Nat.cast_le.mpr e).trans (Nat.floor_le (sq_nonneg _))
  push_cast at ht'
  have bound : Real.sqrt (t : ℝ) ≤ (N t a : ℝ) + 1 + k / 2 :=
    (Real.sqrt_le_left (by positivity)).mpr ht'
  linarith

private lemma force_diverges (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (a : Fin k) : Tendsto (fun t ↦ N t a) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  have lim := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually_ge_atTop ((m:ℝ) + k/2 + 1)] with t ht
  exact_mod_cast (show (m : ℝ) ≤ (N t a : ℝ) by
    have h := exploration_floor N u step t a
    change (m:ℝ) + k/2 + 1 ≤ Real.sqrt t at ht; linarith)

private lemma tracking_upper (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k)) (v : PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (total : ∀ t, ∑ a, N t a = t)
    (conv : ∀ a, Tendsto (fun t ↦ (u t a).toReal) atTop (𝓝 (v a).toReal))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℕ in atTop, ∀ a, N t a / (t : ℝ) ≤ (v a).toReal + ε := by
  classical
  let e := ε/2
  have he : 0 < e := by dsimp [e]; positivity
  have hw : ∀ᶠ n : ℕ in atTop, ∀ a, (u n a).toReal ≤ (v a).toReal + e := by
    refine eventually_all.2 fun a ↦ ?_
    exact (conv a).eventually_le_const (by linarith)
  have hs := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1/e)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hw.and hs)
  have estimate (a : Fin k) (n : ℕ) (hn : B ≤ n) :
      (N n a : ℝ) ≤ n*((v a).toReal+e) + (B+1 : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hN := (single_le_sum (f := N B)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans_eq (total B)
      have hnn : 0 ≤ (B : ℝ) * ((v a).toReal+e) := by positivity
      have hNB : (N B a : ℝ) ≤ B := by exact_mod_cast hN
      linarith
    | succ n hn ih =>
      let j := dTrackingArm n (N n) (u n)
      have hw' := (hB n hn).1 a
      have hs' : 1/e ≤ Real.sqrt n := (hB n hn).2
      have hs0 := (div_le_iff₀ he).1 hs'
      have hs1 := mul_le_mul_of_nonneg_left hs0 (Real.sqrt_nonneg n)
      have hsq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)
      have hs2 : Real.sqrt n ≤ (n : ℝ)*e := by nlinarith
      rw [step]; change (↑(N n a + (if j = a then 1 else 0 : ℕ)) : ℝ) ≤ _
      have hv := ENNReal.toReal_nonneg (a := v a)
      by_cases hj : j = a
      · have hf := dTrackingArm_count_le n (N n) (u n) (total n)
        change (N n j : ℝ) ≤ max _ ((n : ℝ) * (u n j).toReal) at hf
        rw [hj] at hf
        have hx : Real.sqrt n ≤ (n : ℝ)*((v a).toReal+e) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv]
        have hy := hf.trans (max_le hx (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg n)))
        simp only [hj, ite_true, Nat.cast_succ]; nlinarith
      · simp only [hj, ite_false, Nat.add_zero, Nat.cast_succ]; nlinarith
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((B:ℝ)+1)/e)
  filter_upwards [large, eventually_ge_atTop B, eventually_gt_atTop 0] with n hn hb hn0
  intro a; rw [div_le_iff₀ (by exact_mod_cast hn0 : (0:ℝ) < n)]
  have hne := (div_le_iff₀ he).1 hn
  have ht := estimate a n hb
  dsimp only [e] at ht hne
  nlinarith

private lemma proportions_converge (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k)) (v : PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (total : ∀ t, ∑ a, N t a = t)
    (conv : ∀ a, Tendsto (fun t ↦ (u t a).toReal) atTop (𝓝 (v a).toReal)) (a : Fin k) :
    Tendsto (fun t ↦ N t a / (t : ℝ)) atTop (𝓝 (v a).toReal) := by
  classical
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let e := ε/(k+1 : ℝ)
  have he : 0 < e := by dsimp [e]; positivity
  have ek : e*((k:ℝ)+1) = ε := by dsimp [e]; field_simp
  have hke : (k:ℝ)*e < ε := by nlinarith
  have hk0 : 0 < k := NeZero.pos k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have he' : e < ε := by nlinarith [mul_le_mul_of_nonneg_right hk1 he.le]
  filter_upwards [tracking_upper N u v step total conv e he, eventually_gt_atTop 0] with n h hn
  have sumN : ∑ i, (N n i : ℝ)/(n:ℝ) = 1 := by
    rw [← sum_div, ← Nat.cast_sum, total, div_self (by exact_mod_cast hn.ne')]
  have sumW := sum_weights v
  let other := univ.erase a
  have lower := sum_le_sum (s := other) (fun i _ ↦ h i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at lower
  have hx := Finset.sum_erase_add (s := univ) (f := fun i ↦ (N n i : ℝ)/(n:ℝ)) (mem_univ a)
  have hy := Finset.sum_erase_add (s := univ) (f := fun i ↦ (v i).toReal) (mem_univ a)
  change (∑ i ∈ other, (N n i : ℝ)/(n:ℝ)) + _ = _ at hx
  change (∑ i ∈ other, (v i).toReal) + _ = _ at hy
  rw [sumN] at hx; rw [sumW] at hy
  have card : other.card ≤ k := by simp [other]
  have hb := mul_le_mul_of_nonneg_right (by exact_mod_cast card : (other.card : ℝ) ≤ k) he.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h a]

omit [NeZero k] in
private lemma path_step (ω : Trajectory k) (n : ℕ) (a : Fin k) :
    pullCount a (Trajectory.prefix (n + 1) ω) = pullCount a (Trajectory.prefix n ω) +
      if (ω n).1 = a then 1 else 0 := by
  rw [prefix_succ]; exact pullCount_snoc _ _ _ _

/-- **Forced-exploration floor.** Run the direct-tracking policy with square-root forced
exploration on $k>0$ arms, with any reward laws and any target probability vectors that depend
measurably on the observed history. Almost surely under the law of its infinite trajectory, for
every $t$, each arm has at least $\sqrt{t}-k/2-1$ pulls among the first $t$ rounds. A negative
right-hand side imposes no constraint on the nonnegative counts.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem ae_dTracking_sqrt_le_pullCount (ν : StochasticBandit k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ (t : ℕ) a,
      Real.sqrt t - k / 2 - 1 ≤ (pullCount a (Trajectory.prefix t ω) : ℝ) := by
  filter_upwards [ae_follows ν w hw] with ω hω
  apply exploration_floor (N := fun t a ↦ pullCount a (Trajectory.prefix t ω))
    (u := fun t ↦ w t (Trajectory.prefix t ω))
  intro t i; rw [path_step, hω]

/-- **Unbounded sampling under forced exploration.** Run the direct-tracking policy with
square-root forced exploration on $k>0$ arms, with any reward laws and any target probability
vectors that depend measurably on the observed history. Almost surely under the law of its
infinite trajectory, every arm's pull count tends to infinity. No convergence or positivity of the
targets is required.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3.1 and Lemma 8, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem ae_dTracking_pullCount_atTop (ν : StochasticBandit k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ a,
      Tendsto (fun t ↦ pullCount a (Trajectory.prefix t ω)) atTop atTop := by
  filter_upwards [ae_follows ν w hw] with ω hω
  apply force_diverges (N := fun t a ↦ pullCount a (Trajectory.prefix t ω))
    (u := fun t ↦ w t (Trajectory.prefix t ω))
  intro t i; rw [path_step, hω]

/-- **Direct-tracking proportions.** Run the direct-tracking policy with square-root forced
exploration, any $k>0$ stochastic arms and measurable target allocations determined by their
observed histories. If those target probabilities converge coordinatewise almost surely to
a fixed probability vector $v$, then the empirical sampling proportion of each arm converges
almost surely to its coordinate in $v$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Lemma 8 (PDF p. 7), Proposition 9 (PDF p. 8), and Appendix B.2,
Lemma 17 (PDF p. 22).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source states convergence for the targets $w^*(\hat\mu(t))$ and Lemma 8 gives the bound
$3(k-1)\varepsilon$; it does not state this almost-sure form for arbitrary targets. -/
theorem ae_dTracking_proportions_tendsto (ν : StochasticBandit k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    (v : PMF (Fin k)) (h : ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ a,
      Tendsto (fun t ↦ (w t (Trajectory.prefix t ω) a).toReal) atTop (𝓝 (v a).toReal)) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ a,
      Tendsto (fun t ↦ (pullCount a (Trajectory.prefix t ω) : ℝ) / (t : ℝ)) atTop
        (𝓝 (v a).toReal) := by
  filter_upwards [ae_follows ν w hw, h] with ω hω hconv
  apply proportions_converge (N := fun t a ↦ pullCount a (Trajectory.prefix t ω))
    (u := fun t ↦ w t (Trajectory.prefix t ω)) (v := v) _ (fun t ↦ sum_pullCount _) hconv
  intro t i; rw [path_step, hω]

end Cslib.MachineLearning.Bandit
