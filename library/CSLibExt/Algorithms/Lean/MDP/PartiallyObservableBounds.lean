/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public import CSLibExt.Algorithms.Lean.MDP.QBellman
import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

/-!
# Value bounds for partially observable Markov decision processes

The optimal value of a finite partially observable Markov decision process with a nonempty action
set and discount `0 ≤ γ < 1` lies between bounds computed from tables on state-action pairs. Write
`r(s, a)` for the rewards, `P(s, a, y)` for the transition probabilities and `q(a, y, o)` for the
probability of the observation `o` after the action `a` leads to the state `y`, and let `b ≥ 0` be
weights on the states. From below, the policy that always plays the action `a` has value `∑ s, b s *
V^a s`, where `V^a` is the value of always playing `a` when the states are observed. From above, in
this order:

* the fast informed bound `max_a ∑ s, b s * Q_F (s, a)`, where `Q_F` is the unique solution of
  `Q (s, a) = r(s, a) + γ ∑ o, max_{a'} ∑ y, P(s, a, y) q(a, y, o) Q (y, a')`;
* the bound `max_a ∑ s, b s * Q* (s, a)`, where `Q*` holds the optimal action values of the
  process with observed states;
* `∑ s, b s * V* s`, where `V*` is the optimal value of that process.

## Main statements

* `POMDP.discountedValue_bounds`: the unique solution `Q_F` and the chain of inequalities.

## Implementation notes

The fast-informed-bound inequality is proved on trajectories, without beliefs. For a policy, the
unnormalised filter `α_t (h, s)` is the mass, under the initial weights `b`, of the
action-observation history `h` of length `t` together with the state `s` reached at its end, a
probability when `b` sums to one. The potential `Φ_t = ∑ h, max_a ∑ s, α_t (h, s) Q_F (s, a)`
satisfies `E[r_t] + γ Φ_{t+1} ≤ Φ_t`, and summing over `t` gives the bound. The blind policy has the
same identity with equality for the potential `∑ h, ∑ s, α_t (h, s) V^a s`.

## References

* M. Hauskrecht, *Value-Function Approximations for Partially Observable Markov Decision
  Processes*, Journal of Artificial Intelligence Research 13, 33–94, 2000 (Sections 4.1, 4.2
  and 4.4 read).
* M. L. Littman, A. R. Cassandra and L. P. Kaelbling, *Learning policies for partially
  observable environments: Scaling up*, Machine Learning Proceedings 1995, 362–370 (Section 3.2
  read).
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A O : Type u} [Fintype S] [Fintype A] [Fintype O] [Nonempty A]

-- The fast-informed-bound operator on action values.
private def fibOp (M : POMDP S A O ℝ) (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun p => M.reward p.1 p.2 + γ * ∑ o, univ.sup' univ_nonempty
    (fun a' => ∑ y, M.prob p.1 p.2 y * M.obs p.2 y o * Q (y, a'))

-- Maxima over the actions differ by at most a pointwise bound.
private lemma abs_sup'_sub_sup'_le {f g : A → ℝ} {c : ℝ} (h : ∀ a, |f a - g a| ≤ c) :
    |univ.sup' univ_nonempty f - univ.sup' univ_nonempty g| ≤ c := by
  have h1 : ∀ {f g : A → ℝ}, (∀ a, |f a - g a| ≤ c) →
      univ.sup' univ_nonempty f - univ.sup' univ_nonempty g ≤ c := by
    intro f g h
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have h2 := (abs_le.1 (h a)).2
    have hg : g a ≤ univ.sup' univ_nonempty g := Finset.le_sup' g (mem_univ a)
    linarith
  rw [abs_le]
  refine ⟨?_, h1 h⟩
  have := h1 (f := g) (g := f) fun a => by rw [abs_sub_comm]; exact h a
  linarith

-- A maximum of nonnegative combinations is at most the combination of the maxima.
private lemma sup'_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (g : ι → A → ℝ) :
    univ.sup' univ_nonempty (fun a => ∑ i ∈ s, c i * g i a) ≤
      ∑ i ∈ s, c i * univ.sup' univ_nonempty (g i) :=
  Finset.sup'_le _ _ fun a _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.le_sup' (g i) (mem_univ a)) (hc i)

-- The fast-informed-bound operator moves action values by at most `γ` times a pointwise bound.
private lemma abs_fibOp_sub_le {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ)
    {Q Q' : S × A → ℝ} {d : ℝ} (h : ∀ q, |Q q - Q' q| ≤ d) (p : S × A) :
    |fibOp M γ Q p - fibOp M γ Q' p| ≤ γ * d := by
  obtain ⟨s, a⟩ := p
  simp only [fibOp]
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  have hw : ∀ y o, 0 ≤ M.prob s a y * M.obs a y o := fun y o =>
    mul_nonneg (hM.1.1 s a y) (hM.2.1 a y o)
  calc |∑ o, (univ.sup' univ_nonempty
          (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a')) -
        univ.sup' univ_nonempty (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q' (y, a')))|
      ≤ ∑ o, |univ.sup' univ_nonempty
          (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a')) -
        univ.sup' univ_nonempty (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q' (y, a'))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ o, ∑ y, M.prob s a y * M.obs a y o * d := by
        refine Finset.sum_le_sum fun o _ => abs_sup'_sub_sup'_le fun a' => ?_
        rw [← Finset.sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw y o)]
        exact mul_le_mul_of_nonneg_left (h _) (hw y o)
    _ = d := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (M.obs a _ _) d, ← Finset.mul_sum,
          hM.2.2 a, mul_one, ← Finset.sum_mul, hM.1.2 s a, one_mul]

-- The fast-informed-bound operator is a contraction with factor `γ`.
private lemma fibOp_contracting {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : ContractingWith γ.toNNReal (fibOp M γ) := by
  have hK : γ.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hγ0, NNReal.coe_one]
    exact hγ1
  refine ⟨hK, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.coe_toNNReal _ hγ0, dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro p
  rw [Real.dist_eq]
  have hbound : ∀ q, |Q q - Q' q| ≤ dist Q Q' := fun q => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  exact abs_fibOp_sub_le hM hγ0 hbound p

-- The fast-informed-bound operator is monotone.
private lemma fibOp_mono {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ) :
    Monotone (fibOp M γ) := by
  intro Q Q' h p
  simp only [fibOp]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => ?_) hγ)
  exact Finset.sup'_mono_fun fun a' _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hM.1.1 _ _ y) (hM.2.1 _ y o))

-- The fast-informed-bound operator lies below the Q-form Bellman operator of the observed
-- process: a maximum of a sum is at most the sum of the maxima.
private lemma fibOp_le_qBellman {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ)
    (Q : S × A → ℝ) : fibOp M γ Q ≤ qBellman M.toMDP γ Q := by
  intro p
  obtain ⟨s, a⟩ := p
  rw [qBellman_apply]
  simp only [fibOp]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hγ)
  calc ∑ o, univ.sup' univ_nonempty (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a'))
      ≤ ∑ o, ∑ y, M.prob s a y * M.obs a y o *
          univ.sup' univ_nonempty (fun a' => Q (y, a')) :=
        Finset.sum_le_sum fun o _ => sup'_sum_le univ _
          (fun y => mul_nonneg (hM.1.1 s a y) (hM.2.1 a y o)) fun y a' => Q (y, a')
    _ = ∑ y, M.prob s a y * univ.sup' univ_nonempty (fun a' => Q (y, a')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2.2 a y, mul_one]

-- A fixed point of the fast-informed-bound operator lies below the optimal action values of the
-- observed process.
private lemma le_optimalQ_of_fibOp_eq {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : S × A → ℝ} (hQ : fibOp M γ Q = Q) :
    Q ≤ optimalQ M.toMDP γ hM.1 hγ0 hγ1 := by
  set Qs := optimalQ M.toMDP γ hM.1 hγ0 hγ1
  have hc := fibOp_contracting hM hγ0 hγ1
  have h1 : fibOp M γ Qs ≤ Qs :=
    (fibOp_le_qBellman hM hγ0 Qs).trans_eq (qBellman_optimalQ hM.1 hγ0 hγ1)
  have hle : ∀ n, (fibOp M γ)^[n] Qs ≤ Qs := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (fibOp_mono hM hγ0 ih).trans h1
  have hQfix : Q = ContractingWith.fixedPoint _ hc := ContractingWith.fixedPoint_unique hc hQ
  intro p
  rw [hQfix]
  exact le_of_tendsto' ((continuous_apply p).continuousAt.tendsto.comp
    (hc.tendsto_iterate_fixedPoint Qs)) fun n => hle n p

omit [Nonempty A] in
-- The masses of a law on a finite set, as reals, sum to one.
private lemma sum_toReal_pmf (p : PMF A) : ∑ a, (p a).toReal = 1 :=
  (isRowStochastic_ofPMF fun _ : Unit => p).2 ()

-- The joint weight of an action-observation history and its final state, starting from `b`.
private noncomputable def filt (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) :
    (t : ℕ) → ObsHistory A O t → S → ℝ
  | 0, _, s => b s
  | t + 1, h, y => ∑ s, filt M b π t h.1 s * (π.actionLaw t h.1 h.2.1).toReal *
      M.prob s h.2.1 y * M.obs h.2.1 y h.2.2

omit [Fintype A] [Nonempty A] in
-- The filter is nonnegative.
private lemma filt_nonneg {M : POMDP S A O ℝ} (hM : M.Stochastic) {b : S → ℝ}
    (hb : ∀ s, 0 ≤ b s) (π : ObsPolicy A O) : ∀ t h s, 0 ≤ filt M b π t h s
  | 0, _, s => hb s
  | t + 1, h, _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (filt_nonneg hM hb π t h.1 s) ENNReal.toReal_nonneg)
        (hM.1.1 _ _ _)) (hM.2.1 _ _ _)

omit [Nonempty A] in
-- Grouping the trajectories by their action-observation history and their last state.
private lemma sum_weight_mul (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) :
    ∀ (t : ℕ) (f : ObsHistory A O t → S → ℝ),
      ∑ τ : Trajectory S A O t, M.weight b π t τ *
          f (Trajectory.obsHistory t τ) (Trajectory.last t τ) =
        ∑ h, ∑ s, filt M b π t h s * f h s
  | 0, f => by
    change ∑ s : S, b s * f PUnit.unit s = ∑ h : PUnit, ∑ s, b s * f h s
    simp
  | t + 1, f => by
    change ∑ q : Trajectory S A O t × (A × S × O), _ = ∑ q : ObsHistory A O t × (A × O), _
    set g : ObsHistory A O t → S → ℝ := fun h s => ∑ a, ∑ y, ∑ o,
      (π.actionLaw t h a).toReal * M.prob s a y * M.obs a y o * f (h, a, o) y with hg
    have hIH := sum_weight_mul M b π t g
    simp only [Fintype.sum_prod_type]
    calc ∑ x : Trajectory S A O t, ∑ a, ∑ y, ∑ o, M.weight b π (t + 1) (x, a, y, o) *
          f (Trajectory.obsHistory (t + 1) (x, a, y, o)) (Trajectory.last (t + 1) (x, a, y, o))
        = ∑ x : Trajectory S A O t, M.weight b π t x *
            g (Trajectory.obsHistory t x) (Trajectory.last t x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun o _ => ?_
          change M.weight b π t x * (π.actionLaw t (Trajectory.obsHistory t x) a).toReal *
              M.prob (Trajectory.last t x) a y * M.obs a y o *
              f (Trajectory.obsHistory t x, a, o) y = _
          ring
      _ = ∑ h, ∑ s, filt M b π t h s * g h s := hIH
      _ = ∑ h : ObsHistory A O t, ∑ a, ∑ o, ∑ y, filt M b π (t + 1) (h, a, o) y *
            f (h, a, o) y := by
          refine Finset.sum_congr rfl fun h _ => ?_
          change ∑ s, filt M b π t h s * g h s = ∑ a : A, ∑ o : O, ∑ y : S,
            (∑ s : S, filt M b π t h s * (π.actionLaw t h a).toReal *
              M.prob s a y * M.obs a y o) * f (h, a, o) y
          simp only [hg, Finset.mul_sum, Finset.sum_mul]
          conv_rhs => enter [2, a, 2, o]; rw [Finset.sum_comm]
          conv_rhs => enter [2, a]; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, s, 2, a]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => by ring

omit [Nonempty A] in
-- The expected reward of a step, through the filter.
private lemma sum_weight_reward {M : POMDP S A O ℝ} (hM : M.Stochastic) (b : S → ℝ)
    (π : ObsPolicy A O) (t : ℕ) :
    ∑ τ : Trajectory S A O (t + 1), M.weight b π (t + 1) τ *
        M.reward (Trajectory.stateAt (t + 1) τ (Fin.last t))
          (Trajectory.actionAt (t + 1) τ (Fin.last t)) =
      ∑ h, ∑ s, filt M b π t h s * ∑ a, (π.actionLaw t h a).toReal * M.reward s a := by
  rw [← sum_weight_mul M b π t (fun h s => ∑ a, (π.actionLaw t h a).toReal * M.reward s a)]
  change ∑ q : Trajectory S A O t × (A × S × O), _ = _
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hst : ∀ y o, Trajectory.stateAt (t + 1) (x, a, y, o) (Fin.last t) =
      Trajectory.last t x := fun y o => by simp [Trajectory.stateAt]
  have hac : ∀ y o, Trajectory.actionAt (t + 1) (x, a, y, o) (Fin.last t) = a := fun y o => by
    simp [Trajectory.actionAt]
  simp only [hst, hac]
  set W := M.weight b π t x * (π.actionLaw t (Trajectory.obsHistory t x) a).toReal
  set r := M.reward (Trajectory.last t x) a
  change ∑ y, ∑ o, W * M.prob (Trajectory.last t x) a y * M.obs a y o * r = _
  calc ∑ y, ∑ o, W * M.prob (Trajectory.last t x) a y * M.obs a y o * r
      = ∑ y, W * M.prob (Trajectory.last t x) a y * r * ∑ o, M.obs a y o := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
    _ = W * r * ∑ y, M.prob (Trajectory.last t x) a y := by
        simp only [hM.2.2, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = M.weight b π t x * ((π.actionLaw t (Trajectory.obsHistory t x) a).toReal * r) := by
        rw [hM.1.2, mul_one]
        ring

omit [Nonempty A] in
-- The total mass of the filter is that of the initial weights.
private lemma sum_filt {M : POMDP S A O ℝ} (hM : M.Stochastic) (b : S → ℝ) (π : ObsPolicy A O) :
    ∀ t, ∑ h, ∑ s, filt M b π t h s = ∑ s, b s
  | 0 => by
    change ∑ h : PUnit, ∑ s, b s = _
    simp
  | t + 1 => by
    rw [← sum_filt hM b π t]
    change ∑ q : ObsHistory A O t × (A × O), _ = _
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    change ∑ a : A, ∑ o : O, ∑ y : S, ∑ s : S, filt M b π t h s *
      (π.actionLaw t h a).toReal * M.prob s a y * M.obs a y o = _
    conv_lhs => enter [2, a, 2, o]; rw [Finset.sum_comm]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ a, ∑ o, ∑ y, filt M b π t h s * (π.actionLaw t h a).toReal * M.prob s a y *
          M.obs a y o
        = ∑ a, filt M b π t h s * (π.actionLaw t h a).toReal *
            ∑ y, M.prob s a y * ∑ o, M.obs a y o := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
      _ = filt M b π t h s := by
          simp only [hM.2.2, mul_one, hM.1.2]
          rw [← Finset.mul_sum, sum_toReal_pmf, mul_one]

-- A discounted series whose terms satisfy `x t + γ Φ (t + 1) ≤ Φ t` for a bounded `Φ` has sum
-- at most `Φ 0`.
private lemma tsum_le_of_step {x Φ : ℕ → ℝ} {γ R C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx : ∀ t, |x t| ≤ R) (hΦ : ∀ t, |Φ t| ≤ C) (hstep : ∀ t, x t + γ * Φ (t + 1) ≤ Φ t) :
    ∑' t, γ ^ t * x t ≤ Φ 0 := by
  have hsum : Summable fun t => γ ^ t * x t := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_left R)
      fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hx t) (pow_nonneg hγ0 t)
  have hpart : ∀ T, ∑ t ∈ range T, γ ^ t * x t + γ ^ T * Φ T ≤ Φ 0 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have h := mul_le_mul_of_nonneg_left (hstep T) (pow_nonneg hγ0 T)
      calc ∑ t ∈ range T, γ ^ t * x t + γ ^ T * x T + γ ^ (T + 1) * Φ (T + 1)
          = ∑ t ∈ range T, γ ^ t * x t + γ ^ T * (x T + γ * Φ (T + 1)) := by ring
        _ ≤ ∑ t ∈ range T, γ ^ t * x t + γ ^ T * Φ T := by linarith
        _ ≤ Φ 0 := ih
  have hlim : Tendsto (fun T => γ ^ T * Φ T) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 T)]
    exact mul_le_mul_of_nonneg_left (hΦ T) (pow_nonneg hγ0 T)
  have h := hsum.hasSum.tendsto_sum_nat.add hlim
  rw [add_zero] at h
  exact le_of_tendsto' h hpart

omit [Fintype A] [Fintype O] [Nonempty A] in
-- The next filter, against action values: one step of the filter moves the weight of the action
-- and the transition-observation probabilities onto the action values.
private lemma sum_filt_succ_mul (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) (t : ℕ)
    (h : ObsHistory A O t) (a : A) (o : O) (g : S → ℝ) :
    ∑ y, filt M b π (t + 1) (h, a, o) y * g y =
      ∑ s, filt M b π t h s * (π.actionLaw t h a).toReal *
        ∑ y, M.prob s a y * M.obs a y o * g y := by
  change ∑ y, (∑ s, filt M b π t h s * (π.actionLaw t h a).toReal * M.prob s a y *
    M.obs a y o) * g y = _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring

-- One step of the potential `Φ t = ∑ h, max_a ∑ s, filt t h s * Q (s, a)` for a fixed point
-- `Q` of the fast-informed-bound operator: reward plus discounted next potential is at most
-- the potential.
private lemma step_le {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ) {b : S → ℝ}
    (hb : ∀ s, 0 ≤ b s) (π : ObsPolicy A O) {Q : S × A → ℝ} (hQ : fibOp M γ Q = Q) (t : ℕ) :
    (∑ h, ∑ s, filt M b π t h s * ∑ a, (π.actionLaw t h a).toReal * M.reward s a) +
        γ * ∑ h : ObsHistory A O (t + 1), univ.sup' univ_nonempty
          (fun a => ∑ s, filt M b π (t + 1) h s * Q (s, a)) ≤
      ∑ h, univ.sup' univ_nonempty (fun a => ∑ s, filt M b π t h s * Q (s, a)) := by
  set G : S → A → O → ℝ := fun s a o => univ.sup' univ_nonempty
    (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a')) with hG
  have hfix : ∀ s a, Q (s, a) = M.reward s a + γ * ∑ o, G s a o := fun s a =>
    (congrFun hQ (s, a)).symm
  have hnext : ∀ h a o, univ.sup' univ_nonempty
      (fun a' => ∑ y, filt M b π (t + 1) (h, a, o) y * Q (y, a')) ≤
      ∑ s, filt M b π t h s * (π.actionLaw t h a).toReal * G s a o := by
    intro h a o
    simp only [sum_filt_succ_mul M b π t h a o]
    exact sup'_sum_le univ _ (fun s => mul_nonneg (filt_nonneg hM hb π t h s)
      ENNReal.toReal_nonneg) fun s a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a')
  change _ + γ * ∑ q : ObsHistory A O t × (A × O), _ ≤ _
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  set w : A → ℝ := fun a => (π.actionLaw t h a).toReal with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => ENNReal.toReal_nonneg
  have hw1 : ∑ a, w a = 1 := sum_toReal_pmf _
  calc (∑ s, filt M b π t h s * ∑ a, w a * M.reward s a) + γ * ∑ a, ∑ o,
        univ.sup' univ_nonempty (fun a' => ∑ y, filt M b π (t + 1) (h, a, o) y * Q (y, a'))
      ≤ (∑ s, filt M b π t h s * ∑ a, w a * M.reward s a) +
          γ * ∑ a, ∑ o, ∑ s, filt M b π t h s * w a * G s a o := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun o _ => hnext h a o) hγ)
    _ = ∑ a, w a * ∑ s, filt M b π t h s * Q (s, a) := by
        simp only [hfix, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := univ) (t := univ)
          (f := fun s a => filt M b π t h s * (w a * M.reward s a))]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => by ring
    _ ≤ ∑ a, w a * univ.sup' univ_nonempty (fun a => ∑ s, filt M b π t h s * Q (s, a)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a => ∑ s, filt M b π t h s * Q (s, a)) (mem_univ a)) (hw0 a)
    _ = univ.sup' univ_nonempty (fun a => ∑ s, filt M b π t h s * Q (s, a)) := by
        rw [← Finset.sum_mul, hw1, one_mul]

-- The blind policy that always plays `a`.
private noncomputable def blind (a : A) : ObsPolicy A O := ⟨fun _ _ => PMF.pure a⟩

omit [Nonempty A] in
-- One step of the potential `Ψ t = ∑ h, ∑ s, filt t h s * V^a s` of the blind policy: reward
-- plus discounted next potential is the potential.
private lemma blind_step {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (b : S → ℝ) (a : A) (t : ℕ) :
    (∑ h, ∑ s, filt M b (blind a) t h s *
        ∑ a', ((blind a : ObsPolicy A O).actionLaw t h a').toReal * M.reward s a') +
      γ * ∑ h : ObsHistory A O (t + 1), ∑ s, filt M b (blind a) (t + 1) h s *
        policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a) s =
      ∑ h, ∑ s, filt M b (blind a) t h s * policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a) s := by
  classical
  set V := policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a) with hVdef
  have hV : ∀ s, V s = M.reward s a + γ * ∑ y, M.prob s a y * V y := fun s =>
    (congrFun (policyBellman_policyValue hM.1 hγ0 hγ1 (fun _ => a)) s).symm
  have hδ : ∀ h (F : A → ℝ), ∑ a', ((blind a : ObsPolicy A O).actionLaw t h a').toReal * F a' =
      F a := by
    intro h F
    have : ∀ a', ((blind a : ObsPolicy A O).actionLaw t h a').toReal = if a' = a then 1 else 0 :=
      fun a' => by
        simp only [blind, PMF.pure_apply]
        split_ifs <;> simp
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  change _ + γ * ∑ q : ObsHistory A O t × (A × O), _ = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [sum_filt_succ_mul M b (blind a) t h]
  have h1 : ∀ s, ∑ a', ((blind a : ObsPolicy A O).actionLaw t h a').toReal * M.reward s a' =
      M.reward s a := fun s => hδ h (M.reward s)
  have h2 : ∑ a', ∑ o, ∑ s, filt M b (blind a) t h s *
      ((blind a : ObsPolicy A O).actionLaw t h a').toReal *
        ∑ y, M.prob s a' y * M.obs a' y o * V y =
      ∑ o, ∑ s, filt M b (blind a) t h s * ∑ y, M.prob s a y * M.obs a y o * V y := by
    rw [← hδ h (fun a' => ∑ o, ∑ s, filt M b (blind a) t h s *
      ∑ y, M.prob s a' y * M.obs a' y o * V y)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun y _ => by ring
  simp only [h1, h2]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hV s]
  have : ∑ o, ∑ y, M.prob s a y * M.obs a y o * V y = ∑ y, M.prob s a y * V y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2.2 a y, mul_one]
  rw [← Finset.mul_sum, this]
  ring

omit [Fintype S] in
-- A maximum of terms bounded in absolute value by `c` is bounded by `c`.
private lemma abs_sup'_le {f : A → ℝ} {c : ℝ} (h : ∀ a, |f a| ≤ c) :
    |univ.sup' univ_nonempty f| ≤ c := by
  rw [abs_le]
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨?_, Finset.sup'_le _ _ fun a _ => (abs_le.1 (h a)).2⟩
  have : f a ≤ univ.sup' univ_nonempty f := Finset.le_sup' f (mem_univ a)
  linarith [(abs_le.1 (h a)).1]

omit [Fintype A] [Nonempty A] in
-- A combination with nonnegative weights of terms bounded by `c` is bounded by `c` times the
-- total weight.
private lemma abs_sum_mul_le {ι : Type*} [Fintype ι] {w g : ι → ℝ} {c : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, |g i| ≤ c) : |∑ i, w i * g i| ≤ (∑ i, w i) * c := by
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hg i) (hw i)

/-- **Bounds on the value of a partially observable process.** Let $M$ be a partially observable
Markov decision process with a finite set $S$ of states, a nonempty finite set $A$ of actions and a
finite set of observations: real rewards $r(s, a)$, transition probabilities $P(s, a, y)$, and
probabilities $q(a, y, o)$ of the observation $o$ after the action $a$ leads to the state $y$,
nonnegative and summing to one over $y$ and over $o$ respectively. Let $0 \le \gamma < 1$. A policy
$\pi$ chooses each action with probabilities that depend only on the past actions and observations.
For weights $b \ge 0$, let $V^\pi(b) = \sum_s b(s)\sum_{t \ge 0}\gamma^t \, \mathbb
E_s^\pi[r(s_t,a_t)]$, where the expectation starts from state $s$ under $\pi$. The weights need not
sum to one. Let $V^*$ and $Q^*$ be the optimal values and the optimal action values of the Markov
decision process with rewards $r$ and transitions $P$, and $V^a$ the value in that process of always
playing the action $a$.

Then there is exactly one $Q_F : S \times A \to \mathbb R$ such that
$$Q_F(s, a) = r(s, a) + \gamma \sum_o \max_{a'} \sum_y P(s, a, y) \, q(a, y, o) \, Q_F(y, a')$$
for all $s$ and $a$. For all weights $b \ge 0$ on the states,
$$\max_a \sum_s b(s) V^a(s) \le \sup_\pi V^\pi(b) \le \max_a \sum_s b(s) Q_F(s, a)
\le \max_a \sum_s b(s) Q^*(s, a) \le \sum_s b(s) V^*(s),$$
the policy that always plays $a$ has value $\sum_s b(s) V^a(s)$, and every policy $\pi$ has
$V^\pi(b) \le \max_a \sum_s b(s) Q_F(s, a)$.

Source: M. Hauskrecht, *Value-Function Approximations for Partially Observable Markov Decision
Processes*, Journal of Artificial Intelligence Research 13, 33–94, 2000 (read). His Theorem 9
orders the exact, fast-informed-bound, QMDP and MDP updates of a value function on beliefs, and
he notes that the order passes to their fixed points through his Theorem 6; Section 4.2 defines
the fast informed bound and Section 4.1.2 the QMDP bound. Section 4.4 gives the lower bound by the
value of a fixed finite-state strategy, which is the average over the states of the values from each
state (his Theorem 5); always playing $a$ is the case of one memory state. The QMDP values are from
M. L. Littman, A. R. Cassandra and L. P. Kaelbling, *Learning policies for partially observable
environments: Scaling up*, Machine Learning Proceedings 1995, 362–370, Section 3.2 (read). The proof
here works on trajectories, without beliefs, and allows any weights $b \ge 0$. -/
theorem POMDP.discountedValue_bounds {M : POMDP S A O ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∃! Q : S × A → ℝ, ∀ s a, Q (s, a) = M.reward s a + γ * ∑ o, univ.sup' univ_nonempty
      (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a'))) ∧
    ∀ Q : S × A → ℝ, (∀ s a, Q (s, a) = M.reward s a + γ * ∑ o, univ.sup' univ_nonempty
      (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a'))) →
    ∀ b : S → ℝ, (∀ s, 0 ≤ b s) →
      (∀ a : A, M.discountedValue b ⟨fun _ _ => PMF.pure a⟩ γ =
        ∑ s, b s * policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a) s) ∧
      (∀ π : ObsPolicy A O, M.discountedValue b π γ ≤
        univ.sup' univ_nonempty fun a => ∑ s, b s * Q (s, a)) ∧
      univ.sup' univ_nonempty (fun a => ∑ s, b s * policyValue M.toMDP γ hM.1 hγ0 hγ1
        (fun _ => a) s) ≤ ⨆ π : ObsPolicy A O, M.discountedValue b π γ ∧
      (⨆ π : ObsPolicy A O, M.discountedValue b π γ) ≤
        univ.sup' univ_nonempty (fun a => ∑ s, b s * Q (s, a)) ∧
      univ.sup' univ_nonempty (fun a => ∑ s, b s * Q (s, a)) ≤
        univ.sup' univ_nonempty (fun a => ∑ s, b s * optimalQ M.toMDP γ hM.1 hγ0 hγ1 (s, a)) ∧
      univ.sup' univ_nonempty (fun a => ∑ s, b s * optimalQ M.toMDP γ hM.1 hγ0 hγ1 (s, a)) ≤
        ∑ s, b s * optimalValue M.toMDP γ hM.1 hγ0 hγ1 s := by
  have hc := fibOp_contracting hM hγ0 hγ1
  have hiff : ∀ Q : S × A → ℝ, (∀ s a, Q (s, a) = M.reward s a + γ * ∑ o, univ.sup'
      univ_nonempty (fun a' => ∑ y, M.prob s a y * M.obs a y o * Q (y, a'))) ↔
      fibOp M γ Q = Q := fun Q =>
    ⟨fun h => funext fun p => (h p.1 p.2).symm, fun h s a => (congrFun h (s, a)).symm⟩
  refine ⟨⟨ContractingWith.fixedPoint _ hc, (hiff _).2 (ContractingWith.fixedPoint_isFixedPt hc),
    fun Q hQ => ContractingWith.fixedPoint_unique hc ((hiff Q).1 hQ)⟩, fun Q hQeq b hb => ?_⟩
  have hQ := (hiff Q).1 hQeq
  set B := ∑ s, b s
  set R := ∑ p : S × A, |M.reward p.1 p.2|
  have hR : ∀ s a, |M.reward s a| ≤ R := fun s a =>
    Finset.single_le_sum (f := fun p : S × A => |M.reward p.1 p.2|) (fun _ _ => abs_nonneg _)
      (mem_univ (s, a))
  -- the expected reward of step `t`
  have hx : ∀ (π : ObsPolicy A O) t, |∑ τ : Trajectory S A O (t + 1), M.weight b π (t + 1) τ *
      M.reward (Trajectory.stateAt (t + 1) τ (Fin.last t))
        (Trajectory.actionAt (t + 1) τ (Fin.last t))| ≤ B * R := by
    intro π t
    have hB : B = ∑ h, ∑ s, filt M b π t h s := (sum_filt hM b π t).symm
    rw [sum_weight_reward hM b π t, hB]
    simp only [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    refine (abs_sum_mul_le (filt_nonneg hM hb π t h) fun s => ?_).trans_eq (Finset.sum_mul _ _ _)
    calc |∑ a, (π.actionLaw t h a).toReal * M.reward s a|
        ≤ (∑ a, (π.actionLaw t h a).toReal) * R :=
          abs_sum_mul_le (fun a => ENNReal.toReal_nonneg) fun a => hR s a
      _ = R := by rw [sum_toReal_pmf, one_mul]
  -- the upper bound for every policy
  have hupper : ∀ π : ObsPolicy A O, M.discountedValue b π γ ≤
      univ.sup' univ_nonempty fun a => ∑ s, b s * Q (s, a) := by
    intro π
    set C := ∑ p : S × A, |Q p|
    have hC : ∀ p, |Q p| ≤ C := fun p =>
      Finset.single_le_sum (f := fun p => |Q p|) (fun _ _ => abs_nonneg _) (mem_univ p)
    have h := tsum_le_of_step hγ0 hγ1 (x := fun t => ∑ τ : Trajectory S A O (t + 1),
        M.weight b π (t + 1) τ * M.reward (Trajectory.stateAt (t + 1) τ (Fin.last t))
          (Trajectory.actionAt (t + 1) τ (Fin.last t)))
      (Φ := fun t => ∑ h, univ.sup' univ_nonempty (fun a => ∑ s, filt M b π t h s * Q (s, a)))
      (R := B * R) (C := B * C) (hx π) (fun t => by
        have hB : B = ∑ h, ∑ s, filt M b π t h s := (sum_filt hM b π t).symm
        rw [hB, Finset.sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        exact abs_sup'_le fun a => abs_sum_mul_le (filt_nonneg hM hb π t h) fun s => hC _)
      (fun t => by
        rw [sum_weight_reward hM b π t]
        exact step_le hM hγ0 hb π hQ t)
    change ∑' t, γ ^ t * _ ≤ _
    refine h.trans_eq ?_
    change ∑ h : PUnit, _ = _
    simp [filt]
  have hne : Nonempty (ObsPolicy A O) := ⟨blind (Classical.arbitrary A)⟩
  have hbdd : BddAbove (Set.range fun π : ObsPolicy A O => M.discountedValue b π γ) :=
    ⟨_, by rintro _ ⟨π, rfl⟩; exact hupper π⟩
  -- the blind policies
  have hblind : ∀ a : A, M.discountedValue b ⟨fun _ _ => PMF.pure a⟩ γ =
      ∑ s, b s * policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a) s := by
    intro a
    set V := policyValue M.toMDP γ hM.1 hγ0 hγ1 (fun _ => a)
    set C := ∑ s, |V s|
    have hC : ∀ s, |V s| ≤ C := fun s =>
      Finset.single_le_sum (f := fun s => |V s|) (fun _ _ => abs_nonneg _) (mem_univ s)
    set x : ℕ → ℝ := fun t => ∑ τ : Trajectory S A O (t + 1), M.weight b (blind a) (t + 1) τ *
      M.reward (Trajectory.stateAt (t + 1) τ (Fin.last t))
        (Trajectory.actionAt (t + 1) τ (Fin.last t)) with hxdef
    set Ψ : ℕ → ℝ := fun t => ∑ h, ∑ s, filt M b (blind a) t h s * V s with hΨ
    have hΨb : ∀ t, |Ψ t| ≤ B * C := fun t => by
      simp only [hΨ]
      have hB : B = ∑ h, ∑ s, filt M b (blind a) t h s := (sum_filt hM b (blind a) t).symm
      rw [hB, Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
      exact abs_sum_mul_le (filt_nonneg hM hb (blind a) t h) hC
    have hstep : ∀ t, x t + γ * Ψ (t + 1) = Ψ t := fun t => by
      simp only [hxdef, hΨ]
      rw [sum_weight_reward hM b (blind a) t]
      exact blind_step hM hγ0 hγ1 b a t
    have h1 := tsum_le_of_step hγ0 hγ1 (x := x) (Φ := Ψ) (hx (blind a)) hΨb
      fun t => (hstep t).le
    have h2 := tsum_le_of_step hγ0 hγ1 (x := fun t => -x t) (Φ := fun t => -Ψ t)
      (fun t => by rw [abs_neg]; exact hx (blind a) t) (fun t => by rw [abs_neg]; exact hΨb t)
      fun t => by linarith [hstep t]
    have hΨ0 : Ψ 0 = ∑ s, b s * V s := by
      simp only [hΨ]
      change ∑ h : PUnit, _ = _
      simp [filt]
    simp only [mul_neg, tsum_neg] at h2
    change ∑' t, γ ^ t * x t = _
    rw [← hΨ0]
    linarith
  refine ⟨hblind, hupper, ?_, ciSup_le hupper, ?_, ?_⟩
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [← hblind a]
    exact le_ciSup hbdd _
  · have hle := le_optimalQ_of_fibOp_eq hM hγ0 hγ1 hQ
    exact Finset.sup'_mono_fun fun a _ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hle (s, a)) (hb s)
  · refine Finset.sup'_le _ _ fun a _ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left ?_ (hb s)
    rw [optimalQ_eq_qValue hM.1 hγ0 hγ1 s a]
    calc qValue M.toMDP γ (optimalValue M.toMDP γ hM.1 hγ0 hγ1) s a
        ≤ bellman M.toMDP γ (optimalValue M.toMDP γ hM.1 hγ0 hγ1) s :=
          Finset.le_sup' (fun a => qValue M.toMDP γ (optimalValue M.toMDP γ hM.1 hγ0 hγ1) s a)
            (mem_univ a)
      _ = optimalValue M.toMDP γ hM.1 hγ0 hγ1 s :=
          congrFun (bellman_optimalValue hM.1 hγ0 hγ1) s

end Cslib.Algorithms.Lean.MarkovDecision
