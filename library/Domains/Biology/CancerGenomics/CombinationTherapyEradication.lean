/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CombinationTherapyResistance
import Domains.Biology.Dynamics.StochasticCRNRegeneration
import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Eradication of a lesion under combination therapy

For parameters satisfying `p.IsValid`, with probability one the jump chain reaches an empty lesion
if and only if fully resistant cells are absent from some step onward.

## References

* [I. Bozic et al., *Evolutionary dynamics of cancer in response to targeted combination therapy*
  (Results, following Eq. (1); Materials and methods, Model)][bozic2013combination]. The quotation
  in the theorem's source note is from this article (CC BY 3.0).
-/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.CombinationTherapyResistance
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Probability.Process
open scoped ENNReal

namespace WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted

variable {k : ℕ}

-- Sum against the two possible changes in size. Unoccupied parent types contribute zero,
-- even when their per-cell rates differ from those of the occupied types.
private lemma sum_rate_total {p : Params k} (hp : p.IsValid) (z : State k) {b d : ℝ}
    (h : ∀ σ, z.1 σ ≠ 0 → birthRate p z.2 σ = b ∧ deathRate p z.2 σ = d)
    (f : ℕ → ℝ) :
    ∑ e, rate p e z * f (total (afterEvent p e z)) =
      (total z : ℝ) * (d * f (total z - 1) + b * f (total z + 1)) := by
  have size (σ : CellType k) (v : ℕ) :
      (∑ τ, Function.update z.1 σ v τ) + z.1 σ = v + total z := by
    rw [Finset.sum_update_of_mem (mem_univ σ), Finset.sdiff_singleton_eq_erase, total,
      ← Finset.sum_erase_add univ z.1 (mem_univ σ)]
    omega
  rw [Fintype.sum_prod_type, total, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.sum_option]
  by_cases hz : z.1 σ = 0
  · simp [rate_death hp, rate_division hp, hz]
  obtain ⟨hb, hd⟩ := h σ hz
  have hdeath : total (afterEvent p (σ, none) z) = total z - 1 := by
    change (∑ τ, Function.update z.1 σ (z.1 σ - 1) τ) = _
    have := size σ (z.1 σ - 1)
    omega
  have hbirth (A : CellType k) : total (afterEvent p (σ, some A) z) = total z + 1 := by
    change (∑ τ, Function.update z.1 (σ ∪ A) (z.1 (σ ∪ A) + 1) τ) = _
    have := size (σ ∪ A) (z.1 (σ ∪ A) + 1)
    omega
  simp only [rate_death hp, rate_division hp, hb, hd, hdeath, hbirth, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_mutProb, mul_one]
  unfold total
  ring

private def stays (A : Set (State k)) (z : State k) : Set (ℕ → (State k → State k) × ℝ) :=
  {ω | ∀ n, ctmcJumpChain z ω n ∈ A}

private lemma measurableSet_stays (A : Set (State k)) (z : State k) :
    MeasurableSet (stays A z) := by
  rw [stays, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  exact measurable_jumpChain z n (Set.to_countable A).measurableSet

-- A path stays in A from z ∈ A if and only if its tail stays there from its first jump target.
private lemma stays_step (p : Params k) {A : Set (State k)} {z : State k} (hz : z ∈ A)
    (hT : 0 < EventJumpHold.totalRate (rate p) z) :
    (inputLaw p).real (stays A z) = ∑ e, rate p e z / EventJumpHold.totalRate (rate p) z *
      (inputLaw p).real (stays A (afterEvent p e z)) := by
  let K := EventJumpHold.jumpPMF (rate p) (afterEvent p) (rate_nonneg p)
  let H := fun y => inputLaw p (stays A y)
  have h := lintegral_comp_first K z (F := fun y => (stays A y).indicator 1)
    (fun y => measurable_one.indicator (measurableSet_stays A y))
  simp only [lintegral_indicator_one (measurableSet_stays A _)] at h
  have heq : H z = (K z).expectENN H := by
    change _ = ∑' y, K z y * JumpHold.inputMeasure K (stays A y)
    rw [← h]
    change JumpHold.inputMeasure K (stays A z) = _
    rw [← lintegral_indicator_one (measurableSet_stays A z)]
    refine lintegral_congr fun ω => ?_
    have hmem : ω ∈ stays A z ↔ ctmcShift 1 ω ∈ stays A ((ω 0).1 z) := by
      change (∀ n, ctmcJumpChain z ω n ∈ A) ↔ _
      constructor
      · exact fun h n => JumpHold.ctmcJumpChain_succ_eq z ω n ▸ h (n + 1)
      · intro h n
        cases n with
        | zero => exact hz
        | succ n => simpa only [JumpHold.ctmcJumpChain_succ_eq] using h n
    by_cases hω : ω ∈ stays A z <;> simp [hω, ← hmem]
  simp only [K, EventJumpHold.jumpPMF, dite_eq_right hT.ne', PMF.expectENN_map,
    PMF.expectENN_eq_sum, EventJumpHold.eventPMF, PMF.ofFintype_apply, Function.comp_apply] at heq
  have : IsProbabilityMeasure (inputLaw p) := inferInstanceAs (IsProbabilityMeasure
    (JumpHold.inputMeasure K))
  simpa only [Measure.real, ENNReal.toReal_sum (fun e _ => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul, H,
    ENNReal.toReal_ofReal (div_nonneg (rate_nonneg p _ _) hT.le)] using congrArg ENNReal.toReal heq

-- The size marginal has constant birth and death probabilities as long as all occupied
-- types have the same two rates.
private lemma mean_size {p : Params k} (hp : p.IsValid) {z : State k} (hz : 0 < total z)
    {b d : ℝ} (hbd : 0 < b + d)
    (h : ∀ σ, z.1 σ ≠ 0 → birthRate p z.2 σ = b ∧ deathRate p z.2 σ = d) (f : ℕ → ℝ) :
    0 < EventJumpHold.totalRate (rate p) z ∧
      ∑ e, rate p e z / EventJumpHold.totalRate (rate p) z * f (total (afterEvent p e z)) =
        (d * f (total z - 1) + b * f (total z + 1)) / (b + d) := by
  have ht : EventJumpHold.totalRate (rate p) z = (total z : ℝ) * (b + d) := by
    simpa only [EventJumpHold.totalRate, mul_one, add_comm d b] using
      sum_rate_total hp z h (fun _ => 1)
  have hz' : (0 : ℝ) < total z := by exact_mod_cast hz
  refine ⟨ht ▸ mul_pos hz' hbd, ?_⟩
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, sum_rate_total hp z h f, ht]
  exact mul_div_mul_left _ _ hz'.ne'

-- If the mean of a nonnegative potential drops by c at each step inside A, the chance H
-- of staying there satisfies n * c * H ≤ V for every n, hence vanishes.
private lemma ae_exit_of_drift (p : Params k) (A : Set (State k)) (V : State k → ℝ)
    (hV : ∀ z, 0 ≤ V z) {c : ℝ} (hc : 0 < c)
    (hd : ∀ z ∈ A, 0 < EventJumpHold.totalRate (rate p) z ∧
      ∑ e, rate p e z / EventJumpHold.totalRate (rate p) z * V (afterEvent p e z) ≤ V z - c)
    (z : State k) : ∀ᵐ ω ∂inputLaw p, ¬ ∀ n, ctmcJumpChain z ω n ∈ A := by
  have : IsProbabilityMeasure (inputLaw p) := by unfold inputLaw; infer_instance
  let H (y : State k) := (inputLaw p).real (stays A y)
  have bound (n : ℕ) (y : State k) : (n : ℝ) * c * H y ≤ V y := by
    induction n generalizing y with
    | zero => simpa using hV y
    | succ n ih =>
      by_cases hy : y ∈ A
      · obtain ⟨hT, hmean⟩ := hd y hy
        let w (e : Event k) := rate p e y / EventJumpHold.totalRate (rate p) y
        have hstep : H y = ∑ e, w e * H (afterEvent p e y) := stays_step p hy hT
        have hle : (n : ℝ) * c * H y ≤ V y - c := by
          rw [hstep, Finset.mul_sum]
          apply le_trans _ hmean
          apply Finset.sum_le_sum
          intro e _
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih _) (div_nonneg (rate_nonneg p e y) hT.le)
        have h1 : H y ≤ 1 := measureReal_le_one
        rw [Nat.cast_succ, add_mul, one_mul, add_mul]
        linarith [mul_le_mul_of_nonneg_left h1 hc.le]
      · have hempty : stays A y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hy (h 0)
        simpa [H, hempty] using hV y
  have hzero : H z = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (V z / (c * H z))
    rw [div_lt_iff₀ (mul_pos hc hpos), ← mul_assoc] at hn
    exact hn.not_ge (bound n z)
  rw [ae_iff]
  change inputLaw p {ω | ¬ ¬ ∀ n, ctmcJumpChain z ω n ∈ A} = 0
  simpa only [not_not, stays] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero

-- Before treatment the distance to the threshold has negative drift while the lesion is alive.
private def before (p : Params k) : Set (State k) :=
  {z | 0 < total z ∧ total z < p.M ∧ z.2 = false}

private lemma ae_exit_before {p : Params k} (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p, ¬ ∀ n, ctmcJumpChain (initial p.M) ω n ∈ before p := by
  let f (i : ℕ) : ℝ := (p.M - i : ℕ)
  have hbd : 0 < p.b + p.d := by linarith [hp.d_pos, hp.d_lt_b]
  apply ae_exit_of_drift p (before p) (fun z => f (total z)) (fun _ => Nat.cast_nonneg _)
    (div_pos (sub_pos.mpr hp.d_lt_b) hbd)
  rintro z ⟨hz, hM, ht⟩
  obtain ⟨hT, he⟩ := mean_size hp hz hbd (fun σ _ => by simp [birthRate, deathRate, ht]) f
  refine ⟨hT, he.le.trans ?_⟩
  have h₁ : f (total z - 1) = f (total z) + 1 := by
    dsimp [f]
    exact_mod_cast (show p.M - (total z - 1) = p.M - total z + 1 by omega)
  have h₂ : f (total z + 1) = f (total z) - 1 := by
    have hnat : p.M - (total z + 1) + 1 = p.M - total z := by omega
    have : f (total z + 1) + 1 = f (total z) := by
      dsimp [f]
      exact_mod_cast hnat
    linarith
  rw [h₁, h₂, le_sub_iff_add_le, ← add_div, div_le_iff₀ hbd]
  exact le_of_eq (by ring)

private def sensitive : Set (State k) := {z | 0 < total z ∧ z.2 = true ∧ z.1 univ = 0}

-- With treatment on and no fully resistant cells, size itself has negative drift.
private lemma ae_exit_sensitive {p : Params k} (hp : p.IsValid) (z : State k) :
    ∀ᵐ ω ∂inputLaw p, ¬ ∀ n, ctmcJumpChain z ω n ∈ sensitive := by
  have hbd : 0 < p.b' + p.d' := by linarith [hp.treat_pos, hp.treat_lt]
  apply ae_exit_of_drift p sensitive (fun y => (total y : ℝ)) (fun _ => Nat.cast_nonneg _)
    (div_pos (sub_pos.mpr hp.treat_lt) hbd)
  rintro y ⟨hy, ht, hr⟩
  have rates (σ : CellType k) (hσ : y.1 σ ≠ 0) :
      birthRate p y.2 σ = p.b' ∧ deathRate p y.2 σ = p.d' := by
    have hne : σ ≠ univ := fun h => hσ (h ▸ hr)
    simp [birthRate, deathRate, ht, hne]
  obtain ⟨hT, he⟩ := mean_size hp hy hbd rates (fun i => (i : ℝ))
  refine ⟨hT, he.le.trans ?_⟩
  rw [Nat.cast_sub hy, Nat.cast_one, Nat.cast_add_one, le_sub_iff_add_le, ← add_div,
    div_le_iff₀ hbd]
  exact le_of_eq (by ring)

-- Apply the exit result simultaneously to every deterministic tail and starting state.
private lemma ae_no_sensitive_tail {p : Params k} (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p, ∀ n, ¬ ∀ j, ctmcJumpChain (initial p.M) ω (n + j) ∈ sensitive := by
  refine ae_all_iff.mpr fun n => ?_
  have hmap : (inputLaw p).map (ctmcShift n) = inputLaw p :=
    ctmc_map_shift_infinitePi _ n
  have h : ∀ᵐ ω ∂(inputLaw p).map (ctmcShift n),
      ∀ z, ¬ ∀ j, ctmcJumpChain z ω j ∈ sensitive := by
    rw [hmap]
    exact ae_all_iff.mpr (ae_exit_sensitive hp)
  filter_upwards [ae_of_ae_map (measurable_ctmcShift_pi n).aemeasurable h] with ω hω
  simpa only [ctmcJumpChain_shift] using hω (ctmcJumpChain (initial p.M) ω n)

-- A surviving untreated path cannot jump over M: it starts at one and gains at most one per step.
private lemma ae_hit_zero_or_threshold {p : Params k} (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p, (∃ n, total (ctmcJumpChain (initial p.M) ω n) = 0) ∨
      ∃ n, total (ctmcJumpChain (initial p.M) ω n) = p.M := by
  filter_upwards [ae_exit_before hp, ae_total_afterEvent hp, ae_treated_iff p] with ω hexit hstep ht
  by_contra! h
  obtain ⟨hlive, hmiss⟩ := h
  apply hexit
  intro n
  have hlt (j : ℕ) : total (ctmcJumpChain (initial p.M) ω j) < p.M := by
    induction j with
    | zero =>
      have h₀ : total (ctmcJumpChain (initial p.M) ω 0) = 1 := by
        simp [ctmcJumpChain, initial, mark, total, Finset.sum_pi_single']
      have := hmiss 0
      have := hp.M_pos
      omega
    | succ j ih =>
      have := (hstep (initial p.M) j).2 (hlive j)
      have := hmiss (j + 1)
      omega
  exact ⟨Nat.pos_of_ne_zero (hlive n), hlt n, Bool.eq_false_iff.mpr fun hh => by
    obtain ⟨j, _, hj⟩ := (ht n).mp hh
    exact hmiss j hj⟩

/-- **Eradication happens exactly when no fully resistant cell remains.** Let `p` be parameters
satisfying `Params.IsValid`: `0 < u`, `0 < d < b`, `0 < b' < d'`, `0 < M`, and
`u * ∑_{A ≠ ∅} n A ≤ 1`. Then, almost surely under `inputLaw p`, the jump chain started from
`initial p.M` reaches the empty lesion at some step if and only if, from some step on, it has no
cell of type `univ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results, text after Equation (1) ("The therapy is successful if there is no resistant lineage
arising"), with the model of Materials and methods, "Model". -/
public theorem ae_eradicated_iff {k : ℕ} (p : Params k) (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p,
      (∃ n, total (ctmcJumpChain (initial p.M) ω n) = 0) ↔
        ∃ n, ∀ m ≥ n, (ctmcJumpChain (initial p.M) ω m).1 univ = 0 := by
  filter_upwards [ae_total_afterEvent hp, ae_hit_zero_or_threshold hp, ae_treated_iff p,
    ae_no_sensitive_tail hp] with ω hstep hhit ht htail
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun m hm => ?_⟩
    have hzero : total (ctmcJumpChain (initial p.M) ω m) = 0 := by
      induction m, hm using Nat.le_induction with
      | base => exact hn
      | succ m _ ih => rwa [(hstep _ m).1 ih]
    exact (Finset.sum_eq_zero_iff.mp hzero) univ (mem_univ _)
  · rintro ⟨n, hn⟩
    by_contra! hlive
    obtain ⟨t, hM⟩ := hhit.resolve_left (fun ⟨j, hj⟩ => hlive j hj)
    apply htail (max n t)
    intro j
    exact ⟨Nat.pos_of_ne_zero (hlive _), (ht _).mpr ⟨t, by omega, hM⟩, hn _ (by omega)⟩

end WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted
