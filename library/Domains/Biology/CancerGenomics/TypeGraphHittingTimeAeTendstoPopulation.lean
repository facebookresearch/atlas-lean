/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TypeGraphHittingTime
import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.SubmartingaleConvergence
import Mathlib.Tactic.Positivity

/-!
# Almost sure growth of non-target populations

Suppose the target is a sink in a finite acyclic type graph. Among non-target types,
the root has positive fitness strictly greater than the fitness of every other type
in that set. Starting from root cells alone, discount each population by the factor
`exp (-λ * t)`, where `λ` is the root fitness. Almost surely, each discounted
non-target population converges to its growth amplitude times the same random variable.
This variable has the binomial–Erlang law.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.TypeGraphHittingTime

open scoped NNReal ENNReal

section

open Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable abbrev kernel (M : Model V) :=
  EventJumpHold.jumpPMF M.eventRate eventSucc M.eventRate_nonneg

private noncomputable abbrev clockRate (M : Model V) := EventJumpHold.holdRate M.eventRate

private lemma support_event (M : Model V) {n m : V → ℕ} (hm : m ∈ (kernel M n).support) :
    m = n ∨ ∃ e, eventSucc e n = m ∧ 0 < M.eventRate e n := by
  by_cases h : EventJumpHold.totalRate M.eventRate n = 0
  · left
    change m ∈ (EventJumpHold.jumpPMF M.eventRate eventSucc M.eventRate_nonneg n).support at hm
    rwa [EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h,
      PMF.mem_support_pure_iff] at hm
  · right
    change m ∈ (EventJumpHold.jumpPMF M.eventRate eventSucc M.eventRate_nonneg n).support at hm
    rw [EventJumpHold.jumpPMF, dite_eq_right h, PMF.mem_support_map_iff] at hm
    obtain ⟨e, he, rfl⟩ := hm
    rw [PMF.mem_support_iff, EventJumpHold.eventPMF, PMF.ofFintype_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le] at he
    have hq : 0 ≤ EventJumpHold.totalRate M.eventRate n := sum_nonneg fun e _ =>
      M.eventRate_nonneg e n
    exact ⟨e, rfl, (div_pos_iff_of_pos_right (lt_of_le_of_ne hq (Ne.symm h))).mp he⟩

private def totalCells (n : V → ℕ) : ℕ := ∑ x, n x

private lemma sum_update_le (n : V → ℕ) (x : V) {k : ℕ} (hk : k ≤ n x + 1) :
    totalCells (Function.update n x k) ≤ totalCells n + 1 := by
  have hx : x ∈ (univ : Finset V) := mem_univ x
  unfold totalCells
  rw [← Finset.sum_erase_add _ (Function.update n x k) hx, ← Finset.sum_erase_add _ n hx]
  have he : ∑ i ∈ univ.erase x, Function.update n x k i = ∑ i ∈ univ.erase x, n i :=
    sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) k n
  rw [he, Function.update_self, add_assoc]
  exact Nat.add_le_add_left hk _

private lemma totalCells_le_of_support (M : Model V) {n m : V → ℕ}
    (hm : m ∈ (kernel M n).support) : totalCells m ≤ totalCells n + 1 := by
  rcases support_event M hm with rfl | ⟨e, rfl, _⟩
  · omega
  · rcases e with x | x | ⟨x, y⟩ <;> exact sum_update_le _ _ (by omega)

open scoped Classical in
omit [DecidableEq V] in
private lemma totalRate_bound (M : Model V) (n : V → ℕ) :
    EventJumpHold.totalRate M.eventRate n ≤
      (∑ e : Event V, M.eventRate e (fun _ => 1)) * (totalCells n : ℝ) := by
  rw [EventJumpHold.totalRate, sum_mul]
  have hc (x : V) : (n x : ℝ) ≤ (totalCells n : ℝ) := by
    exact_mod_cast single_le_sum (f := n) (fun x _ => Nat.zero_le (n x)) (mem_univ x)
  refine sum_le_sum fun e _ => ?_
  rcases e with x | x | ⟨x, y⟩
  · simpa [Model.eventRate] using mul_le_mul_of_nonneg_left (hc x) (M.birth x).coe_nonneg
  · simpa [Model.eventRate] using mul_le_mul_of_nonneg_left (hc x) (M.death x).coe_nonneg
  · by_cases h : M.graph.Adj x y
    · simpa [Model.eventRate, h] using
        mul_le_mul_of_nonneg_left (hc x) (M.trans x y).coe_nonneg
    · simp [Model.eventRate, h]

/-- The event times of the type-graph process almost surely diverge. -/
private theorem ae_tendsto_jumpTime {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (z : ℕ) :
    ∀ᵐ ω ∂M.inputMeasure,
      Tendsto (JumpHold.jumpTime (EventJumpHold.holdRate M.eventRate) (M.initialState z) ω)
        atTop atTop := by
  let c : ℝ := 1 + ∑ e : Event V, M.eventRate e (fun _ => 1)
  let L : (V → ℕ) → ℝ≥0 := fun n => (totalCells n + 1 : ℕ)
  have hc : 0 ≤ c := add_nonneg zero_le_one (sum_nonneg fun e _ => M.eventRate_nonneg e _)
  have hq (n : V → ℕ) : 0 < clockRate M n :=
    EventJumpHold.holdRate_pos M.eventRate M.eventRate_nonneg n
  have hb (n : V → ℕ) : clockRate M n ≤ c * (L n : ℝ) := by
    have hsum : 0 ≤ ∑ e : Event V, M.eventRate e (fun _ => 1) :=
      sum_nonneg fun e _ => M.eventRate_nonneg e _
    have hn : 0 ≤ (totalCells n : ℝ) := Nat.cast_nonneg _
    have hL : (L n : ℝ) = (totalCells n : ℝ) + 1 := by
      change ((↑(totalCells n + 1) : ℝ≥0) : ℝ) = _
      norm_cast
    simp only [clockRate, EventJumpHold.holdRate, hL, c]
    split_ifs
    · nlinarith [mul_nonneg hsum hn]
    · nlinarith [totalRate_bound M n, mul_nonneg hsum hn]
  change ∀ᵐ ω ∂JumpHold.inputMeasure (kernel M),
    Tendsto (JumpHold.jumpTime (clockRate M) (M.initialState z) ω) atTop atTop
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := L) hq hc ?_ ?_ _
  · intro n
    have hV : ∫⁻ m, (L m : ℝ≥0∞) ∂(kernel M n).toMeasure ≤ (L n : ℝ≥0∞) + 1 := by
      calc
        _ ≤ ∫⁻ _, (L n : ℝ≥0∞) + 1 ∂(kernel M n).toMeasure := by
          apply lintegral_mono_ae
          have hs : ∀ᵐ m ∂(kernel M n).toMeasure, m ∈ (kernel M n).support := by
            rw [ae_iff]
            exact (PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete).compl).2
              disjoint_compl_right
          filter_upwards [hs] with m hm
          simp only [L, ENNReal.coe_natCast, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add]
          exact_mod_cast Nat.add_le_add_right (totalCells_le_of_support M hm) 1
        _ = _ := by simp
    refine (mul_le_mul_right hV _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (L n).coe_nonneg zero_le_one,
      ← ENNReal.ofReal_mul (hq n).le, ← ENNReal.ofReal_mul (add_nonneg (hq n).le hc)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hb n])
  · intro m
    refine ⟨c * (m : ℝ), fun n hn => (hb n).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hn.le) hc

private lemma exists_holdingInterval {S : Type*} (q : S → ℝ) (a : S)
    (ω : ℕ → (S → S) × ℝ) (hT : Tendsto (JumpHold.jumpTime q a ω) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ k, JumpHold.jumpTime q a ω k ≤ t ∧ t < JumpHold.jumpTime q a ω (k + 1) := by
  classical
  let hex : ∃ k, t < JumpHold.jumpTime q a ω k := (hT.eventually_gt_atTop t).exists
  have hs := Nat.find_spec hex
  cases hk : Nat.find hex with
  | zero =>
    rw [hk] at hs
    exact (not_lt_of_ge ht (by simpa [JumpHold.jumpTime] using hs)).elim
  | succ k =>
    refine ⟨k, le_of_not_gt fun h => ?_, hk ▸ hs⟩
    have hmin := Nat.find_min' hex h
    rw [hk] at hmin
    omega

private def rootReachable (M : Model V) (x : V) : Prop :=
  x = M.root ∨ Relation.TransGen M.graph.Adj M.root x

omit [Fintype V] [DecidableEq V] in
private lemma rootReachable_of_edge {M : Model V} {x y : V}
    (hx : rootReachable M x) (hxy : M.graph.Adj x y) : rootReachable M y := by
  rcases hx with rfl | hx
  · exact Or.inr (Relation.TransGen.single hxy)
  · exact Or.inr (Relation.TransGen.tail hx hxy)

open scoped Classical in
private lemma support_unreachable (M : Model V) {n m : V → ℕ}
    (hm : m ∈ (kernel M n).support) (hn : ∀ x, ¬ rootReachable M x → n x = 0) :
    ∀ x, ¬ rootReachable M x → m x = 0 := by
  intro x hx
  rcases support_event M hm with rfl | ⟨e, rfl, he⟩
  · exact hn x hx
  · rcases e with y | y | ⟨y, w⟩
    · by_cases hxy : x = y
      · subst y
        simp [Model.eventRate, hn x hx] at he
      · simp [eventSucc, Function.update_of_ne hxy, hn x hx]
    · by_cases hxy : x = y
      · subst y
        simp [eventSucc, hn x hx]
      · simp [eventSucc, Function.update_of_ne hxy, hn x hx]
    · by_cases hxw : x = w
      · subst w
        by_cases hyx : M.graph.Adj y x
        · have hy : ¬ rootReachable M y := fun hy => hx (rootReachable_of_edge hy hyx)
          simp [Model.eventRate, hyx, hn y hy] at he
        · simp [Model.eventRate, hyx] at he
      · simp [eventSucc, Function.update_of_ne hxw, hn x hx]

private lemma count_le_of_support (M : Model V) {n m : V → ℕ}
    (hm : m ∈ (kernel M n).support) (x : V) : m x ≤ n x + 1 := by
  rcases support_event M hm with rfl | ⟨e, rfl, _⟩
  · omega
  · rcases e with y | y | ⟨y, y'⟩
    · by_cases h : x = y <;> simp [eventSucc, h, Function.update_of_ne]
    · by_cases h : x = y
      · simp [eventSucc, h]
        omega
      · simp [eventSucc, Function.update_of_ne h]
    · by_cases h : x = y' <;> simp [eventSucc, h, Function.update_of_ne]

/-- Almost surely, convergence of a normalized count along the sequence of jump times
implies convergence to the same limit along the continuous-time path. -/
private theorem ae_tendsto_population_of_tendsto_at_jumps (M : Model V) (z : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂M.inputMeasure, ∀ (x : V) (l : ℝ),
      Tendsto (fun n : ℕ => Real.exp (-(a * JumpHold.jumpTime
        (EventJumpHold.holdRate M.eventRate) (M.initialState z) ω n)) *
        (ctmcJumpChain (M.initialState z) ω n x : ℝ)) atTop (𝓝 l) →
      Tendsto (fun t : ℝ => Real.exp (-(a * t)) * (M.population z ω t x : ℝ))
        atTop (𝓝 l) := by
  filter_upwards [ae_tendsto_jumpTime M z, JumpHold.ae_step_mem_support (kernel M),
    JumpHold.ae_clock_nonneg (kernel M)] with ω hT hs he x l hl
  let T := JumpHold.jumpTime (clockRate M) (M.initialState z) ω
  let Y := ctmcJumpChain (M.initialState z) ω
  let scale (t : ℝ) := Real.exp (-(a * t))
  have hscale : Antitone scale := fun a b hab =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab ha.le))
  have hTmono : Monotone T := monotone_nat_of_le_succ fun n => by
    change T n ≤ ∑ k ∈ range (n + 1), JumpHold.holdingTime (clockRate M) (M.initialState z) ω k
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (he n)
      (EventJumpHold.holdRate_pos _ M.eventRate_nonneg _).le)
  have hsmall : Tendsto (fun n => scale (T n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop ha)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  have hnear : ∀ᶠ n in atTop, dist (scale (T n) * (Y n x : ℝ)) l < ε / 2 :=
    Metric.tendsto_nhds.1 hl _ hε'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear.and (hsmall.eventually_lt_const hε'))
  refine eventually_atTop.2 ⟨T N, fun t ht => ?_⟩
  have ht₀ : 0 ≤ t := (JumpHold.jumpTime_nonneg
    (EventJumpHold.holdRate_pos _ M.eventRate_nonneg) he _ _).trans ht
  obtain ⟨k, hk, hk'⟩ := exists_holdingInterval _ _ _ hT ht₀
  have hkN : N ≤ k := by
    by_contra! hNk
    exact (not_le_of_gt hk') ((hTmono (Nat.succ_le_of_lt hNk)).trans ht)
  have hNk := (hN k hkN).1
  have hNk' := hN (k + 1) (hkN.trans (Nat.le_succ _))
  rw [Real.dist_eq] at hNk
  change dist (scale t * (M.population z ω t x : ℝ)) l < ε
  rw [Real.dist_eq, abs_lt, Model.population, JumpHold.path_eq_ctmcJumpChain
    (EventJumpHold.holdRate_pos _ M.eventRate_nonneg) he hk hk']
  change -ε < scale t * (Y k x : ℝ) - l ∧ scale t * (Y k x : ℝ) - l < ε
  have hup := mul_le_mul_of_nonneg_right (hscale hk) (Nat.cast_nonneg (Y k x))
  have hstep : (Y (k + 1) x : ℝ) ≤ (Y k x : ℝ) + 1 := by
    exact_mod_cast count_le_of_support M (hs k (Y k)) x
  have hlo : scale (T (k + 1)) * (Y (k + 1) x : ℝ) - scale (T (k + 1)) ≤
      scale t * (Y k x : ℝ) := by
    calc
      _ = scale (T (k + 1)) * ((Y (k + 1) x : ℝ) - 1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hscale hk'.le) (Nat.cast_nonneg _))
  constructor
  · linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hNk'.1)).1, hNk'.2]
  · linarith [(abs_lt.mp hNk).2]

section JumpFiltration

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private abbrev Step (S : Type*) := (S → S) × ℝ

private def jumpFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Step S)) where
  seq n := ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ℕ → Step S => ω k) inferInstance
  mono' _ _ hij := iSup₂_le fun k hk =>
    le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' _ := iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_step_in_past {k n : ℕ} (h : k < n) :
    Measurable[jumpFiltration (S := S) n] (fun ω : ℕ → Step S => ω k) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le k h le_rfl)

private lemma measurable_chain_in_past (a : S) (n : ℕ) :
    Measurable[jumpFiltration n] (fun ω : ℕ → Step S => ctmcJumpChain a ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have he : Measurable (fun p : (S → S) × S => p.1 p.2) := by
      rw [← measurable_swap_iff]
      exact measurable_from_prod_countable_right fun s => measurable_pi_apply s
    exact he.comp ((measurable_step_in_past n.lt_succ_self).fst.prodMk
      (ih.mono (jumpFiltration.mono n.le_succ) le_rfl))

private lemma measurable_jumpTime_in_past (q : S → ℝ) (a : S) (n : ℕ) :
    Measurable[jumpFiltration n] (fun ω : ℕ → Step S => JumpHold.jumpTime q a ω n) := by
  refine Finset.measurable_sum _ fun k hk =>
    (measurable_step_in_past (mem_range.mp hk)).snd.div ?_
  exact (measurable_of_countable q).comp ((measurable_chain_in_past a k).mono
    (jumpFiltration.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma integral_next {A : Type*} [MeasurableSpace A]
    (P : S → PMF S) {n : ℕ} {X : (ℕ → Step S) → A}
    (hX : Measurable[jumpFiltration n] X) {G : A × Step S → ℝ} (hG : Measurable G)
    (hi : Integrable (fun ω => G (X ω, ω n)) (JumpHold.inputMeasure P)) :
    ∫ ω, G (X ω, ω n) ∂JumpHold.inputMeasure P =
      ∫ ω, (∫ e, G (X ω, e) ∂JumpHold.stepMeasure P) ∂JumpHold.inputMeasure P := by
  let ν := JumpHold.stepMeasure P
  let μ := JumpHold.inputMeasure P
  have hXm : Measurable X := hX.mono (jumpFiltration.le n) le_rfl
  have hω : Measurable (fun ω : ℕ → Step S => ω n) := measurable_pi_apply n
  have hind : IndepFun X (fun ω => ω n) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (ctmc_indep_infinitePi ν n) hX.comap_le)
      (le_iSup₂_of_le n (Set.mem_Ici.mpr le_rfl) le_rfl)
  have hmap : μ.map (fun ω => (X ω, ω n)) = (μ.map X).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hXm.aemeasurable hω.aemeasurable]
    exact congrArg ((μ.map X).prod) (Measure.infinitePi_map_eval _ n)
  have hI : Integrable G ((μ.map X).prod ν) :=
    hmap ▸ (integrable_map_measure hG.aestronglyMeasurable (hXm.prodMk hω).aemeasurable).2 hi
  calc
    _ = ∫ e, G e ∂(μ.map X).prod ν := by
      rw [← hmap, integral_map (hXm.prodMk hω).aemeasurable hG.aestronglyMeasurable]
    _ = _ := by
      rw [integral_prod _ hI,
        integral_map hXm.aemeasurable hI.integral_prod_left.aestronglyMeasurable]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma integral_next_on {A : Type*} [MeasurableSpace A]
    (P : S → PMF S) {n : ℕ} {X : (ℕ → Step S) → A}
    (hX : Measurable[jumpFiltration n] X) {G : A × Step S → ℝ} (hG : Measurable G)
    (hi : Integrable (fun ω => G (X ω, ω n)) (JumpHold.inputMeasure P))
    {B : Set (ℕ → Step S)} (hB : MeasurableSet[jumpFiltration n] B) :
    ∫ ω in B, G (X ω, ω n) ∂JumpHold.inputMeasure P =
      ∫ ω in B, (∫ e, G (X ω, e) ∂JumpHold.stepMeasure P) ∂JumpHold.inputMeasure P := by
  classical
  let I : (ℕ → Step S) → ℝ := B.indicator 1
  let H : (ℝ × A) × Step S → ℝ := fun p => p.1.1 * G (p.1.2, p.2)
  have hI : Measurable[jumpFiltration n] I := measurable_const.indicator hB
  have hH : Measurable H := measurable_fst.fst.mul (hG.comp
    (measurable_fst.snd.prodMk measurable_snd))
  have hBm := jumpFiltration.le n B hB
  have hcomp (ω : ℕ → Step S) : H ((I ω, X ω), ω n) =
      B.indicator (fun ω => G (X ω, ω n)) ω := by
    by_cases h : ω ∈ B <;> simp [H, I, h]
  have h := integral_next P (hI.prodMk hX) hH
    ((hi.indicator hBm).congr (ae_of_all _ fun ω => (hcomp ω).symm))
  simp_rw [hcomp, integral_indicator hBm] at h
  convert h using 1
  rw [← integral_indicator hBm]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ B <;> simp [H, I, hω]

end JumpFiltration

omit [Fintype V] [DecidableEq V] in
private lemma parent_of_root_empty (M : Model V) (hM : M.graph.IsAcyclic) {n : V → ℕ}
    (hn : ∀ x, ¬ rootReachable M x → n x = 0) {x : V} (hx : M.graph.Adj x M.root) :
    n x = 0 := by
  apply hn
  rintro (rfl | hr)
  · exact hM.irrefl M.root hx
  · exact hM M.root (Relation.TransGen.tail hr hx)

private noncomputable def influx (M : Model V) [DecidableRel M.graph.Adj]
    (v : V) (u : V → ℝ) : ℝ :=
  ∑ x ∈ M.graph.parentsOf v, (M.trans x v : ℝ) * u x

private lemma coordinate_generator (M : Model V) [DecidableRel M.graph.Adj] (v : V)
    (n : V → ℕ) (f : ℕ → ℝ) :
    (∑ e : Event V, M.eventRate e n * (f (eventSucc e n v) - f (n v))) =
      (M.birth v : ℝ) * n v * (f (n v + 1) - f (n v)) +
      ((M.death v : ℝ) * n v * (f (n v - 1) - f (n v)) +
        influx M v (fun y => n y) * (f (n v + 1) - f (n v))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hb : (∑ x : V, M.eventRate (Sum.inl x) n *
      (f (eventSucc (Sum.inl x) n v) - f (n v))) =
      (M.birth v : ℝ) * n v * (f (n v + 1) - f (n v)) := by
    rw [Finset.sum_eq_single v]
    · simp [Model.eventRate, eventSucc]
    · intro x _ hx
      simp [eventSucc, Function.update_of_ne hx.symm]
    · simp
  have hd : (∑ x : V, M.eventRate (Sum.inr (Sum.inl x)) n *
      (f (eventSucc (Sum.inr (Sum.inl x)) n v) - f (n v))) =
      (M.death v : ℝ) * n v * (f (n v - 1) - f (n v)) := by
    rw [Finset.sum_eq_single v]
    · simp [Model.eventRate, eventSucc]
    · intro x _ hx
      simp [eventSucc, Function.update_of_ne hx.symm]
    · simp
  rw [hb, hd, Fintype.sum_prod_type, influx, Digraph.parentsOf, sum_filter, sum_mul]
  congr 1
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single v]
  · by_cases hy : M.graph.Adj y v <;> simp [eventSucc, Model.eventRate, hy]
  · intro x _ hx
    simp [eventSucc, Function.update_of_ne hx.symm]
  · simp

private lemma root_generator_fun (M : Model V) (hM : M.graph.IsAcyclic) (n : V → ℕ)
    (hn : ∀ x, ¬ rootReachable M x → n x = 0) (f : ℕ → ℝ) :
    (∑ e : Event V, M.eventRate e n * (f (eventSucc e n M.root) - f (n M.root))) =
      (M.birth M.root : ℝ) * n M.root * (f (n M.root + 1) - f (n M.root)) +
      (M.death M.root : ℝ) * n M.root * (f (n M.root - 1) - f (n M.root)) := by
  classical
  have hi : influx M M.root (fun y => n y) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have he : M.graph.Adj y M.root := (M.graph.mem_parentsOf).mp hy
    simp only [parent_of_root_empty M hM hn he, Nat.cast_zero, mul_zero]
  rw [coordinate_generator M M.root n f, hi, zero_mul, add_zero]

private lemma root_generator (M : Model V) (hM : M.graph.IsAcyclic) (n : V → ℕ)
    (hn : ∀ x, ¬ rootReachable M x → n x = 0) :
    (∑ e : Event V, M.eventRate e n * ((eventSucc e n M.root : ℝ) - n M.root)) =
      M.rootFitness * n M.root := by
  rw [root_generator_fun M hM n hn (fun k => (k : ℝ)), Model.rootFitness, Model.fitness]
  by_cases hz : n M.root = 0
  · simp [hz]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n M.root)]
    ring

private lemma jump_mean (M : Model V) (n : V → ℕ) (f : (V → ℕ) → ℝ) :
    clockRate M n * ((∫ y, f y ∂(kernel M n).toMeasure) - f n) =
      ∑ e : Event V, M.eventRate e n * (f (eventSucc e n) - f n) := by
  let q := EventJumpHold.totalRate M.eventRate n
  by_cases hq : q = 0
  · rw [show kernel M n = PMF.pure n from
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hq, PMF.toMeasure_pure,
      integral_dirac, sub_self, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have hz : M.eventRate e n = 0 := le_antisymm
      ((single_le_sum (f := fun e => M.eventRate e n) (fun e _ => M.eventRate_nonneg e n)
        (mem_univ e)).trans hq.le) (M.eventRate_nonneg e n)
    simp [hz]
  · have hqn : 0 < q := lt_of_le_of_ne (sum_nonneg fun e _ => M.eventRate_nonneg e n)
      (Ne.symm hq)
    let p := EventJumpHold.eventPMF M.eventRate M.eventRate_nonneg n hq
    let instLocalAuto1 : MeasurableSpace (Event V) := ⊤
    have : MeasurableSingletonClass (Event V) := ⟨fun _ => trivial⟩
    have hsucc : Measurable (fun e : Event V => eventSucc e n) := measurable_from_top
    have hm : kernel M n = p.map (fun e => eventSucc e n) := by
      change EventJumpHold.jumpPMF M.eventRate eventSucc M.eventRate_nonneg n = _
      rw [EventJumpHold.jumpPMF, dite_eq_right hq]
    rw [show clockRate M n = q from
        EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ hq,
      hm, ← PMF.toMeasure_map _ _ hsucc,
      integral_map hsucc.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      p, EventJumpHold.eventPMF, PMF.ofFintype_apply, smul_eq_mul]
    have hterm (e : Event V) : q *
        ((ENNReal.ofReal (M.eventRate e n / q)).toReal * f (eventSucc e n)) =
        M.eventRate e n * f (eventSucc e n) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (M.eventRate_nonneg e n) hqn.le)]
      field_simp
    change q * ((∑ e : Event V, (ENNReal.ofReal (M.eventRate e n / q)).toReal *
      f (eventSucc e n)) - f n) = _
    rw [mul_sub, Finset.mul_sum]
    simp only [hterm]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q,
      EventJumpHold.totalRate]

private lemma clock_laplace {S : Type*} [MeasurableSpace S] (P : S → PMF S)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ e, Real.exp (-(a * e)) ∂expMeasure 1 = 1 / (1 + a) := by
  have hprob := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm : Measurable (fun e : ℝ => Real.exp (-(a * e))) :=
    Real.measurable_exp.comp ((measurable_const_mul a).neg)
  have he : ∀ᵐ e ∂expMeasure 1, 0 ≤ e := by
    have hclock : Measurable (fun ω : ℕ → Step S => (ω 0).2) :=
      (measurable_pi_apply 0).snd
    rw [← JumpHold.inputMeasure_map_clock P 0]
    refine (ae_map_iff hclock.aemeasurable
      (measurableSet_Ici : MeasurableSet {e : ℝ | 0 ≤ e})).2 ?_
    filter_upwards [JumpHold.ae_clock_nonneg P] with ω hω using hω 0
  have hi : Integrable (fun e : ℝ => Real.exp (-(a * e))) (expMeasure 1) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [he] with e he
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha he))
  have h := JumpHold.lintegral_exp_neg_mul_expMeasure_one ha
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => Real.exp_nonneg _) (by positivity)).mp h

private lemma discounted_mean (M : Model V) {a : ℝ} (ha : 0 ≤ a) (n : V → ℕ)
    (f : (V → ℕ) → ℝ) (t : ℝ) :
    ∫ e, Real.exp (-(a * (t + e.2 / clockRate M n))) * f (e.1 n)
        ∂JumpHold.stepMeasure (kernel M) =
      Real.exp (-(a * t)) *
        ((∑ e : Event V, M.eventRate e n * (f (eventSucc e n) - f n)) +
          clockRate M n * f n) / (clockRate M n + a) := by
  have hq := EventJumpHold.holdRate_pos M.eventRate M.eventRate_nonneg n
  have hrewrite (e : Step (V → ℕ)) :
      Real.exp (-(a * (t + e.2 / clockRate M n))) * f (e.1 n) =
        Real.exp (-(a * t)) * (f (e.1 n) * Real.exp (-(a / clockRate M n * e.2))) := by
    rw [show -(a * (t + e.2 / clockRate M n)) =
      -(a * t) + -(a / clockRate M n * e.2) from by ring, Real.exp_add]
    ring
  have hprob := isProbabilityMeasure_expMeasure (r := 1) one_pos
  simp only [hrewrite, integral_const_mul, JumpHold.stepMeasure]
  rw [integral_prod_mul (fun g : (V → ℕ) → V → ℕ => f (g n))
    (fun e : ℝ => Real.exp (-(a / clockRate M n * e))),
    clock_laplace (kernel M) (div_nonneg ha hq.le)]
  have hm : (∫ g, f (g n) ∂Measure.infinitePi (fun y => (kernel M y).toMeasure)) =
      ∫ y, f y ∂(kernel M n).toMeasure := by
    rw [← Measure.infinitePi_map_eval (fun y => (kernel M y).toMeasure) n,
      integral_map (measurable_pi_apply n).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable]
  rw [hm, ← jump_mean M n f]
  have hden : 0 < clockRate M n + a := add_pos_of_pos_of_nonneg hq ha
  have hd : 0 < 1 + a / clockRate M n :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg ha hq.le)
  field_simp
  ring

private lemma ae_jumpChain_unreachable (M : Model V) (z : ℕ) :
    ∀ᵐ ω ∂M.inputMeasure, ∀ k x, ¬ rootReachable M x →
      ctmcJumpChain (M.initialState z) ω k x = 0 := by
  filter_upwards [JumpHold.ae_step_mem_support (kernel M)] with ω hs k
  induction k with
  | zero =>
    intro x hx
    have hne : x ≠ M.root := fun h => hx (Or.inl h)
    simp [ctmcJumpChain, Model.initialState, Pi.single_eq_of_ne hne]
  | succ k ih => exact support_unreachable M (hs k _) ih

private noncomputable def generator (M : Model V) (f : (V → ℕ) → ℝ) (n : V → ℕ) : ℝ :=
  ∑ e : Event V, M.eventRate e n * (f (eventSucc e n) - f n)

private noncomputable def discountedState (M : Model V) (z : ℕ) (a : ℝ)
    (f : (V → ℕ) → ℝ) (k : ℕ) (ω : ℕ → Step (V → ℕ)) : ℝ :=
  exp (-(a * JumpHold.jumpTime (clockRate M) (M.initialState z) ω k)) *
    f (ctmcJumpChain (M.initialState z) ω k)

private lemma ae_totalCells_le (M : Model V) (z : ℕ) :
    ∀ᵐ ω ∂M.inputMeasure, ∀ k, totalCells (ctmcJumpChain (M.initialState z) ω k) ≤ z + k := by
  filter_upwards [JumpHold.ae_step_mem_support (kernel M)] with ω hω
  intro k
  induction k with
  | zero =>
    simp [ctmcJumpChain, totalCells, Model.initialState]
  | succ k ih =>
    have h := totalCells_le_of_support M (hω k (ctmcJumpChain (M.initialState z) ω k))
    change totalCells (ctmcJumpChain (M.initialState z) ω (k + 1)) ≤ _ at h
    omega

set_option maxHeartbeats 600000 in
-- The one-step estimate integrates over the joint law of the past and the next step.
private lemma discounted_supermartingale (M : Model V) (z : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (f : (V → ℕ) → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hG : ∀ n, (∀ x, ¬ rootReachable M x → n x = 0) → generator M f n ≤ a * f n) :
    Supermartingale (discountedState M z a f) jumpFiltration M.inputMeasure := by
  let q := clockRate M
  let s := M.initialState z
  let μ := JumpHold.inputMeasure (kernel M)
  let U := discountedState M z a f
  have hprob : IsProbabilityMeasure M.inputMeasure :=
    inferInstanceAs (IsProbabilityMeasure μ)
  have hq := EventJumpHold.holdRate_pos M.eventRate M.eventRate_nonneg
  have hU (k : ℕ) : Measurable[jumpFiltration k] (U k) :=
    (Real.measurable_exp.comp (((measurable_jumpTime_in_past q s k).const_mul a).neg)).mul
      ((measurable_of_countable f).comp (measurable_chain_in_past s k))
  have hUn (k : ℕ) (ω : ℕ → Step (V → ℕ)) : 0 ≤ U k ω :=
    mul_nonneg (exp_nonneg _) (hf _)
  have hI (k : ℕ) : Integrable (U k) μ := by
    let F (j : V → Fin (z + k + 1)) := f (fun x => (j x : ℕ))
    refine Integrable.of_bound ((hU k).mono (jumpFiltration.le k) le_rfl).aestronglyMeasurable
      (∑ j, F j) ?_
    filter_upwards [ae_totalCells_le M z, JumpHold.ae_clock_nonneg (kernel M)] with ω hω hE
    let n := ctmcJumpChain s ω k
    have hcount (x : V) : n x ≤ z + k :=
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)).trans (hω k)
    let j : V → Fin (z + k + 1) := fun x => ⟨n x, by have := hcount x; omega⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hUn k ω)]
    change exp (-(a * JumpHold.jumpTime q s ω k)) * f n ≤ _
    refine (mul_le_of_le_one_left (hf _) ?_).trans
      (single_le_sum (f := F) (fun _ _ => hf _) (mem_univ j))
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha
      (JumpHold.jumpTime_nonneg hq hE s k)))
  refine supermartingale_of_setIntegral_succ_le (fun k => (hU k).stronglyMeasurable) hI ?_
  intro k A hA
  let X (ω : ℕ → Step (V → ℕ)) := (JumpHold.jumpTime q s ω k, ctmcJumpChain s ω k)
  let H (p : (ℝ × (V → ℕ)) × Step (V → ℕ)) :=
    exp (-(a * (p.1.1 + p.2.2 / q p.1.2))) * f (p.2.1 p.1.2)
  have hev : Measurable (fun p : (V → ℕ) × ((V → ℕ) → V → ℕ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  have hH : Measurable H := by
    exact (Real.measurable_exp.comp ((measurable_fst.fst.add
      (measurable_snd.snd.div ((measurable_of_countable q).comp measurable_fst.snd))).const_mul
        a).neg).mul ((measurable_of_countable f).comp
          (hev.comp (measurable_fst.snd.prodMk measurable_snd.fst)))
  have heq (ω : ℕ → Step (V → ℕ)) : H (X ω, ω k) = U (k + 1) ω := by
    simp only [H, X, U, discountedState, JumpHold.jumpTime, sum_range_succ]
    rfl
  have h := integral_next_on (kernel M) (X := X)
    ((measurable_jumpTime_in_past q s k).prodMk (measurable_chain_in_past s k)) hH
    ((hI (k + 1)).congr (ae_of_all _ fun ω => (heq ω).symm)) hA
  simp only [heq] at h
  change (∫ ω in A, U (k + 1) ω ∂μ) ≤ ∫ ω in A, U k ω ∂μ
  rw [h]
  refine integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun e =>
    mul_nonneg (exp_nonneg _) (hf _)) (hI k).integrableOn ?_
  apply ae_restrict_of_ae
  filter_upwards [ae_jumpChain_unreachable M z] with ω hu
  let n := (X ω).2
  let t := (X ω).1
  have hden : 0 < q n + a := add_pos_of_pos_of_nonneg (hq n) ha
  have hd := hG n (hu k)
  change (∫ e, exp (-(a * (t + e.2 / q n))) * f (e.1 n)
    ∂JumpHold.stepMeasure (kernel M)) ≤ exp (-(a * t)) * f n
  rw [discounted_mean M ha]
  change exp (-(a * t)) * (generator M f n + q n * f n) / (q n + a) ≤ _
  rw [div_le_iff₀ hden]
  calc
    _ ≤ exp (-(a * t)) * (a * f n + q n * f n) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hd _) (exp_nonneg _)
    _ = _ := by ring

private lemma exists_discounted_limit (M : Model V) (z : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (f : (V → ℕ) → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hG : ∀ n, (∀ x, ¬ rootReachable M x → n x = 0) → generator M f n ≤ a * f n) :
    ∃ W, Integrable W M.inputMeasure ∧
      ∀ᵐ ω ∂M.inputMeasure, Tendsto (fun k => discountedState M z a f k ω) atTop (𝓝 (W ω)) := by
  have hprob : IsProbabilityMeasure M.inputMeasure :=
    inferInstanceAs (IsProbabilityMeasure (JumpHold.inputMeasure (kernel M)))
  have hm := discounted_supermartingale M z ha f hf hG
  refine hm.exists_ae_tendsto_of_negPart_bdd (C := 0) fun k => ?_
  have hy (ω : ℕ → Step (V → ℕ)) : 0 ≤ discountedState M z a f k ω :=
    mul_nonneg (exp_nonneg _) (hf _)
  simp [negPart, max_eq_right (neg_nonpos.mpr (hy _))]

private noncomputable abbrev scaledRoot (M : Model V) (z : ℕ) :=
  discountedState M z M.rootFitness (fun n => n M.root)

-- Raise this transform to the root count. Its time derivative cancels the birth and
-- death terms, so its expectation is constant along the jump chain.
private noncomputable def rootTransform (p c a : ℝ) (t : ℝ) : ℝ :=
  1 - p * (c * exp (-(a * t))) / (1 + c * exp (-(a * t)))

private lemma rootTransform_bounds {p c a : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hc : 0 ≤ c)
    (t : ℝ) : 0 < rootTransform p c a t ∧ rootTransform p c a t ≤ 1 := by
  let u := c * exp (-(a * t))
  have hu : 0 ≤ u := mul_nonneg hc (exp_nonneg _)
  have hu₁ : 0 < 1 + u := by positivity
  change 0 < 1 - p * u / (1 + u) ∧ 1 - p * u / (1 + u) ≤ 1
  constructor
  · rw [sub_pos, div_lt_iff₀ hu₁]
    nlinarith [mul_le_mul_of_nonneg_right hp₁ hu]
  · linarith [div_nonneg (mul_nonneg hp.le hu) hu₁.le]

private lemma rootTransform_hasDerivAt {b d c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (t : ℝ) :
    HasDerivAt (rootTransform ((b - d) / b) c (b - d))
      (-(rootTransform ((b - d) / b) c (b - d) t - 1) *
        (b * rootTransform ((b - d) / b) c (b - d) t - d)) t := by
  let a := b - d
  let u (s : ℝ) := c * exp (-(a * s))
  have hu : HasDerivAt u (c * (exp (-(a * t)) * -a)) t := by
    simpa [u] using (((hasDerivAt_id t).const_mul a).neg.exp).const_mul c
  have hden (s : ℝ) : 1 + u s ≠ 0 := by
    exact ne_of_gt (by dsimp [u]; positivity)
  have h := ((hu.const_mul (a / b)).div (hu.const_add 1) (hden t)).const_sub 1
  change HasDerivAt (fun s => 1 - a / b * u s / (1 + u s)) _ t
  refine h.congr_deriv ?_
  symm
  change -(1 - a / b * u t / (1 + u t) - 1) *
      (b * (1 - a / b * u t / (1 + u t)) - d) = _
  field_simp [hb.ne', hden]
  dsimp [a, u]
  ring

private lemma rootTransform_pow_derivative {b d c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (t : ℝ) (n : ℕ) :
    let v := rootTransform ((b - d) / b) c (b - d)
    HasDerivAt (fun s => v s ^ n)
      (-(b * n * (v t ^ (n + 1) - v t ^ n) +
        d * n * (v t ^ (n - 1) - v t ^ n))) t := by
  dsimp only
  have h := (rootTransform_hasDerivAt (d := d) hb hc t).pow n
  cases n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, neg_zero]
    exact hasDerivAt_const t (1 : ℝ)
  | succ n =>
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    ring

private lemma integrate_exponential_derivative {q t : ℝ} (hq : 0 < q)
    {f g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, ‖f s‖ ≤ 1) (hb' : ∀ s, ‖g s‖ ≤ 1)
    (hd : ∀ s, HasDerivAt f (q * (f s - g s)) s) :
    (∫ e, g (t + e / q) ∂expMeasure 1) = f t := by
  let F (e : ℝ) := exp (-e) * f (t + e / q)
  let D (e : ℝ) := exp (-e) * g (t + e / q)
  have hF (e : ℝ) : HasDerivAt F (-D e) e := by
    have harg : HasDerivAt (fun x : ℝ => t + x / q) (1 / q) e :=
      ((hasDerivAt_id e).div_const q).const_add t
    have houter : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-e)) e := by
      simpa using (hasDerivAt_id e).neg.exp
    have hprod := houter.mul ((hd (t + e / q)).comp e harg)
    refine hprod.congr_deriv ?_
    simp only [Function.comp_apply, D]
    field_simp
    ring
  have hbd (e : ℝ) : ‖D e‖ ≤ exp (-e) := by
    rw [norm_mul, Real.norm_eq_abs (exp (-e)), abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_nonneg _) (hb' _)
  have hD : IntegrableOn D (Set.Ioi 0) := by
    have h : IntegrableOn (fun e : ℝ => exp (-e)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    refine h.mono' ?_ (ae_of_all _ hbd)
    exact (Real.measurable_exp.comp measurable_neg |>.mul
      (hg.comp ((measurable_id.div_const q).const_add t))).aestronglyMeasurable
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have hneg := by simpa only [neg_zero] using h0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg h0 ?_ ?_
    · intro e
      have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb (t + e / q))).1
      simpa only [mul_neg, mul_one] using
        mul_le_mul_of_nonneg_left h (exp_nonneg (-e))
    · intro e
      exact mul_le_of_le_one_right (exp_nonneg _)
        ((abs_le.mp (by simpa only [Real.norm_eq_abs] using hb (t + e / q))).2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun e _ => hF e) hD.neg hlim
  rw [integral_expMeasure_eq_setIntegral one_pos]
  simp only [one_mul]
  change (∫ e in Set.Ioi 0, D e) = _
  have hF0 : F 0 = f t := by simp [F]
  rw [integral_neg, hF0] at h
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma root_birth_pos (M : Model V) (hM : M.Assumptions) : 0 < (M.birth M.root : ℝ) := by
  have hp := hM.rootFitness_pos
  change 0 < (M.birth M.root : ℝ) - (M.death M.root : ℝ) at hp
  linarith [(M.death M.root).coe_nonneg]

omit [Fintype V] [DecidableEq V] in
private lemma root_fraction_bounds (M : Model V) (hM : M.Assumptions) :
    0 < M.rootFitness / M.birth M.root ∧ M.rootFitness / M.birth M.root ≤ 1 := by
  have hb := root_birth_pos M hM
  refine ⟨div_pos hM.rootFitness_pos hb, (div_le_one hb).2 ?_⟩
  exact sub_le_self _ (M.death M.root).coe_nonneg

private noncomputable def rootTest (M : Model V) (c t : ℝ) (n : V → ℕ) : ℝ :=
  rootTransform (M.rootFitness / M.birth M.root) c M.rootFitness t ^ n M.root

omit [Fintype V] [DecidableEq V] in
private lemma rootTest_bounds (M : Model V) (hM : M.Assumptions) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) (n : V → ℕ) : 0 ≤ rootTest M c t n ∧ rootTest M c t n ≤ 1 := by
  have hp := root_fraction_bounds M hM
  have h := rootTransform_bounds hp.1 hp.2 hc (a := M.rootFitness) t
  exact ⟨pow_nonneg h.1.le _, pow_le_one₀ h.1.le h.2⟩

private lemma measurable_rootTest {V : Type*} [Finite V] (M : Model V)
    (hM : M.Assumptions) {c : ℝ} (hc : 0 ≤ c) :
    Measurable (fun p : ℝ × (V → ℕ) => rootTest M c p.1 p.2) := by
  rw [← measurable_swap_iff]
  apply measurable_from_prod_countable_right
  intro n
  apply Continuous.measurable
  apply continuous_iff_continuousAt.2
  intro t
  exact (rootTransform_pow_derivative (d := (M.death M.root : ℝ))
    (root_birth_pos M hM) hc t (n M.root)).continuousAt

set_option maxHeartbeats 600000 in
-- Elaborating the measurable product and the two successive integrals takes extra heartbeats.
private lemma rootTest_mean (M : Model V) (hM : M.Assumptions) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) (n : V → ℕ) (hn : ∀ x, ¬ rootReachable M x → n x = 0) :
    ∫ e, rootTest M c (t + e.2 / clockRate M n) (e.1 n) ∂JumpHold.stepMeasure (kernel M) =
      rootTest M c t n := by
  let q := clockRate M n
  let P := Measure.infinitePi (fun y => (kernel M y).toMeasure)
  let f (s : ℝ) := rootTest M c s n
  let g (s : ℝ) := ∫ ξ, rootTest M c s (ξ n) ∂P
  have hprob := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hgF : Measurable fun p : ℝ × ((V → ℕ) → V → ℕ) => rootTest M c p.1 (p.2 n) :=
    (measurable_rootTest M hM hc).comp (measurable_fst.prodMk
      ((measurable_pi_apply n).comp measurable_snd))
  have hg : Measurable g := hgF.stronglyMeasurable.integral_prod_right.measurable
  have hb (s : ℝ) (m : V → ℕ) : ‖rootTest M c s m‖ ≤ 1 := by
    have h := rootTest_bounds M hM hc s m
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hb' (s : ℝ) : ‖g s‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun ξ => rootTest M c s (ξ n)) P :=
      Integrable.of_bound (hgF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        1 (ae_of_all _ fun ξ => hb _ _)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono hi.norm (integrable_const (1 : ℝ)) (fun ξ => hb s (ξ n))
  have hd (s : ℝ) : HasDerivAt f (q * (f s - g s)) s := by
    have hg' : g s = ∫ y, rootTest M c s y ∂(kernel M n).toMeasure := by
      change (∫ ξ, rootTest M c s (ξ n) ∂P) = _
      rw [← Measure.infinitePi_map_eval (fun y => (kernel M y).toMeasure) n,
        integral_map (measurable_pi_apply n).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
    have h := jump_mean M n (rootTest M c s)
    simp only [rootTest] at h
    rw [root_generator_fun M hM.acyclic n hn] at h
    have hD := rootTransform_pow_derivative (d := (M.death M.root : ℝ))
      (root_birth_pos M hM) hc s (n M.root)
    refine hD.congr_deriv ?_
    change _ = q * (rootTest M c s n - g s)
    rw [hg']
    simp only [rootTest, Model.rootFitness, Model.fitness] at h ⊢
    rw [← h]
    ring
  let H (p : ((V → ℕ) → V → ℕ) × ℝ) := rootTest M c (t + p.2 / q) (p.1 n)
  have hH : Measurable H := hgF.comp
    ((measurable_snd.div_const q).const_add t |>.prodMk measurable_fst)
  have hI : Integrable H (P.prod (expMeasure 1)) :=
    Integrable.of_bound hH.aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _ _)
  change ∫ e, H e ∂P.prod (expMeasure 1) = _
  rw [integral_prod_symm H hI]
  exact integrate_exponential_derivative
    (EventJumpHold.holdRate_pos M.eventRate M.eventRate_nonneg n) hg (fun s => hb s n) hb' hd

private lemma rootTest_limit {p c a : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hc : 0 ≤ c) (ha : 0 < a)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {Y : ℕ → ℕ} {W : ℝ}
    (hY : Tendsto (fun n => exp (-(a * T n)) * (Y n : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun n => rootTransform p c a (T n) ^ Y n) atTop (𝓝 (exp (-(p * c * W)))) := by
  let u (x : ℝ) := 1 - p * (c * x) / (1 + c * x)
  have hu : HasDerivAt u (-(p * c)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul c).const_mul p).div
      (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1) (by simp)
    simpa [u, mul_assoc] using h.const_sub 1
  have hu0 : u 0 = 1 := by simp [u]
  have hl := (Real.hasDerivAt_log (show u 0 ≠ 0 by simp [hu0])).comp 0 hu
  have hs : Tendsto (fun x => log (u x) / x) (𝓝[≠] 0) (𝓝 (-(p * c))) := by
    convert hl.tendsto_slope using 1
    · funext x
      simp [slope_def_field, hu0, div_eq_inv_mul]
    · simp [hu0]
  have he : Tendsto (fun n => exp (-(a * T n))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop ha),
      Eventually.of_forall fun n => by simp [(exp_pos (-(a * T n))).ne']⟩
  have ht := Real.continuous_exp.continuousAt.tendsto.comp ((hs.comp he).mul hY)
  convert ht using 1
  · funext n
    have hv := (rootTransform_bounds hp hp₁ hc (a := a) (T n)).1
    simp only [Function.comp_apply]
    change rootTransform p c a (T n) ^ Y n =
      exp ((log (rootTransform p c a (T n)) / exp (-(a * T n))) *
        (exp (-(a * T n)) * (Y n : ℝ)))
    rw [← mul_assoc, div_mul_cancel₀ _ (exp_ne_zero _), mul_comm, exp_nat_mul, exp_log hv]
  · rw [neg_mul]

set_option maxHeartbeats 600000 in
-- The induction elaborates pointwise and product integrals on the driving sequence.
/-- The root limit has the Laplace transform of the binomial–Erlang mixture. -/
private theorem exists_ae_tendsto_root_laplace (M : Model V) (hM : M.Assumptions) (z : ℕ) :
    ∃ W : (ℕ → ((V → ℕ) → V → ℕ) × ℝ) → ℝ, Integrable W M.inputMeasure ∧
      (∀ᵐ ω ∂M.inputMeasure, Tendsto (fun n => scaledRoot M z n ω) atTop (𝓝 (W ω))) ∧
      ∀ c : ℝ, 0 ≤ c →
        (∫ ω, exp (-(M.rootFitness / M.birth M.root * c * W ω)) ∂M.inputMeasure) =
          (1 - (M.rootFitness / M.birth M.root) * c / (1 + c)) ^ z := by
  have hprob : IsProbabilityMeasure M.inputMeasure :=
    inferInstanceAs (IsProbabilityMeasure (JumpHold.inputMeasure (kernel M)))
  obtain ⟨W, hW, hlim⟩ := exists_discounted_limit M z hM.rootFitness_pos.le
    (fun n => n M.root) (fun _ => Nat.cast_nonneg _) fun n hn =>
      (root_generator M hM.acyclic n hn).le
  refine ⟨W, hW, hlim, ?_⟩
  · intro c hc
    let q := clockRate M
    let a := M.initialState z
    let p := M.rootFitness / M.birth M.root
    let μ := JumpHold.inputMeasure (kernel M)
    let X (n : ℕ) (ω : ℕ → Step (V → ℕ)) := (JumpHold.jumpTime q a ω n, ctmcJumpChain a ω n)
    let A (n : ℕ) (ω : ℕ → Step (V → ℕ)) := rootTest M c (X n ω).1 (X n ω).2
    have hX (n : ℕ) : Measurable[jumpFiltration n] (X n) :=
      (measurable_jumpTime_in_past q a n).prodMk (measurable_chain_in_past a n)
    have hA (n : ℕ) : Measurable (A n) :=
      (measurable_rootTest M hM hc).comp ((hX n).mono (jumpFiltration.le n) le_rfl)
    have hb (n : ℕ) (ω : ℕ → Step (V → ℕ)) : ‖A n ω‖ ≤ 1 := by
      have h := rootTest_bounds M hM hc (X n ω).1 (X n ω).2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    have hI (n : ℕ) : Integrable (A n) μ :=
      Integrable.of_bound (hA n).aestronglyMeasurable 1 (ae_of_all _ (hb n))
    have hmean (n : ℕ) : ∫ ω, A n ω ∂μ = (1 - p * c / (1 + c)) ^ z := by
      induction n with
      | zero => simp [A, X, rootTest, rootTransform, p, JumpHold.jumpTime, ctmcJumpChain,
          a, Model.initialState, integral_const]
      | succ n ih =>
        let G (v : (ℝ × (V → ℕ)) × Step (V → ℕ)) :=
          rootTest M c (v.1.1 + v.2.2 / q v.1.2) (v.2.1 v.1.2)
        have hev : Measurable (fun v : (V → ℕ) × ((V → ℕ) → V → ℕ) => v.2 v.1) :=
          measurable_from_prod_countable_right fun s => measurable_pi_apply s
        have hG : Measurable G := (measurable_rootTest M hM hc).comp
          ((measurable_fst.fst.add (measurable_snd.snd.div
            ((measurable_of_countable q).comp measurable_fst.snd))).prodMk
            (hev.comp (measurable_fst.snd.prodMk measurable_snd.fst)))
        have hsucc (ω : ℕ → Step (V → ℕ)) : G (X n ω, ω n) = A (n + 1) ω := by
          simp only [G, X, A, JumpHold.jumpTime, sum_range_succ]
          rfl
        have h := integral_next (kernel M) (X := X n) (hX n) hG
          ((hI (n + 1)).congr (ae_of_all _ fun ω => (hsucc ω).symm))
        simp only [hsucc] at h
        rw [h, ← ih]
        apply integral_congr_ae
        filter_upwards [ae_jumpChain_unreachable M z] with ω hω
        exact rootTest_mean M hM hc _ _ (hω n)
    have hp := root_fraction_bounds M hM
    have hlimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => A n ω) atTop (𝓝 (exp (-(p * c * W ω)))) := by
      filter_upwards [ae_tendsto_jumpTime M z, hlim] with ω hT hWω
      exact rootTest_limit hp.1 hp.2 hc hM.rootFitness_pos hT hWω
    have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hA n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hb n)) hlimit
    simp_rw [hmean] at hconv
    exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm

private lemma erlang_nonneg {r : ℝ} (k : ℕ) (hr : 0 < r) :
    ∀ᵐ x ∂erlangMeasure k r, 0 ≤ x := by
  have hprob := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun x : Fin k → ℝ => ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  refine (ae_map_iff hm.aemeasurable measurableSet_Ici).2 ?_
  have h (i : Fin k) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin k => expMeasure r), 0 ≤ x i := by
    have hmeas : Measurable (fun x : Fin k → ℝ => x i) := measurable_pi_apply i
    apply ae_of_ae_map hmeas.aemeasurable
    rw [Measure.pi_map_eval]
    simp only [measure_univ, prod_const_one, one_smul]
    exact ae_nonneg_gammaMeasure 1 r
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact sum_nonneg fun i _ => hx i

private lemma binomialErlang_nonneg (z : ℕ) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂binomialErlangMeasure z p r, 0 ≤ x := by
  rw [ae_iff]
  unfold binomialErlangMeasure
  simp only [FunLike.coe_sum, Finset.sum_apply]
  apply sum_eq_zero
  intro k hk
  have h := ae_iff.mp (erlang_nonneg k hr)
  rw [smul_apply, h, smul_zero]

private lemma laplace_erlang {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (k : ℕ) :
    (∫ x, exp (-(p * c * x)) ∂erlangMeasure k p) = (1 / (1 + c)) ^ k := by
  have hprob := isProbabilityMeasure_expMeasure hp
  have hm : Measurable (fun x : Fin k → ℝ => ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  rw [erlangMeasure, integral_map hm.aemeasurable
    (by fun_prop : Measurable (fun x : ℝ => exp (-(p * c * x)))).aestronglyMeasurable]
  have hprod (x : Fin k → ℝ) : exp (-(p * c * ∑ i, x i)) =
      ∏ i, exp (-(p * c) * x i) := by
    rw [← exp_sum, ← mul_sum, neg_mul]
  simp only [hprod]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => fun x : ℝ => exp (-(p * c) * x))]
  have he : (∫ x, exp (-(p * c) * x) ∂expMeasure p) = 1 / (1 + c) := by
    have hneg : -(p * (1 + c)) < 0 := neg_neg_of_pos (by positivity)
    rw [integral_expMeasure_eq_setIntegral hp]
    have heq (x : ℝ) : p * exp (-(p * x)) * exp (-(p * c) * x) =
        p * exp (-(p * (1 + c)) * x) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    simp only [heq, integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, exp_zero]
    field_simp
  rw [prod_congr rfl (fun _ _ => he)]
  simp

private lemma laplace_binomialErlang (z : ℕ) {p c : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hc : 0 ≤ c) :
    (∫ x, exp (-(p * c * x)) ∂binomialErlangMeasure z p p) =
      (1 - p * c / (1 + c)) ^ z := by
  have hprob (k : ℕ) := isProbabilityMeasure_erlangMeasure k hp
  have hi (k : ℕ) : Integrable (fun x => exp (-(p * c * x))) (erlangMeasure k p) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [erlang_nonneg k hp] with x hx
    rw [norm_of_nonneg (exp_nonneg _), exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  unfold binomialErlangMeasure
  rw [integral_finsetSum_measure (fun k _ => (hi k).smul_measure (by simp))]
  simp only [integral_smul_measure, smul_eq_mul, laplace_erlang hp hc]
  have hw (k : ℕ) : 0 ≤ (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k) := by positivity
  simp_rw [ENNReal.toReal_ofReal (hw _)]
  rw [show 1 - p * c / (1 + c) = p * (1 / (1 + c)) + (1 - p) by
    have : 0 < 1 + c := by positivity
    field_simp
    ring, add_pow]
  exact sum_congr rfl fun k _ => by rw [mul_pow]; ring

-- Under x ↦ exp (-p x), nonnegative laws become measures on [0,1], and their
-- Laplace transforms at integer multiples of p become their ordinary moments.
private lemma measure_eq_of_laplace {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ} (hp : 0 < p)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ c : ℝ, 0 ≤ c →
      (∫ x, exp (-(p * c * x)) ∂μ) = ∫ x, exp (-(p * c * x)) ∂ν) : μ = ν := by
  let f (x : ℝ) := exp (-(p * x))
  have hf : MeasurableEmbedding f := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    apply hc.measurableEmbedding
    exact (show StrictAnti f from fun x y hxy =>
      exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy hp))).injective
  have hs {ρ : Measure ℝ} (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      ρ.map f (Set.Icc 0 1)ᶜ = 0 := by
    rw [hf.map_apply]
    change ρ {x | ¬ f x ∈ Set.Icc 0 1} = 0
    rw [← ae_iff]
    filter_upwards [hρ] with x hx
    exact ⟨exp_nonneg _, exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hx))⟩
  refine hf.map_injective (ext_of_forall_integral_pow_eq_of_compl_Icc (hs hμ) (hs hν) ?_)
  intro n
  rw [hf.integral_map, hf.integral_map]
  have hpow (x : ℝ) : f x ^ n = exp (-(p * (n : ℝ) * x)) := by
    change exp (-(p * x)) ^ n = _
    rw [← exp_nat_mul]
    congr 1
    ring
  simpa only [hpow] using h n (Nat.cast_nonneg n)

/-- The normalized root population converges almost surely to a binomial–Erlang limit. -/
private theorem exists_ae_tendsto_root_hasLaw (M : Model V) (hM : M.Assumptions) (z : ℕ) :
    ∃ W : (ℕ → ((V → ℕ) → V → ℕ) × ℝ) → ℝ,
      HasLaw W (binomialErlangMeasure z (M.rootFitness / M.birth M.root)
        (M.rootFitness / M.birth M.root)) M.inputMeasure ∧
      ∀ᵐ ω ∂M.inputMeasure, Tendsto (fun n => scaledRoot M z n ω) atTop (𝓝 (W ω)) := by
  obtain ⟨W, hW, hlim, hlaplace⟩ := exists_ae_tendsto_root_laplace M hM z
  refine ⟨W, ⟨hW.aemeasurable, ?_⟩, hlim⟩
  let p := M.rootFitness / M.birth M.root
  have hp : 0 < p := (root_fraction_bounds M hM).1
  have hp₁ : p ≤ 1 := (root_fraction_bounds M hM).2
  have hprob : IsProbabilityMeasure M.inputMeasure :=
    inferInstanceAs (IsProbabilityMeasure (JumpHold.inputMeasure (kernel M)))
  have hmix := isProbabilityMeasure_binomialErlangMeasure z hp.le hp₁ hp
  have hpos : ∀ᵐ x ∂M.inputMeasure.map W, 0 ≤ x := by
    refine (ae_map_iff hW.aemeasurable measurableSet_Ici).2 ?_
    filter_upwards [hlim] with ω hω
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hω (Eventually.of_forall fun t =>
      mul_nonneg (exp_nonneg _) (Nat.cast_nonneg _))
  refine measure_eq_of_laplace hp hpos (binomialErlang_nonneg z p hp) fun c hc => ?_
  rw [integral_map hW.aemeasurable (by fun_prop), hlaplace c hc,
    laplace_binomialErlang z hp hp₁ hc]

-- A nonnegative majorant with growth rate strictly below twice the root fitness.
private def DriftBound (M : Model V) (g : (V → ℕ) → ℝ) : Prop :=
  ∃ (f : (V → ℕ) → ℝ) (a : ℝ), a < 2 * M.rootFitness ∧
    (∀ n, 0 ≤ f n) ∧ (∀ n, g n ≤ f n) ∧
    ∀ n, (∀ y, ¬ rootReachable M y → n y = 0) → generator M f n ≤ a * f n

private lemma generator_add (M : Model V) (f g : (V → ℕ) → ℝ) (n : V → ℕ) :
    generator M (fun s => f s + g s) n = generator M f n + generator M g n := by
  unfold generator
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma generator_mul (M : Model V) (c : ℝ) (f : (V → ℕ) → ℝ) (n : V → ℕ) :
    generator M (fun s => c * f s) n = c * generator M f n := by
  unfold generator
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

section Drift

variable {M : Model V} {f g : (V → ℕ) → ℝ}

private lemma DriftBound.mono (hg : DriftBound M g) (hle : ∀ n, f n ≤ g n) :
    DriftBound M f := by
  obtain ⟨G, b, hb, hG, hge, hd⟩ := hg
  exact ⟨G, b, hb, hG, fun n => (hle n).trans (hge n), hd⟩

private lemma DriftBound.zero (M : Model V) : DriftBound M (fun _ => 0) := by
  refine ⟨fun _ => 0, 2 * M.rootFitness - 1, by linarith, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  intro n _
  simp [generator]

private lemma DriftBound.mul (hf : DriftBound M f) {c : ℝ} (hc : 0 ≤ c) :
    DriftBound M (fun n => c * f n) := by
  obtain ⟨F, b, hb, hF, hle, hd⟩ := hf
  refine ⟨fun n => c * F n, b, hb, fun n => mul_nonneg hc (hF n),
    fun n => mul_le_mul_of_nonneg_left (hle n) hc, ?_⟩
  intro n hn
  rw [generator_mul, mul_left_comm b c]
  exact mul_le_mul_of_nonneg_left (hd n hn) hc

private lemma DriftBound.add (hf : DriftBound M f) (hg : DriftBound M g) :
    DriftBound M (fun n => f n + g n) := by
  obtain ⟨F, a, ha, hF, hle, hd⟩ := hf
  obtain ⟨G, b, hb, hG, hge, he⟩ := hg
  refine ⟨fun n => F n + G n, max a b, max_lt ha hb, fun n => add_nonneg (hF n) (hG n),
    fun n => add_le_add (hle n) (hge n), ?_⟩
  intro n hn
  rw [generator_add, mul_add]
  exact add_le_add
    ((hd n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hF n)))
    ((he n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hG n)))

-- Absorb the forcing term into the majorant using the gap in the two rates.
private lemma DriftBound.of_generator (hg : DriftBound M g) {a : ℝ} (ha : a < 2 * M.rootFitness)
    (hf : ∀ n, 0 ≤ f n)
    (hd : ∀ n, (∀ y, ¬ rootReachable M y → n y = 0) → generator M f n ≤ a * f n + g n) :
    DriftBound M f := by
  obtain ⟨G, b, hb, hG, hle, he⟩ := hg
  obtain ⟨c, hmax, hc⟩ := exists_between (max_lt ha hb)
  have hac := (le_max_left a b).trans hmax.le
  have hcb : 0 < c - b := sub_pos.mpr ((le_max_right a b).trans_lt hmax)
  have hpos := (inv_pos.mpr hcb).le
  refine ⟨fun n => f n + (c - b)⁻¹ * G n, c, hc,
    fun n => add_nonneg (hf n) (mul_nonneg hpos (hG n)),
    fun n => le_add_of_nonneg_right (mul_nonneg hpos (hG n)), ?_⟩
  intro n hn
  rw [generator_add, generator_mul]
  calc
    _ ≤ c * f n + G n + (c - b)⁻¹ * (b * G n) := by
      exact add_le_add ((hd n hn).trans (add_le_add
        (mul_le_mul_of_nonneg_right hac (hf n)) (hle n)))
        (mul_le_mul_of_nonneg_left (he n hn) hpos)
    _ = _ := by field_simp; ring

private lemma DriftBound.sum (s : Finset V) (F : V → (V → ℕ) → ℝ)
    (h : ∀ x ∈ s, DriftBound M (F x)) :
    DriftBound M (fun n => ∑ x ∈ s, F x n) := by
  induction s using Finset.induction_on with
  | empty => simpa using DriftBound.zero M
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))

private lemma DriftBound.sq_sum (s : Finset V) (F : V → (V → ℕ) → ℝ)
    (h : ∀ x ∈ s, DriftBound M (fun n => F x n ^ 2)) :
    DriftBound M (fun n => (∑ x ∈ s, F x n) ^ 2) := by
  have hsum := DriftBound.sum s (fun x n => F x n ^ 2) h
  refine (hsum.mul (Nat.cast_nonneg (α := ℝ) s.card)).mono fun n => ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => F x n)

-- Discount first at the majorant's rate, then use divergence of the jump times
-- to make the remaining exponential factor tend to zero.
private lemma DriftBound.ae_tendsto (hf : DriftBound M f) (hM : M.Assumptions)
    (hpos : ∀ n, 0 ≤ f n) (z : ℕ) :
    ∀ᵐ ω ∂M.inputMeasure, Tendsto
      (fun k => discountedState M z (2 * M.rootFitness) f k ω) atTop (𝓝 0) := by
  obtain ⟨F, b, hb, hF, hle, hd⟩ := hf
  let a := max b 0
  have ha : 0 ≤ a := le_max_right _ _
  have hgap : 0 < 2 * M.rootFitness - a :=
    sub_pos.mpr (max_lt hb (mul_pos two_pos hM.rootFitness_pos))
  obtain ⟨L, _, hL⟩ := exists_discounted_limit M z ha F hF fun n hn =>
    (hd n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hF n))
  filter_upwards [hL, ae_tendsto_jumpTime M z] with ω hl ht
  have hsmall := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hgap)
  have htend := hsmall.mul hl
  rw [zero_mul] at htend
  refine squeeze_zero (fun k => mul_nonneg (exp_nonneg _) (hpos _)) (fun k => ?_) htend
  simp only [discountedState, Function.comp_apply, ← mul_assoc, ← Real.exp_add]
  rw [show ∀ t, -((2 * M.rootFitness - a) * t) + -(a * t) =
    -(2 * M.rootFitness * t) from fun t => by ring]
  exact mul_le_mul_of_nonneg_left (hle _) (exp_nonneg _)

end Drift

private noncomputable def jumpVariance (M : Model V) (f : (V → ℕ) → ℝ) (n : V → ℕ) : ℝ :=
  ∑ e : Event V, M.eventRate e n * (f (eventSucc e n) - f n) ^ 2

private lemma generator_square (M : Model V) (f : (V → ℕ) → ℝ) (n : V → ℕ) :
    generator M (fun s => f s ^ 2) n =
      2 * f n * generator M f n + jumpVariance M f n := by
  unfold generator jumpVariance
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma generator_count (M : Model V) [DecidableRel M.graph.Adj] (x : V) (n : V → ℕ) :
    generator M (fun s => s x) n =
      M.fitness x * n x + influx M x (fun y => n y) := by
  rw [generator, coordinate_generator M x n (fun k => (k : ℝ)), Model.fitness]
  by_cases hz : n x = 0
  · simp [hz]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n x)]
    ring

private lemma jumpVariance_count (M : Model V) [DecidableRel M.graph.Adj] (x : V) (n : V → ℕ) :
    jumpVariance M (fun s => s x) n =
      ((M.birth x : ℝ) + M.death x) * n x + influx M x (fun y => n y) := by
  have h := coordinate_generator M x n (fun k => ((k : ℝ) - n x) ^ 2)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  rw [jumpVariance, h]
  by_cases hz : n x = 0
  · simp [hz]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n x)]
    ring

private lemma bound_count_and_variance (M : Model V) (hM : M.Assumptions)
    (hsink : ∀ y, ¬ M.graph.Adj M.target y) (x : V) :
    x ≠ M.target → DriftBound M (fun n => n x) ∧
      DriftBound M (jumpVariance M (fun n => n x)) := by
  classical
  induction x using (M.graph.isAcyclic_iff_wellFounded.mp hM.acyclic).induction with
  | h x ih =>
    intro hx
    have hfit : M.fitness x < 2 * M.rootFitness := by
      have hle : M.fitness x ≤ M.rootFitness := by
        by_cases h : x = M.root
        · subst x
          exact le_rfl
        exact (hM.fitness_lt x h hx).le
      linarith [hM.rootFitness_pos]
    have hin : DriftBound M (fun n => influx M x (fun y => n y)) := by
      refine DriftBound.sum (M.graph.parentsOf x) (fun y n => (M.trans y x : ℝ) * n y) ?_
      intro y hy
      have he := (M.graph.mem_parentsOf).mp hy
      have hne : y ≠ M.target := fun h => hsink x (h ▸ he)
      exact (ih y he hne).1.mul (M.trans y x).coe_nonneg
    have hc : DriftBound M (fun n => n x) :=
      hin.of_generator hfit (fun _ => Nat.cast_nonneg _) fun n _ => (generator_count M x n).le
    have h := hc.mul (add_nonneg (M.birth x).coe_nonneg (M.death x).coe_nonneg)
    exact ⟨hc, (h.add hin).mono fun n => (jumpVariance_count M x n).le⟩

private noncomputable def deviation (M : Model V) (x : V) (n : V → ℕ) : ℝ :=
  (n x : ℝ) - M.growthAmplitude x * n M.root

-- The path recursion cancels the contribution proportional to the root count.
private lemma generator_deviation (M : Model V) [DecidableRel M.graph.Adj]
    (hM : M.Assumptions) {x : V} (hxr : x ≠ M.root) (hx : x ≠ M.target) (n : V → ℕ)
    (hn : ∀ y, ¬ rootReachable M y → n y = 0) :
    generator M (deviation M x) n =
      M.fitness x * deviation M x n + influx M x (fun y => deviation M y n) := by
  have hgap := sub_pos.mpr (hM.fitness_lt x hxr hx)
  have hA : (M.rootFitness - M.fitness x) * M.growthAmplitude x = M.totalWeight x := by
    rw [Model.growthAmplitude, ite_eq_right hxr, mul_div_cancel₀ _ hgap.ne']
  have hsum : influx M x (fun y => deviation M y n) =
      influx M x (fun y => n y) - M.totalWeight x * n M.root := by
    rw [M.totalWeight_eq_sum_parents hM.acyclic hxr]
    unfold influx deviation
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hlin : generator M (deviation M x) n = generator M (fun s => s x) n -
      M.growthAmplitude x * generator M (fun s => s M.root) n := by
    unfold generator deviation
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hr : generator M (fun s => s M.root) n = M.rootFitness * n M.root :=
    root_generator M hM.acyclic n hn
  rw [hlin, generator_count M x, hr, hsum, ← hA, deviation]
  ring

private lemma bound_deviation_variance (M : Model V) (hM : M.Assumptions)
    (hsink : ∀ y, ¬ M.graph.Adj M.target y) (x : V) (hx : x ≠ M.target) :
    DriftBound M (jumpVariance M (deviation M x)) := by
  have hxv := (bound_count_and_variance M hM hsink x hx).2
  have hrv := (bound_count_and_variance M hM hsink M.root hM.root_ne_target).2
  have hb := (hxv.add (hrv.mul (sq_nonneg (M.growthAmplitude x)))).mul
    (by norm_num : (0 : ℝ) ≤ 2)
  refine hb.mono fun n => ?_
  unfold jumpVariance
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have hsq (a b c d p : ℝ) :
      (a - p * b - (c - p * d)) ^ 2 ≤ 2 * ((a - c) ^ 2 + p ^ 2 * (b - d) ^ 2) := by
    linarith only [sq_nonneg ((a - c) + p * (b - d))]
  unfold deviation
  refine (mul_le_mul_of_nonneg_left (hsq _ _ _ _ _) (M.eventRate_nonneg e n)).trans_eq ?_
  ring

private lemma cross_term {a b : ℝ} (h : a < b) (u v : ℝ) :
    2 * u * (a * u + v) ≤ (a + b) * u ^ 2 + (b - a)⁻¹ * v ^ 2 := by
  have hpos := sub_pos.mpr h
  have hsq := mul_nonneg (inv_pos.mpr hpos).le (sq_nonneg ((b - a) * u - v))
  have heq : (a + b) * u ^ 2 + (b - a)⁻¹ * v ^ 2 - 2 * u * (a * u + v) =
      (b - a)⁻¹ * ((b - a) * u - v) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (heq.symm ▸ hsq)

private lemma bound_deviation (M : Model V) (hM : M.Assumptions)
    (hsink : ∀ y, ¬ M.graph.Adj M.target y) (x : V) :
    x ≠ M.target → DriftBound M (fun n => deviation M x n ^ 2) := by
  classical
  induction x using (M.graph.isAcyclic_iff_wellFounded.mp hM.acyclic).induction with
  | h x ih =>
    intro hx
    by_cases hxr : x = M.root
    · subst x
      simpa [deviation, Model.growthAmplitude] using DriftBound.zero M
    have hlt := hM.fitness_lt x hxr hx
    have hin : DriftBound M (fun n => influx M x (fun y => deviation M y n) ^ 2) := by
      refine DriftBound.sq_sum (M.graph.parentsOf x)
        (fun y n => (M.trans y x : ℝ) * deviation M y n) ?_
      intro y hy
      have he := (M.graph.mem_parentsOf).mp hy
      have hne : y ≠ M.target := fun h => hsink x (h ▸ he)
      simp only [mul_pow]
      exact (ih y he hne).mul (sq_nonneg _)
    have hforce := (hin.mul (inv_pos.mpr (sub_pos.mpr hlt)).le).add
      (bound_deviation_variance M hM hsink x hx)
    refine hforce.of_generator (a := M.fitness x + M.rootFitness) (by linarith)
      (fun n => sq_nonneg _) ?_
    intro n hn
    rw [generator_square, generator_deviation M hM hxr hx n hn, ← add_assoc]
    exact add_le_add (cross_term hlt _ _) le_rfl

private lemma ae_tendsto_deviation (M : Model V) (hM : M.Assumptions)
    (hsink : ∀ y, ¬ M.graph.Adj M.target y) (z : ℕ) :
    ∀ᵐ ω ∂M.inputMeasure, ∀ x, x ≠ M.target →
      Tendsto (fun k => discountedState M z M.rootFitness (deviation M x) k ω) atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun hx => ?_
  have h := (bound_deviation M hM hsink x hx).ae_tendsto hM (fun n => sq_nonneg _) z
  filter_upwards [h] with ω hω
  have hsq : Tendsto
      (fun k => discountedState M z M.rootFitness (deviation M x) k ω ^ 2) atTop (𝓝 0) := by
    refine hω.congr fun k => ?_
    simp only [discountedState, mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
    congr 2
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero] using hsq.sqrt

end

/-- **Almost sure exponential growth of the non-target types.** Let `M` be a model whose type
graph is acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, in
which every type other than the root and the target is less fit than the root, `λ(x) < λ`, and
whose target has no outgoing edge. Start from `z` root cells. Then there is a random variable
`W` of the driving steps, whose law is the binomial–Erlang mixture with `z` trials, success
probability `λ/α` and rate `λ/α` (the law of a sum of `K` independent exponential variables of
rate `λ/α` with `K` binomial with `z` trials and success probability `λ/α`), such that for
almost every driving sequence `ω` of law `M.inputMeasure` and every type `x` other than the
target,

$$\lim_{t \to \infty} e^{-\lambda t} Z_x(t) = W(\omega)\, \Phi_x,$$

where `Φ_1 = 1` and `Φ_x = φ_x / (λ - λ(x))` for the other types.

Source: M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3. -/
public theorem ae_tendsto_population {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (hM : M.Assumptions) (hsink : ∀ y, ¬ M.graph.Adj M.target y) (z : ℕ) :
    ∃ W : (ℕ → ((V → ℕ) → V → ℕ) × ℝ) → ℝ,
      HasLaw W (binomialErlangMeasure z (M.rootFitness / M.birth M.root)
        (M.rootFitness / M.birth M.root)) M.inputMeasure ∧
      ∀ᵐ ω ∂M.inputMeasure, ∀ x, x ≠ M.target →
        Tendsto (fun t : ℝ => Real.exp (-(M.rootFitness * t)) * (M.population z ω t x : ℝ))
          atTop (𝓝 (W ω * M.growthAmplitude x))
    := by
  obtain ⟨W, hW, hroot⟩ := exists_ae_tendsto_root_hasLaw M hM z
  refine ⟨W, hW, ?_⟩
  filter_upwards [hroot, ae_tendsto_deviation M hM hsink z,
    ae_tendsto_population_of_tendsto_at_jumps M z hM.rootFitness_pos] with ω hr hd ht x hx
  apply ht
  have h := (hd x hx).add (hr.mul_const (M.growthAmplitude x))
  rw [zero_add] at h
  refine h.congr fun k => ?_
  unfold scaledRoot discountedState deviation
  ring

end WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted
