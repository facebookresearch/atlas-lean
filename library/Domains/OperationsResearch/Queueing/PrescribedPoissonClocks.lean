/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Domains.Biology.Epidemiology.StochasticSIRChain
import MathlibExt.Probability.Process.PoissonProcessInterarrival
import MathlibExt.Probability.Queueing.FiniteBirthDeathQueue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Cadlag
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Finite queues from two prescribed Poisson clocks

The arrival and service counts are fixed on the given probability space. We extract their
independent exponential gaps, run the two-channel next-event construction and keep track of
both internal clocks. A hidden bit makes a lost attempt a genuine event of the marked chain
without changing occupancy. An intertwining of generators transfers the Markov law to the
observed occupancy, even when conditioning on its whole natural past.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Probability.FiniteSingleServerQueue

/-- Rate of an occupancy increase; zero at capacity, with one source or finitely many machines. -/
@[expose] public def upwardRate (finiteSource : Bool) (M : ℕ) (arrivalRate : ℝ≥0)
    (n : Fin (M + 1)) : ℝ :=
  if n.val < M then (if finiteSource then ((M - n.val : ℕ) : ℝ) else 1) * arrivalRate else 0

/-- Rate of an occupancy decrease: the server runs exactly while the queue is nonempty. -/
@[expose] public def downwardRate (M : ℕ) (serviceRate : ℝ≥0) (n : Fin (M + 1)) : ℝ :=
  if 0 < n.val then serviceRate else 0

/-- Tridiagonal single-server generator on the occupancy states from zero through `M`. -/
@[expose] public def generator (finiteSource : Bool) (M : ℕ) (arrivalRate serviceRate : ℝ≥0) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun n m =>
    if n = m then -(upwardRate finiteSource M arrivalRate n + downwardRate M serviceRate n)
    else if n.val + 1 = m.val then upwardRate finiteSource M arrivalRate n
    else if m.val + 1 = n.val then downwardRate M serviceRate n else 0

/-- Internal clock time obtained by integrating a state-dependent speed along the path. -/
@[expose] public noncomputable def elapsed {Ω : Type*} (M : ℕ)
    (X : ℝ≥0 → Ω → Fin (M + 1)) (g : Fin (M + 1) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  Real.toNNReal (∫ s in (0 : ℝ)..(t : ℝ), g (X (Real.toNNReal s) ω))

/-- Accepted arrivals: all failures on machine time, or calendar-time attempts that found room. -/
@[expose] public noncomputable def arrivalCount {Ω : Type*} (finiteSource : Bool) (M : ℕ)
    (A : ℝ≥0 → Ω → ℕ) (X : ℝ≥0 → Ω → Fin (M + 1)) (t : ℝ≥0) (ω : Ω) : ℕ :=
  if finiteSource then A (elapsed M X (fun n => ((M - n.val : ℕ) : ℝ)) t ω) ω
  else ∑ k ∈ Finset.range (A t ω),
    if ((fun s => X s ω).leftLim (PoissonProcess.hittingTime A (k + 1) ω)).val < M
    then 1 else 0


open Set Filter Finset
open scoped ENNReal NNReal Topology
open MathlibExt.Biology.Epidemiology.StochasticSIR
open ProbabilityTheory.PoissonProcess

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma standardize {r : ℝ} (hr : 0 < r) : HasLaw (fun x : ℝ ↦
    r * x) (expMeasure 1) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, show (fun x : ℝ ↦ r * x) ⁻¹' Iic t =
    Iic (t / r) by ext x; exact (le_div_iff₀' hr).symm]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (expMeasure r).real _ = (expMeasure 1).real _
  rw [← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq hr, cdf_expMeasure_eq (by norm_num : (0 :
    ℝ) < 1)]
  simp only [show (0 ≤ t / r) ↔ 0 ≤ t by simpa using (le_div_iff₀ hr : 0 ≤ t / r ↔ _),
    show r * (t / r) = t by field_simp, one_mul]

-- Use rational evaluations to make the gap sequence a measurable function on the product
-- path space. The hitting times in the frozen statement use an infimum over all real times.
private def qtime (q : ℚ) := (q : ℝ).toNNReal

private def readHit (x : ℝ≥0 → ℕ) (k : ℕ) : ℝ≥0∞ := ⨅ q : ℚ, if k ≤ x (qtime q) then (qtime q :
    ℝ≥0∞) else ∞

private lemma hit_meas (k : ℕ) : Measurable (fun x ↦ readHit x k) := Measurable.iInf fun q ↦
    Measurable.ite (measurable_pi_apply (qtime q) measurableSet_Ici) measurable_const
    measurable_const

private def readGaps (r : ℝ) (x : ℝ≥0 → ℕ) (k : ℕ) :=
    r * ((readHit x (k + 1)).toReal - (readHit x k).toReal)

private lemma gaps_meas (r : ℝ) : Measurable (readGaps r) := measurable_pi_iff.mpr fun k ↦
    measurable_const.mul ((hit_meas (k + 1)).ennreal_toReal.sub (hit_meas k).ennreal_toReal)

omit [MeasurableSpace Ω] in
private lemma reaches {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hp : ∀ k, 0 < interarrival N k ω) (k : ℕ) :
    {t | k ≤ N t ω}.Nonempty := by
  cases k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k =>
    by_contra h
    have e := Set.not_nonempty_iff_eq_empty.mp h
    have H := hp k
    unfold interarrival hittingTime at H
    rw [e, NNReal.sInf_empty] at H
    simp at H

omit [MeasurableSpace Ω] in
private lemma read_hit_eq {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hm : Monotone fun t ↦ N t ω) (hp : ∀ k,
    0 < interarrival N k ω) (k : ℕ) :
    readHit (fun t ↦ N t ω) k = hittingTime N k ω := by
  have hn := reaches hp k
  apply le_antisymm
  · rw [hittingTime, ENNReal.coe_sInf hn]; refine le_iInf₂ fun t ht ↦ ?_
    by_contra! h
    obtain ⟨v, hv, hv'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hv))
    have qp : 0 ≤ (q : ℝ) := t.2.trans hq.le
    have qv : qtime q < v := by
      simpa [qtime, ← NNReal.coe_lt_coe, Real.toNNReal_of_nonneg qp] using hq'
    have tq : t ≤ qtime q := by
      rw [← NNReal.coe_le_coe]
      simpa [qtime, qp] using hq.le
    have le := iInf_le (fun q : ℚ ↦ if k ≤ N (qtime q) ω then (qtime q : ℝ≥0∞) else ∞) q
    rw [ite_eq_left (ht.trans (hm tq))] at le
    exact (not_lt_of_ge (le.trans (ENNReal.coe_le_coe.mpr qv.le))) hv'
  · apply le_iInf; intro q; split_ifs with h
    · exact ENNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) h)
    · exact le_top

private def unitGaps (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) (ω : Ω) (k : ℕ) := (r : ℝ) * interarrival N k ω

omit [IsProbabilityMeasure P] in
private lemma gaps_version {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (hr : 0 < r) :
    unitGaps N r =ᵐ[P] (readGaps r) ∘ (fun ω t ↦ N t ω) := by
  filter_upwards [hN.ae_monotone, ae_interarrival_pos hr (hN.hasLaw_interarrival hr)] with ω hm hp
  funext k; simp [unitGaps, readGaps, read_hit_eq hm hp, interarrival]

omit [IsProbabilityMeasure P] in
private lemma unit_law {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (hr : 0 < r) :
    HasLaw (unitGaps N r) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) P := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have h (k : ℕ) : HasLaw (fun ω ↦ unitGaps N r ω k) (expMeasure 1) P :=
    (standardize (NNReal.coe_pos.mpr hr)).comp (hN.hasLaw_interarrival hr k)
  exact ((hN.iIndepFun_interarrival hr).comp (fun _ x ↦ (r : ℝ) * x) (fun _ ↦
    measurable_const.mul measurable_id)).hasLaw_infinitePi h (aemeasurable_pi_iff.mpr fun k ↦
    (h k).aemeasurable)

-- Independence is transferred through the two countable readouts, before choosing versions.
private lemma clocks_law {A D : ℝ≥0 → Ω → ℕ} {a d : ℝ≥0} (hA : IsPoissonProcess A a P) (hD :
    IsPoissonProcess D d P) (ha : 0 < a) (hd : 0 < d)
    (hi : IndepFun (fun ω t ↦ A t ω) (fun ω t ↦ D t ω) P) : HasLaw (fun ω ↦ (unitGaps A a ω,
      unitGaps D d ω)) clockLaw P :=
  IndepFun.hasLaw_prod (unit_law hA ha) (unit_law hD hd) ((hi.comp (gaps_meas _) (gaps_meas
    _)).congr (gaps_version hA ha).symm (gaps_version hD hd).symm)

omit [MeasurableSpace Ω] in
private lemma hit_iff {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hm : Monotone fun t ↦ N t ω) (hp : ∀ k,
    0 < interarrival N k ω) (hc : IsCadlag fun t ↦ N t ω) (k : ℕ) (t : ℝ≥0) :
    hittingTime N k ω ≤ t ↔ k ≤ N t ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le (OrderBot.bddBelow _) h⟩
  by_contra! bad
  have ev : ∀ᶠ u in 𝓝[>] t, N u ω = N t ω := by simpa only [nhds_discrete, tendsto_pure] using
    (hc.isRightContinuous t).tendsto
  obtain ⟨v, htv, he⟩ := ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and ev).exists
  have bnd : v ≤ hittingTime N k ω := le_csInf (reaches hp k) fun u hu ↦ by
    by_contra! huv
    exact (not_lt_of_ge (hu.trans (hm huv.le))) (by change N v ω < k; simpa only [he] using bad)
  exact (not_lt_of_ge (bnd.trans h)) htv

omit [MeasurableSpace Ω] in
private lemma sum_gap {N : ℝ≥0 → Ω → ℕ} (r : ℝ≥0) (ω : Ω) (k : ℕ) : arrival (unitGaps N r ω) k =
    r * (hittingTime N k ω : ℝ) := by
  unfold arrival unitGaps
  rw [← Finset.mul_sum]
  exact congrArg ((r : ℝ)*·) (arrivalTime_interarrival N k ω)

/-! ### A marked state for lost arrival attempts

A rejected arrival must advance the supplied arrival clock even though occupancy has not
changed. A second, unobserved bit flips at each event, so that every clock ring is a genuine
transition of the marked chain. Projection forgets this bit.
-/

private abbrev Occ (M : ℕ) := Fin (M + 1)

private abbrev Marked (M : ℕ) := Occ M × Bool

private def up {M : ℕ} (i : Occ M) : Occ M := ⟨min (i.val + 1) M, by omega⟩

private def down {M : ℕ} (i : Occ M) : Occ M := ⟨i.val - 1, by have := i.isLt; omega⟩

private def supply (f : Bool) {M : ℕ} (i : Occ M) : ℝ := if f then (M - i.val : ℕ) else 1

private def busy {M : ℕ} (i : Occ M) : ℝ := if 0 < i.val then 1 else 0

private def channels (f : Bool) (M : ℕ) (a d : ℝ≥0) : TwoChannel (Marked M) where
  rate₁ x := supply f x.1 * a
  rate₂ x := busy x.1 * d
  target₁ x := (up x.1, !x.2)
  target₂ x := (down x.1, !x.2)
  target₁₂ x := (down (up x.1), !x.2)

private lemma valid (f : Bool) (M : ℕ) (a d : ℝ≥0) : (channels f M a d).IsValid := by
  constructor
  · intro x
    cases f
    · simp [channels, supply]
    · exact mul_nonneg (Nat.cast_nonneg _) a.2
  · intro x; simp only [channels, busy]; split_ifs <;> positivity
  · rintro ⟨i, b⟩ h; cases b <;> simp [channels] at h
  · rintro ⟨i, b⟩ h; cases b <;> simp [channels] at h

private lemma rate_eq (f : Bool) (M : ℕ) (a d : ℝ≥0) : generator f M a d =
    if f then finiteSourceRateMatrix M a d else mm1kRateMatrix M a d := by
  ext i j; have hi : i.val ≤ M := by have := i.isLt; omega
  have hj : j.val ≤ M := by have := j.isLt; omega
  cases f <;> simp only [Bool.false_eq_true, ite_false, ite_true, finiteSourceRateMatrix,
    mm1kRateMatrix, Matrix.of_apply, generator, upwardRate, downwardRate, Nat.cast_sub hi,
    Fin.ext_iff]
    <;> split_ifs <;> first | (exfalso; omega) | rfl | ring_nf
  all_goals
    have eq : i.val = M := by omega
    rw [eq]; ring

private lemma rate_valid (f : Bool) (M : ℕ) (a d : ℝ≥0) : IsRateMatrix (generator f M a d) := by
  rw [rate_eq]; cases f
  · exact isRateMatrix_mm1kRateMatrix a.2 d.2
  · exact isRateMatrix_finiteSourceRateMatrix a.2 d.2

private def observe (M : ℕ) : Matrix (Marked M) (Occ M) ℝ := fun x j ↦ if x.1 = j then 1 else 0

private lemma row_action {ι : Type*} [Fintype ι] [DecidableEq ι] (K : TwoChannel ι) (hK :
    K.IsValid) (x : ι) (v : ι → ℝ) :
    ∑ y, K.rateMatrix x y * v y =
      K.rate₁ x * (v (K.target₁ x) - v x) + K.rate₂ x * (v (K.target₂ x) - v x) := by
  classical
  have eq (y : ι) : K.rateMatrix x y * v y = (if x =
    y then -(K.totalRate x) * v x else 0) + (if K.target₁ x =
    y then K.rate₁ x * v y else 0) + (if K.target₂ x = y then K.rate₂ x * v y else 0) := by
    by_cases h : y = x
    · subst y
      rw [TwoChannel.rateMatrix_diag]
      split_ifs <;> simp_all [hK.rate₁_eq_zero, hK.rate₂_eq_zero]
    · rw [TwoChannel.rateMatrix, ite_eq_right h, ite_eq_right (Ne.symm h)]
      split_ifs <;> ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_add_distrib]
  simp [TwoChannel.totalRate]
  ring

private lemma intertwine (f : Bool) (M : ℕ) (a d : ℝ≥0) :
    (channels f M a d).rateMatrix * observe M = observe M * generator f M a d := by
  ext x j; rw [Matrix.mul_apply, Matrix.mul_apply, row_action _ (valid ..)]
  simp only [observe, ite_mul, one_mul, zero_mul, sum_ite_eq, channels, generator, upwardRate,
    downwardRate, busy, supply]
  rcases x with ⟨i, b⟩; dsimp only
  have h : i.val ≤ M := by have := i.isLt; omega
  have hj : j.val ≤ M := by have := j.isLt; omega
  have hi : i ∈ (Finset.univ : Finset (Occ M)) := Finset.mem_univ _
  simp only [hi, ite_true]
  have u : up i = j ↔ min (i.val + 1) M = j.val := Fin.ext_iff
  have e : down i = j ↔ i.val - 1 = j.val := Fin.ext_iff
  simp only [u, e, Fin.ext_iff]
  cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    <;> split_ifs <;> first | (exfalso; omega) | ring

open scoped Matrix.Norms.Operator in
private lemma intertwine_exp {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    {L : Matrix S S ℝ} {B : Matrix S T ℝ} {Q : Matrix T T ℝ} (eq : L * B = B * Q) (t : ℝ) :
    NormedSpace.exp (t • L) * B = B * NormedSpace.exp (t • Q) := by
  have poweq (k : ℕ) : (t • L) ^ k * B = B * (t • Q) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, Matrix.smul_mul, eq, ← Matrix.mul_smul,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have left := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L)).map
    (Matrix.addMonoidHomMulRight B) (by change Continuous fun X : Matrix S S ℝ ↦ X * B; fun_prop)
  have right := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map
    (Matrix.addMonoidHomMulLeft B) (by change Continuous fun X : Matrix T T ℝ ↦ B * X; fun_prop)
  apply left.unique
  convert right using 1
  · funext k
    change ((k.factorial : ℝ)⁻¹ • (t • L) ^ k) * B = B * ((k.factorial : ℝ)⁻¹ • (t • Q) ^ k)
    rw [Matrix.smul_mul, Matrix.mul_smul, poweq]
  · rfl

/-! ### Pathwise accounting at event epochs -/

private structure Tape (e : ℕ → ℝ) (k : ℕ) (u r : ℝ) (tail : ℕ → ℝ) : Prop where
  last : arrival e k ≤ u
  next : u + r = arrival e (k + 1)
  pos : 0 < r
  unused : ∀ j, tail j = e (k + 1 + j)

private lemma tape_init {e : ℕ → ℝ} (hp : ∀ j, 0 < e j) : Tape e 0 0 (e 0) (seqTail e) := by
  constructor <;> simp [arrival, seqTail, hp, Nat.add_comm]

private lemma Tape.fire {e : ℕ → ℝ} {k : ℕ} {u r : ℝ} {z : ℕ → ℝ} (h : Tape e k u r z) (hp : ∀ j,
    0 < e j) : Tape e (k + 1) (u + r) (z 0) (seqTail z) := by
  refine ⟨h.next.ge, ?_, by simpa [h.unused] using hp (k + 1), ?_⟩
  · rw [arrival_succ e (k + 1), h.next, h.unused, Nat.add_zero]
  · intro j; unfold seqTail; rw [h.unused]; congr 1; omega

private lemma Tape.wait {e : ℕ → ℝ} {k : ℕ} {u r g : ℝ} {z : ℕ → ℝ} (h : Tape e k u r z) (h0 : 0 ≤
    g) (hlt : g < r) : Tape e k (u + g) (r - g) z := by
  exact ⟨by linarith [h.last], by linarith [h.next], sub_pos.mpr hlt, h.unused⟩
section
variable {ι : Type*} (K : TwoChannel ι)

private def hit₁ (y : ι) (r : ℝ × ℝ) : ℕ := if K.rate₂ y * r.1 ≤ K.rate₁ y * r.2 then 1 else 0

private def hit₂ (y : ι) (r : ℝ × ℝ) : ℕ := if K.rate₁ y * r.2 ≤ K.rate₂ y * r.1 then 1 else 0

private def ticks (hit : ι → ℝ × ℝ → ℕ) (p : ι × ClockConfig) (n : ℕ) :=
  ∑ k ∈ range n, hit (K.config k p).1 (K.config k p).2.1

private abbrev k₁ (p : ι × ClockConfig) (n : ℕ) := ticks K (hit₁ K) p n

private abbrev k₂ (p : ι × ClockConfig) (n : ℕ) := ticks K (hit₂ K) p n

private lemma ticks_succ (hit : ι → ℝ × ℝ → ℕ) (p : ι × ClockConfig) (n : ℕ) :
    ticks K hit p (n + 1) = ticks K hit p n + hit (K.config n p).1 (K.config n p).2.1 :=
      sum_range_succ ..

private lemma ticks_cover (p : ι × ClockConfig) (n : ℕ) : n ≤ k₁ K p n + k₂ K p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold k₁ k₂ at *; rw [ticks_succ K (hit₁ K), ticks_succ K (hit₂ K)]
    unfold hit₁ hit₂ at *; split_ifs <;> first | omega | (exfalso; linarith)

private lemma tape_step {y : ι} {c : ClockConfig} {e₁ e₂ : ℕ → ℝ} {i j : ℕ} {u v : ℝ} (hK :
    K.IsValid) (hy : K.totalRate y ≠ 0)
    (p₁ : ∀ k, 0 < e₁ k) (p₂ : ∀ k, 0 < e₂ k) (t₁ : Tape e₁ i u c.1.1 c.2.1) (t₂ :
      Tape e₂ j v c.1.2 c.2.2) :
    let z := K.nextClock y c; let h := K.dur y c.1
    (Tape e₁ (i + (if K.rate₂ y * c.1.1 ≤
      K.rate₁ y * c.1.2 then 1 else 0)) (u + K.rate₁ y * h) z.1.1 z.2.1) ∧
    (Tape e₂ (j + (if K.rate₁ y * c.1.2 ≤
      K.rate₂ y * c.1.1 then 1 else 0)) (v + K.rate₂ y * h) z.1.2 z.2.2) := by
  dsimp only; rw [TwoChannel.dur, ite_eq_right hy]
  rcases hK.jump_cases hy t₁.pos t₂.pos with ⟨h, ha⟩ | ⟨h, h', hb⟩ | ⟨h, h', ha, hb, eq⟩
  · have g : K.rate₂ y * (c.1.1 / K.rate₁ y) < c.1.2 := by rwa [mul_div_assoc', div_lt_iff₀ ha,
      mul_comm _ (K.rate₁ y)]
    simp only [TwoChannel.nextClock, TwoChannel.hold, hy, h, h.le, not_le.mpr h, ↓reduceIte,
      Nat.add_zero, mul_div_cancel₀ _ ha.ne']
    exact ⟨t₁.fire p₁, t₂.wait (mul_nonneg (hK.rate₂_nonneg _) (div_nonneg t₁.pos.le ha.le)) g⟩
  · have g : K.rate₁ y * (c.1.2 / K.rate₂ y) < c.1.1 := by rwa [mul_div_assoc', div_lt_iff₀ hb,
      mul_comm _ (K.rate₂ y)]
    simp only [TwoChannel.nextClock, TwoChannel.hold, hy, h, h', h'.le, not_le.mpr h', ↓reduceIte,
      Nat.add_zero, mul_div_cancel₀ _ hb.ne']
    exact ⟨t₁.wait (mul_nonneg (hK.rate₁_nonneg _) (div_nonneg t₂.pos.le hb.le)) g, t₂.fire p₂⟩
  · simp only [TwoChannel.nextClock, TwoChannel.hold, hy, h, h', le_of_not_gt h, le_of_not_gt h',
      ↓reduceIte, eq, mul_div_cancel₀ _ ha.ne']
    exact ⟨t₁.fire p₁, t₂.fire p₂⟩

private lemma tapes (hK : K.IsValid) (ha : ∀ y, K.totalRate y ≠ 0) (x : ι) {e₁ e₂ : ℕ → ℝ} (h₁ :
    ∀ k, 0 < e₁ k) (h₂ : ∀ k, 0 < e₂ k) (n : ℕ) :
    let p := (x, initClock e₁ e₂); let c := (K.config n p).2
    Tape e₁ (k₁ K p n) (K.internal₁ p n) c.1.1 c.2.1 ∧
      Tape e₂ (k₂ K p n) (K.internal₂ p n) c.1.2 c.2.2 := by
  classical
  induction n with
  | zero => simpa [k₁, k₂, ticks, TwoChannel.internal₁, TwoChannel.internal₂,
    initClock] using And.intro (tape_init h₁) (tape_init h₂)
  | succ n ih =>
    let p := (x, initClock e₁ e₂)
    let y := (K.config n p).1
    let c := (K.config n p).2
    have h := tape_step K (y := y) hK (ha _) h₁ h₂ ih.1 ih.2
    dsimp only
    unfold k₁ k₂
    rw [ticks_succ K (hit₁ K), ticks_succ K (hit₂ K), TwoChannel.config_succ']
    simpa only [TwoChannel.internal₁, TwoChannel.internal₂, sum_range_succ, TwoChannel.step, hit₁,
      hit₂, y, p] using h
end

/-! ### Interpolation of the clock chain -/

private lemma active {M : ℕ} (hM : 0 < M) (f : Bool) {a d : ℝ≥0} (ha : 0 < a) (hd : 0 < d) (x :
    Marked M) : (channels f M a d).totalRate x ≠ 0 := by
  have ar : (0 : ℝ) < a := ha; have dr : (0 : ℝ) < d := hd
  apply ne_of_gt; rcases x with ⟨i, b⟩; by_cases h : 0 < i.val
  · have nn := (valid f M a d).rate₁_nonneg (i, b)
    change 0 < _ + busy i * d; simp only [busy, h, ite_true, one_mul]; linarith
  · have z : i.val = 0 := by omega
    apply add_pos_of_pos_of_nonneg _ ((valid f M a d).rate₂_nonneg (i, b))
    cases f
    · change 0 < 1 * (a : ℝ); rwa [one_mul]
    · change 0 < ((M - i.val : ℕ) : ℝ) * a
      rw [z, Nat.sub_zero]; exact mul_pos (Nat.cast_pos.mpr hM) ar

private lemma bounded_rates (f : Bool) (M : ℕ) (a d : ℝ≥0) (x : Marked M) :
    (channels f M a d).rate₁ x ≤ (M + 1 : ℕ) * a ∧ (channels f M a d).rate₂ x ≤ d := by
  constructor
  · cases f <;> simp only [channels, supply, ite_true, ite_false, Bool.false_eq_true]
    all_goals apply mul_le_mul_of_nonneg_right _ a.2
    · exact_mod_cast (by omega : 1 ≤ M + 1)
    · exact_mod_cast (by omega : M - x.1.val ≤ M + 1)
  · simp only [channels, busy]; split_ifs <;> simp

private structure Epochs {S : Type*} (T : ℕ → ℝ≥0) (y : ℕ → S) (X : ℝ≥0 → S) : Prop where
  zero : T 0 = 0
  strict : StrictMono T
  unbounded : ∀ t, ∃ n, t < T n
  interval : ∀ n t, T n ≤ t → t < T (n + 1) → X t = y n

private lemma Epochs.cover {S : Type*} {T : ℕ → ℝ≥0} {y : ℕ → S} {X : ℝ≥0 → S} (h :
    Epochs T y X) (t : ℝ≥0) : ∃ n, T n ≤ t ∧ t < T (n + 1) := by
  have e : ∃ n, t < T (n + 1) := by
    obtain ⟨k, hk⟩ := h.unbounded t
    exact ⟨k, hk.trans (h.strict (Nat.lt_succ_self _))⟩
  refine ⟨Nat.find e, ?_, Nat.find_spec e⟩
  generalize he : Nat.find e = j
  cases j with
  | zero => simp [h.zero]
  | succ j => exact le_of_not_gt (Nat.find_min e (show j < Nat.find e by omega))

private lemma Epochs.pre {S : Type*} [TopologicalSpace S] {T : ℕ → ℝ≥0} {y : ℕ → S} {X : ℝ≥0 →
    S} (h : Epochs T y X) {n : ℕ} {t : ℝ≥0} (h1 : T n < t) (h2 : t ≤ T (n + 1)) :
    Tendsto X (𝓝[<] t) (𝓝 (y n)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1), self_mem_nhdsWithin] with u hu hu'
  exact (h.interval n u (show T n < u from hu).le ((show u < t from hu').trans_le h2)).symm

private lemma Epochs.cadlag {S : Type*} [TopologicalSpace S] {T : ℕ → ℝ≥0} {y : ℕ → S} {X : ℝ≥0 →
    S} (h : Epochs T y X) : IsCadlag X := by
  constructor
  · intro t
    obtain ⟨n, hn, hn'⟩ := h.cover t
    change Tendsto X _ (𝓝 (X t))
    rw [h.interval n t hn hn']
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn'),
      self_mem_nhdsWithin] with u hu hu'
    exact (h.interval n u (hn.trans (show t < u from hu').le) hu).symm
  · intro t; obtain ⟨n, hn, hn'⟩ := h.cover t
    rcases hn.lt_or_eq with hl | he
    · exact ⟨_, h.pre hl hn'.le⟩
    · subst t; cases n with
      | zero => exact ⟨y 0, by simp [h.zero, nhdsWithin]⟩
      | succ k => exact ⟨_, h.pre (h.strict (Nat.lt_succ_self k)) le_rfl⟩

private lemma Epochs.left {S : Type*} [TopologicalSpace S] [T2Space S] {T : ℕ → ℝ≥0} {y : ℕ →
    S} {X : ℝ≥0 → S} (h : Epochs T y X) (n : ℕ) : X.leftLim (T (n + 1)) = y n := by
  have ht : T n < T (n + 1) := h.strict (Nat.lt_succ_self n)
  have : (𝓝[<] T (n + 1)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, ht⟩
  exact leftLim_eq_of_tendsto (h.pre ht le_rfl)

private lemma Epochs.map {S R : Type*} {T : ℕ → ℝ≥0} {y : ℕ → S} {X : ℝ≥0 → S} (h :
    Epochs T y X) (g : S → R) : Epochs T (g ∘ y) (g ∘ X) := ⟨h.zero, h.strict,
    h.unbounded, fun n t ht ht' ↦ congrArg g (h.interval n t ht ht')⟩

private lemma Epochs.integral {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {T : ℕ → ℝ≥0} {y : ℕ → S} {X : ℝ≥0 → S} (h : Epochs T y X) (hX : Measurable X)
    (g : S → ℝ) (n : ℕ) (t : ℝ≥0) (hlo : T n ≤ t) (hhi : t ≤ T (n + 1)) :
    ∫ s in (0 : ℝ)..t, g (X s.toNNReal) =
      ∑ k ∈ range n, g (y k) * ((T (k + 1) : ℝ) - T k) + g (y n) * ((t : ℝ) - T n) := by
  have interval (k : ℕ) (v : ℝ≥0) (hv : T k ≤ v) (hv' : v ≤ T (k + 1)) :
      ∫ s in (T k : ℝ)..v, g (X s.toNNReal) = g (y k) * ((v : ℝ) - T k) := by
    apply TwoChannel.integral_eq_of_forall_Ico (NNReal.coe_le_coe.mpr hv)
    intro s hs
    congr 1
    apply h.interval
    · rw [← NNReal.coe_le_coe, Real.toNNReal_of_nonneg ((T k).2.trans hs.1)]
      exact hs.1
    · rw [← NNReal.coe_lt_coe, Real.toNNReal_of_nonneg ((T k).2.trans hs.1)]
      exact hs.2.trans_le hv'
  have int (a b : ℝ) : IntervalIntegrable (fun s ↦ g (X s.toNNReal)) volume a b := by
    obtain ⟨C, hC⟩ := (Set.finite_range g).isBounded.exists_norm_le
    exact (intervalIntegrable_const (c := C)).mono_fun (((measurable_of_countable g).comp
      (hX.comp measurable_real_toNNReal)).aestronglyMeasurable) (ae_of_all _ fun s ↦
      (hC _ ⟨_, rfl⟩).trans (le_abs_self C))
  induction n generalizing t with
  | zero => simpa [h.zero] using interval 0 t hlo hhi
  | succ n ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 (T (n + 1))) (int _ t),
      ih _ (h.strict.monotone (Nat.le_succ _)) le_rfl, interval _ _ hlo hhi, sum_range_succ]

section Trace
variable {M : ℕ} (f : Bool) (a d : ℝ≥0) (x : Marked M) (e₁ e₂ : ℕ → ℝ)

private abbrev K := channels f M a d

private abbrev cfg := (x, initClock e₁ e₂)

private abbrev E := (K f a d).eventTime (cfg x e₁ e₂)

private abbrev Y (n : ℕ) := ((K f a d).config n (cfg x e₁ e₂)).1

private abbrev R (n : ℕ) := ((K f a d).config n (cfg x e₁ e₂)).2.1

private abbrev dur (n : ℕ) := (K f a d).dur (Y f a d x e₁ e₂ n) (R f a d x e₁ e₂ n)

private abbrev U (n : ℕ) := (K f a d).internal₁ (cfg x e₁ e₂) n

private abbrev V (n : ℕ) := (K f a d).internal₂ (cfg x e₁ e₂) n

private abbrev countA (n : ℕ) := k₁ (K f a d) (cfg x e₁ e₂) n

private abbrev countD (n : ℕ) := k₂ (K f a d) (cfg x e₁ e₂) n

private abbrev path := (K f a d).path x (initClock e₁ e₂)
end Trace

-- A clock representation records both its strictly positive gaps and the level criterion,
-- with physical time multiplied by the rate. All statements below are pathwise.
private structure Represents (N : ℝ≥0 → ℕ) (r : ℝ≥0) (e : ℕ → ℝ) : Prop where
  gaps : ∀ k, 0 < e k
  level : ∀ (k : ℕ) (t : ℝ≥0), arrival e k ≤ (r : ℝ) * t ↔ k ≤ N t
  hits : ∀ k, arrival e k = r * (hittingTime (fun t (_ : Unit) ↦ N t) k () : ℝ)

omit [MeasurableSpace Ω] in
private lemma represents {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) {ω : Ω} (hm : Monotone fun t ↦
    N t ω) (hp : ∀ k, 0 < interarrival N k ω) (hc : IsCadlag fun t ↦ N t ω) : Represents (fun t ↦
    N t ω) r (unitGaps N r ω) := by
  refine ⟨fun k ↦ mul_pos (NNReal.coe_pos.mpr hr) (hp k), fun k t ↦ ?_, sum_gap r ω⟩
  rw [sum_gap, mul_le_mul_iff_right₀ (NNReal.coe_pos.mpr hr), NNReal.coe_le_coe]
  exact hit_iff hm hp hc k t

private lemma Represents.bracket {N : ℝ≥0 → ℕ} {r : ℝ≥0} {e : ℕ → ℝ} (h : Represents N r e) {k :
    ℕ} {t : ℝ≥0} (h1 : arrival e k ≤ r * (t : ℝ)) (h2 : (r : ℝ) * t < arrival e (k + 1)) : N t =
    k := by
  have h₁ := (h.level k t).mp h1
  have h₂ := mt (h.level (k + 1) t).mpr (not_le.mpr h2)
  omega
section
variable {M : ℕ} {f : Bool} {a d : ℝ≥0} {x : Marked M} {e₁ e₂ : ℕ → ℝ}

private lemma duration_pos (hM : 0 < M) (ha : 0 < a) (hd : 0 < d) (h₁ : ∀ k, 0 < e₁ k) (h₂ : ∀ k,
    0 < e₂ k) (n : ℕ) : 0 < dur f a d x e₁ e₂ n := by
  have T := tapes (K f a d) (valid ..) (active hM f ha hd) x h₁ h₂ n
  rw [dur, TwoChannel.dur, ite_eq_right (active hM f ha hd _)]
  exact ((valid f M a d).hold_bounds (active hM f ha hd _) T.1.pos T.2.pos).1

-- At a finite deadline the two original clocks have made only finitely many rings.
-- Every marked event consumes at least one of them, including a lost attempt.
private lemma epochs {A D : ℝ≥0 → ℕ} (hA : Represents A a e₁) (hD : Represents D d e₂) (hM : 0 < M)
    (ha : 0 < a) (hd : 0 < d) :
    Epochs (fun n ↦ (E f a d x e₁ e₂ n).toNNReal) (Y f a d x e₁ e₂) (path f a d x e₁ e₂) := by
  let p := cfg x e₁ e₂; let L := K (M := M) f a d
  have hpos := duration_pos (f := f) (x := x) hM ha hd hA.gaps hD.gaps
  have nn (n : ℕ) : 0 ≤ L.eventTime p n := sum_nonneg fun k _ ↦ (hpos k).le
  have cn (n : ℕ) : ((L.eventTime p n).toNNReal : ℝ) = L.eventTime p n := Real.coe_toNNReal _ (nn n)
  refine ⟨by simp [E, TwoChannel.eventTime], strictMono_nat_of_lt_succ (fun n ↦ ?_), fun t ↦
    ?_, fun n t h h' ↦ ?_⟩
  · change (L.eventTime p n).toNNReal < (L.eventTime p (n + 1)).toNNReal
    rw [← NNReal.coe_lt_coe, cn, cn, TwoChannel.eventTime_succ]
    exact lt_add_of_pos_right _ (hpos n)
  · let m := ((M + 1 : ℕ) : ℝ≥0); let n := A (m * t) + D t + 1
    refine ⟨n, ?_⟩; by_contra! bad
    have time : L.eventTime p n ≤ t := by rw [← cn]; exact NNReal.coe_le_coe.mpr bad
    have T := tapes L (valid ..) (active hM f ha hd) x hA.gaps hD.gaps n
    have b₁ : L.internal₁ p n ≤ (m : ℝ) * a * L.eventTime p n := by
      unfold TwoChannel.internal₁ TwoChannel.eventTime
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (bounded_rates f M a d _).1 (hpos k).le
    have b₂ : L.internal₂ p n ≤ (d : ℝ) * L.eventTime p n := by
      unfold TwoChannel.internal₂ TwoChannel.eventTime
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (bounded_rates f M a d _).2 (hpos k).le
    have le₁ := (hA.level _ (m * t)).mp (T.1.last.trans (b₁.trans (by
      rw [NNReal.coe_mul, ← mul_assoc, mul_comm (a : ℝ) (m : ℝ)]
      exact mul_le_mul_of_nonneg_left time (mul_nonneg m.2 a.2))))
    have le₂ := (hD.level _ t).mp (T.2.last.trans (b₂.trans (mul_le_mul_of_nonneg_left time d.2)))
    have sum := ticks_cover L p n
    change n ≤ k₁ L p n + k₂ L p n at sum
    change k₁ L p n ≤ A (m * t) at le₁
    change k₂ L p n ≤ D t at le₂
    have := add_le_add le₁ le₂
    exact (Nat.not_succ_le_self _ (sum.trans this)).elim
  · apply TwoChannel.path_eq_config
    all_goals rw [TwoChannel.ctmcJumpTime_steps_eq _ _ _ (fun _ _ ↦ active hM f ha hd _) (fun k ↦
      (hpos k).le)]
    · exact ENNReal.coe_le_coe.mpr h
    · exact ENNReal.coe_lt_coe.mpr h'

private lemma time_integrals {A D : ℝ≥0 → ℕ} (hA : Represents A a e₁) (hD : Represents D d e₂)
    (hM : 0 < M) (ha : 0 < a) (hd : 0 < d) (n : ℕ) (t : ℝ≥0)
    (hlo : (E f a d x e₁ e₂ n).toNNReal ≤ t) (hhi : t ≤ (E f a d x e₁ e₂ (n + 1)).toNNReal) :
    let z := fun u ↦ (path f a d x e₁ e₂ u).1
    let y := (Y f a d x e₁ e₂ n)
    let s := E f a d x e₁ e₂ n
    (a : ℝ) * (elapsed M (fun u (_ : Unit) ↦ z u) (supply f) t () : ℝ) =
      U f a d x e₁ e₂ n + (K f a d).rate₁ y * (t - s) ∧
    (d : ℝ) * (elapsed M (fun u (_ : Unit) ↦ z u) busy t () : ℝ) =
      V f a d x e₁ e₂ n + (K f a d).rate₂ y * (t - s) := by
  intro z y s; let L := K (M := M) f a d; let p := cfg x e₁ e₂
  have h := epochs (f := f) (x := x) hA hD hM ha hd
  have hm : Measurable (path f a d x e₁ e₂) := measurable_ctmcPath_uncurry x |>.comp
    (measurable_id.prodMk measurable_const)
  have hp := duration_pos (f := f) (x := x) hM ha hd hA.gaps hD.gaps
  have nn (n : ℕ) : 0 ≤ E f a d x e₁ e₂ n := sum_nonneg fun k _ ↦ (hp k).le
  have eq (r : ℝ) (g : Occ M → ℝ) (h0 : ∀ i, 0 ≤ g i) : r * (elapsed M (fun u (_ : Unit) ↦
    z u) g t () : ℝ) =
      ∑ j ∈ range n, (g (Y f a d x e₁ e₂ j).1 * r) * dur f a d x e₁ e₂ j + (g y.1 * r) * (t - s) :=
        by
    have ir := h.integral hm (fun v ↦ g v.1) n t hlo hhi
    have pos : 0 ≤ ∫ u in (0 : ℝ)..t, g (z u.toNNReal) := intervalIntegral.integral_nonneg t.2
      (fun u _ ↦ h0 _)
    unfold elapsed
    rw [Real.coe_toNNReal _ pos]
    rw [show (∫ u in (0 : ℝ)..t, g (z u.toNNReal)) = _ from ir]
    have cn (j : ℕ) : ((E f a d x e₁ e₂ j).toNNReal : ℝ) = E f a d x e₁ e₂ j :=
      Real.coe_toNNReal _ (nn j)
    simp only [cn]
    simp only [E, TwoChannel.eventTime_succ, add_sub_cancel_left]
    rw [mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl; intro j _; ring
    · ring
  exact ⟨eq a (supply f) (fun i ↦ by cases f <;> simp [supply]),
    eq d busy (fun i ↦ by simp only [busy]; split_ifs <;> norm_num)⟩
end

section
variable {M : ℕ} {f : Bool} {a d : ℝ≥0} {x : Marked M} {e₁ e₂ : ℕ → ℝ} {A D : ℝ≥0 → ℕ}

private abbrev occPath (f : Bool) (a d : ℝ≥0) (x : Marked M) (e₁ e₂ : ℕ → ℝ) := fun t ↦
    (path f a d x e₁ e₂ t).1

private lemma segment_counts (hA : Represents A a e₁) (hD : Represents D d e₂) (hM : 0 < M) (ha :
    0 < a) (hd : 0 < d) (n : ℕ) (t : ℝ≥0)
    (lo : (E f a d x e₁ e₂ n).toNNReal ≤ t) (hi : t < (E f a d x e₁ e₂ (n + 1)).toNNReal) :
    let z := fun u (_ : Unit) ↦ occPath f a d x e₁ e₂ u
    A (elapsed M z (supply f) t ()) = countA f a d x e₁ e₂ n ∧ D (elapsed M z busy t ()) =
      countD f a d x e₁ e₂ n := by
  intro z
  let L := K (M := M) f a d
  let y := Y f a d x e₁ e₂ n
  let r := R f a d x e₁ e₂ n
  let b := dur f a d x e₁ e₂ n; let δ := (t : ℝ) - E f a d x e₁ e₂ n
  have T := tapes L (valid ..) (active hM f ha hd) x hA.gaps hD.gaps n
  have H := (valid f M a d).hold_bounds (active hM f ha hd y) T.1.pos T.2.pos
  have nn (k : ℕ) : 0 ≤ E f a d x e₁ e₂ k := sum_nonneg fun j _ ↦ (duration_pos (f := f) (x :=
    x) hM ha hd hA.gaps hD.gaps j).le
  have dl : 0 ≤ δ := by
    change 0 ≤ (t : ℝ) - _
    rw [sub_nonneg]
    simpa only [Real.coe_toNNReal _ (nn n)] using (NNReal.coe_le_coe.mpr lo)
  have du : δ < L.hold y r := by
    have hi' := NNReal.coe_lt_coe.mpr hi
    rw [Real.coe_toNNReal _ (nn _)] at hi'
    change (t : ℝ) < L.eventTime (cfg x e₁ e₂) (n + 1) at hi'
    rw [TwoChannel.eventTime_succ, TwoChannel.dur, ite_eq_right (active hM f ha hd y)] at hi'
    change (t : ℝ) - L.eventTime (cfg x e₁ e₂) n < L.hold y r
    apply sub_lt_iff_lt_add.mpr
    rw [add_comm]; exact hi'
  have between (c v : ℝ) (hc : 0 ≤ c) (hv : 0 < v) (hb : c * L.hold y r ≤ v) : 0 ≤ c * δ ∧
    c * δ < v := by
    refine ⟨mul_nonneg hc dl, ?_⟩; rcases hc.eq_or_lt with eq | lt
    · simp [← eq, hv]
    · exact (mul_lt_mul_of_pos_left du lt).trans_le hb
  have b₁ := between _ _ ((valid f M a d).rate₁_nonneg y) T.1.pos H.2.1
  have b₂ := between _ _ ((valid f M a d).rate₂_nonneg y) T.2.pos H.2.2
  have I := time_integrals (f := f) (x := x) hA hD hM ha hd n t lo hi.le
  constructor
  · apply hA.bracket <;> rw [I.1]
    · exact T.1.last.trans (le_add_of_nonneg_right b₁.1)
    · exact (add_lt_add_right b₁.2 _).trans_eq T.1.next
  · apply hD.bracket <;> rw [I.2]
    · exact T.2.last.trans (le_add_of_nonneg_right b₂.1)
    · exact (add_lt_add_right b₂.2 _).trans_eq T.2.next

-- The loss clock uses calendar time even while full. Its actual hitting time, not a
-- fresh arrival with the same law, is the epoch at which the acceptance test is applied.
private lemma clock_at_attempt (hA : Represents A a e₁) (hD : Represents D d e₂) (hM : 0 < M) (ha :
    0 < a) (hd : 0 < d) (n : ℕ)
    (hring : hit₁ (K false a d) (Y false a d x e₁ e₂ n) (R false a d x e₁ e₂ n) = 1) :
    hittingTime (fun t (_ : Unit) ↦ A t) (countA false a d x e₁ e₂ n + 1) () =
      (E false a d x e₁ e₂ (n + 1)).toNNReal := by
  let L := K (M := M) false a d
  let p := cfg x e₁ e₂
  let y := (L.config n p).1
  let r := (L.config n p).2.1
  have T := tapes L (valid ..) (active hM false ha hd) x hA.gaps hD.gaps n
  have h₁ : ∀ z, L.rate₁ z = a := fun z ↦ by simp [L, channels, supply]
  have hu : L.internal₁ p n = a * L.eventTime p n := by
    unfold TwoChannel.internal₁ TwoChannel.eventTime
    simp only [h₁, mul_sum]
  have flag : L.rate₂ y * r.1 ≤ L.rate₁ y * r.2 := by
    change hit₁ L y r = 1 at hring
    by_contra! bad
    simp [hit₁, not_le.mpr bad] at hring
  have consumed : (a : ℝ) * L.dur y r = r.1 := by
    rw [TwoChannel.dur, ite_eq_right (active hM false ha hd y), TwoChannel.hold]
    simp only [not_lt.mpr flag, ite_false]
    split_ifs <;> rw [h₁, mul_div_cancel₀ _ (NNReal.coe_pos.mpr ha).ne']
  have hits := hA.hits (k₁ L p n + 1)
  have val : (hittingTime (fun t (_ : Unit) ↦ A t) (k₁ L p n + 1) () : ℝ) =
    L.eventTime p (n + 1) := by
    apply mul_left_cancel₀ (NNReal.coe_pos.mpr ha).ne'
    rw [← hits, ← T.1.next, hu, TwoChannel.eventTime_succ, mul_add, consumed]
  change hittingTime _ (k₁ L p n + 1) () = (L.eventTime p (n + 1)).toNNReal
  rw [← val, Real.toNNReal_coe]

private noncomputable def accepted {M : ℕ} (A : ℝ≥0 → ℕ) (z : ℝ≥0 → Occ M) (k : ℕ) :=
  ∑ j ∈ range k, if (z.leftLim (hittingTime (fun t (_ : Unit) ↦
    A t) (j + 1) ())).val < M then 1 else 0

private noncomputable def admitted (f : Bool) {M : ℕ} (A : ℝ≥0 → ℕ) (z : ℝ≥0 → Occ M) (k : ℕ) :=
    if f then k else accepted A z k

private lemma balance_epoch (hA : Represents A a e₁) (hD : Represents D d e₂) (hM : 0 < M) (ha :
    0 < a) (hd : 0 < d) (n : ℕ) :
    (Y f a d x e₁ e₂ n).1.val + countD f a d x e₁ e₂ n =
      x.1.val + admitted f A (occPath f a d x e₁ e₂) (countA f a d x e₁ e₂ n) := by
  induction n with
  | zero => cases f <;> simp [Y, countD, countA, k₁, k₂, ticks, admitted, accepted]
  | succ n ih =>
    let L := K (M := M) f a d
    let p := cfg x e₁ e₂
    let y := (L.config n p).1
    let r := (L.config n p).2.1
    let z := occPath f a d x e₁ e₂
    let i := k₁ L p n; let j := k₂ L p n
    change y.1.val + j = x.1.val + admitted f A z i at ih
    change (L.config (n + 1) p).1.1.val + k₂ L p (n + 1) = x.1.val + admitted f A z (k₁ L p (n + 1))
    rw [TwoChannel.config_succ']
    unfold k₁ k₂
    rw [ticks_succ, ticks_succ]
    change (L.next y r).1.val + (j + hit₂ L y r) = x.1.val + admitted f A z (i + hit₁ L y r)
    have add₁ (flag : hit₁ L y r = 1) (pos : 0 < L.rate₁ y) : admitted f A z (i + 1) =
      admitted f A z i + (if y.1.val < M then 1 else 0) := by
      cases f with
      | true =>
        have lt : y.1.val < M := by
          by_contra! bad
          change 0 < ((M - y.1.val : ℕ) : ℝ) * a at pos
          rw [Nat.sub_eq_zero_of_le bad] at pos
          norm_num at pos
        simp [admitted, lt]
      | false =>
        have e := clock_at_attempt (x := x) hA hD hM ha hd n flag
        have h := ((epochs (f := false) (x := x) hA hD hM ha hd).map Prod.fst).left n
        change z.leftLim _ = y.1 at h
        simp only [admitted, Bool.false_eq_true, ite_false, accepted, sum_range_succ]
        rw [e, h]
    have T := tapes L (valid ..) (active hM f ha hd) x hA.gaps hD.gaps n
    have vld : L.IsValid := valid ..
    have hq : L.totalRate y ≠ 0 := active hM f ha hd y
    have J := vld.jump_cases (r := r) hq T.1.pos T.2.pos
    rcases J with ⟨h, hp⟩ | ⟨h, h', hp⟩ | ⟨h, h', hp, hp', _⟩
    · have h₁ : hit₁ L y r = 1 := ite_eq_left h.le
      rw [h₁, add₁ h₁ hp]
      simp only [TwoChannel.next, hq, ite_false, h, ite_true, hit₂, not_le.mpr h, Nat.add_zero]
      change min (y.1.val + 1) M + j = _; have := y.1.isLt; split_ifs <;> omega
    · have hn : 0 < y.1.val := by
        by_contra! bad
        change 0 < busy y.1 * d at hp
        simp [busy, not_lt.mpr bad] at hp
      simp only [TwoChannel.next, hq, ite_false, h, h', ite_true, hit₁, hit₂, not_le.mpr h', h'.le,
        Nat.add_zero]
      change (y.1.val - 1) + (j + 1) = _
      omega
    · have hn : 0 < y.1.val := by
        by_contra! bad
        change 0 < busy y.1 * d at hp'
        simp [busy, not_lt.mpr bad] at hp'
      have h₁ : hit₁ L y r = 1 := ite_eq_left (not_lt.mp h')
      rw [h₁, add₁ h₁ hp]
      simp only [TwoChannel.next, hq, ite_false, h, h', hit₂, not_lt.mp h, ite_true]
      change (min (y.1.val + 1) M -1) + (j + 1) = _
      have := y.1.isLt
      split_ifs <;> omega
end

section
variable {M : ℕ} {f : Bool} {a d : ℝ≥0} {x : Marked M} {e₁ e₂ : ℕ → ℝ} {A D : ℝ≥0 → ℕ}

private lemma path_balance (hA : Represents A a e₁) (hD : Represents D d e₂) (hM : 0 < M) (ha :
    0 < a) (hd : 0 < d) (t : ℝ≥0) :
    let z := occPath f a d x e₁ e₂; let X := fun u (_ : Unit) ↦ z u
    (z t).val + D (elapsed M X busy t ()) = x.1.val + arrivalCount f M (fun s (_ : Unit) ↦
      A s) X t () := by
  intro z X; have cal := epochs (f := f) (x := x) hA hD hM ha hd
  obtain ⟨n, lo, hi⟩ := cal.cover t
  have seg := segment_counts hA hD hM ha hd n t lo hi
  have eq : z t = (Y f a d x e₁ e₂ n).1 := congrArg Prod.fst (cal.interval n t lo hi)
  rw [eq, seg.2]
  apply (balance_epoch (f := f) (x := x) hA hD hM ha hd n).trans
  congr 1
  rw [← seg.1]; cases f
  · have el : elapsed M X (supply false) t () = t := by simp [elapsed, supply]
    rw [el]; rfl
  · rfl
end

-- Restarting with a measurable version of the *pair* of gap streams makes the output jointly
-- measurable, even if the supplied Poisson counts had only almost-everywhere measurable slices.
private abbrev Streams := (ℕ → ℝ) × (ℕ → ℝ)

private lemma realization {M : ℕ} (f : Bool) {a d : ℝ≥0} (x : Marked M) {A D : ℝ≥0 → Ω → ℕ} (hA :
    IsPoissonProcess A a P) (hD : IsPoissonProcess D d P) (ha : 0 < a) (hd : 0 < d) (hi : IndepFun
    (fun ω t ↦ A t ω) (fun ω t ↦ D t ω) P) (hAc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hDc : ∀ᵐ ω ∂P,
    IsCadlag fun t ↦ D t ω) (hM : 0 < M) :
    ∃ Z : ℝ≥0 → Ω → Marked M, Measurable (Function.uncurry Z) ∧
      P.map (fun ω t ↦ Z t ω) = (ctmcInputMeasure (valid f M a d).isRateMatrix).map (fun w t ↦
        ctmcPath (K f a d).rateMatrix x w t) ∧
      ∀ᵐ ω ∂P, IsCadlag (fun t ↦ Z t ω) ∧ Z 0 ω = x ∧ ∀ t,
        (Z t ω).1.val + D (elapsed M (fun u o ↦ (Z u o).1) busy t ω) ω =
          x.1.val + arrivalCount f M A (fun u o ↦ (Z u o).1) t ω := by
  let L := K (M := M) f a d
  let F (ω : Ω) := (unitGaps A a ω, unitGaps D d ω)
  have law : HasLaw F clockLaw P := clocks_law hA hD ha hd hi
  let G := law.aemeasurable.mk F
  let c (ω : Ω) := initClock (G ω).1 (G ω).2
  let Z (t : ℝ≥0) (ω : Ω) := L.path x (c ω) t
  have cm : Measurable c := measurable_initClock.comp law.aemeasurable.measurable_mk
  have per (t : ℝ≥0) : Measurable (fun v ↦ L.path x v t) := L.measurable_path x t
  have jam : Measurable fun w : ℝ≥0 × Ω ↦ L.path x (c w.2) w.1 :=
    measurable_ctmcPath_uncurry x |>.comp
    (measurable_fst.prodMk ((L.measurable_steps x).comp ((cm.comp measurable_snd).prodMk
    measurable_const)))
  refine ⟨Z, jam, ?_, ?_⟩
  · have C : P.map c = clockMeasure := by
      rw [show c = (fun v : Streams ↦ initClock v.1 v.2) ∘ G from rfl,
        ← Measure.map_map measurable_initClock law.aemeasurable.measurable_mk,
        Measure.map_congr law.aemeasurable.ae_eq_mk.symm, law.map_eq, clockLaw_map_initClock]
    change P.map ((fun v t ↦ L.path x v t) ∘ c) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr per) cm, C]
    exact (valid f M a d).map_path x
  · filter_upwards [law.aemeasurable.ae_eq_mk, hAc, hDc, hA.ae_monotone, hD.ae_monotone,
      ae_interarrival_pos ha (hA.hasLaw_interarrival ha),
      ae_interarrival_pos hd (hD.hasLaw_interarrival hd)] with ω he cA cD mA mD pA pD
    have ar := represents ha mA pA cA; have dr := represents hd mD pD cD
    change F ω = G ω at he
    have cal := epochs (f := f) (x := x) ar dr hM ha hd
    have zp : (fun t ↦ Z t ω) = path f a d x (unitGaps A a ω) (unitGaps D d ω) := by
      funext t
      dsimp only [Z, c]
      rw [← he]
    refine ⟨zp ▸ cal.cadlag, ?_, ?_⟩
    · have h := cal.interval 0 0 cal.zero.le (cal.zero ▸ cal.strict (Nat.zero_lt_succ 0))
      rw [show Z 0 ω = _ from congrFun zp 0, h]; rfl
    · intro t; have h := path_balance (f := f) (x := x) ar dr hM ha hd t
      simp only [arrivalCount, elapsed, occPath, ← zp, hittingTime] at h ⊢
      convert h using 1; congr!

/-! ### From the fixed-time restart law to the full natural past -/

section Past
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private def law {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i : S) : Measure (ℝ≥0 → S) :=
  (ctmcInputMeasure hQ).map fun w t ↦ ctmcPath Q i w t

private instance {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i : S) :
    IsProbabilityMeasure (law hQ i) := ⟨by rw [law, Measure.map_apply (measurable_pi_iff.mpr
    (measurable_ctmcPath i)) MeasurableSet.univ]; simp⟩

private def shift (s : ℝ≥0) (w : ℝ≥0 → S) := fun u ↦ w (s + u)

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma shift_m (s : ℝ≥0) : Measurable (shift (S := S) s) := measurable_pi_iff.mpr fun _ ↦
    measurable_pi_apply _

private lemma restart {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i k : S) (s : ℝ≥0) {B : Set (ℝ≥0 →
    S)} (hB : MeasurableSet B) :
    (law hQ i).real {w | w s = k ∧ shift s w ∈ B} = ctmcTransition Q s i k * (law hQ k).real B := by
  have hm (i : S) : Measurable fun w t ↦ ctmcPath Q i w t := measurable_pi_iff.mpr
    (measurable_ctmcPath i)
  have he : MeasurableSet {w : ℝ≥0 → S | w s = k ∧ shift s w ∈ B} :=
    (measurableSet_eq_fun (measurable_pi_apply s) measurable_const).inter (shift_m s hB)
  simp only [law, measureReal_def, Measure.map_apply (hm _) he, Measure.map_apply (hm _) hB]
  exact hQ.ctmcInputMeasure_real_ctmcPath_add i k s hB

private def pattern {s : ℝ≥0} (I : Finset (Set.Iic s)) (b : Set.Iic s → S) (r : ℝ≥0) (k : S) (B :
    Set (ℝ≥0 → S)) : Set (ℝ≥0 → S) :=
  {w | (∀ v ∈ I, w (v.val - r) = b v) ∧ w (s - r) = k ∧ shift (s - r) w ∈ B}

omit [Fintype S] [DecidableEq S] in
private lemma pat_m [Countable S] {s : ℝ≥0} (I : Finset (Set.Iic s)) (b : Set.Iic s → S)
    (r : ℝ≥0) (k : S) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    MeasurableSet (pattern I b r k B) := by
  unfold pattern
  apply MeasurableSet.inter (s₁ := {w : ℝ≥0 → S | ∀ v ∈ I, w (v.val - r) = b v}) _
    ((measurableSet_eq_fun (measurable_pi_apply (s - r)) (measurable_const (a := k))).inter
      (shift_m (s - r) hB))
  simp only [Set.ofPred_forall]
  exact MeasurableSet.biInter (Finset.countable_toSet I) (fun v _ ↦
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

private lemma pat_insert {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {s : ℝ≥0} (I :
    Finset (Set.Iic s)) (b : Set.Iic s → S) (i k : S) {r : ℝ≥0} {v : Set.Iic s}
    (hr : r ≤ v.val) (hmin : ∀ u ∈ I, v < u) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    (law hQ i).real (pattern (insert v I) b r k B) = ctmcTransition Q ((v.val - r : ℝ≥0) :
      ℝ) i (b v) * (law hQ (b v)).real (pattern I b v.val k B) := by
  rw [← restart hQ i (b v) (v.val - r) (pat_m I b v.val k hB)]; congr 1; ext w
  change ((∀ u ∈ insert v I, w (u.val - r) = b u) ∧ w (s - r) = k ∧ shift (s - r) w ∈ B) ↔ _
  have sub (t : ℝ≥0) (ht : v.val ≤ t) : v.val - r + (t - v.val) = t - r := by rw [add_comm,
    tsub_add_tsub_cancel ht hr]
  have sh : shift (s - v.val) (shift (v.val - r) w) = shift (s - r) w := by
    funext t
    dsimp [shift]
    rw [← add_assoc, sub s v.2]
  simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq, pattern, sh, shift, sub s v.2]
  constructor
  · rintro ⟨⟨hv, hh⟩, hk, hb⟩
    exact ⟨hv, fun u hu ↦ by rw [sub _ (hmin u hu).le]; exact hh u hu, hk, hb⟩
  · rintro ⟨hv, hh, hk, hb⟩
    exact ⟨⟨hv, fun u hu ↦ by simpa only [sub _ (hmin u hu).le] using hh u hu⟩, hk, hb⟩

-- Peel the earliest observation off a cylinder by restarting there. Only after this
-- induction can the fixed-time restart formula be used for an arbitrary event in the past.
private lemma atom_factor {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {s : ℝ≥0} (I :
    Finset (Set.Iic s)) (b : Set.Iic s → S) (k : S) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    ∀ (i : S) (r : ℝ≥0), (∀ v ∈ I, r ≤ v.val) → (law hQ i).real (pattern I b r k B) =
      (law hQ i).real (pattern I b r k Set.univ) * (law hQ k).real B := by
  induction I using Finset.induction_on_min with
  | empty =>
    intro i r _
    simp only [pattern, Finset.notMem_empty, false_implies, forall_const, true_and]
    rw [restart hQ i k (s - r) hB, restart hQ i k (s - r) MeasurableSet.univ, probReal_univ,
      mul_one]
  | insert v I hmin ih =>
    intro i r hr
    rw [pat_insert hQ I b i k (hr v (mem_insert_self ..)) hmin hB,
      pat_insert hQ I b i k (hr v (mem_insert_self ..)) hmin MeasurableSet.univ,
      ih (b v) v.val (fun u hu ↦ (hmin u hu).le), mul_assoc]

private def past (s : ℝ≥0) (w : ℝ≥0 → S) := fun u : Set.Iic s ↦ w u.val

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
private lemma past_m (s : ℝ≥0) : Measurable (past (S := S) s) := measurable_pi_iff.mpr fun _ ↦
    measurable_pi_apply _

private def pinned (s : ℝ≥0) (k : S) (B : Set (ℝ≥0 → S)) : Set (ℝ≥0 → S) :=
    {w | w s = k ∧ shift s w ∈ B}

omit [Fintype S] [DecidableEq S] in
private lemma pinned_m [Countable S] (s : ℝ≥0) (k : S) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    MeasurableSet (pinned s k B) :=
    (measurableSet_eq_fun (measurable_pi_apply s) measurable_const).inter (shift_m _ hB)

private lemma past_factor {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i k : S) (s : ℝ≥0) {B :
    Set (ℝ≥0 → S)} (hB : MeasurableSet B) {C : Set (Set.Iic s → S)} (hC : MeasurableSet C) :
    (law hQ i).real (past s ⁻¹' C ∩ pinned s k B) = (law hQ i).real (past s ⁻¹' C ∩
      pinned s k Set.univ) * (law hQ k).real B := by
  classical
  let μ := law hQ i
  let ν (F : Set (ℝ≥0 → S)) := (μ.restrict (pinned s k F)).map (past s)
  let z := (law hQ k) B
  have zero : z ≠ ∞ := measure_ne_top _ _
  have eq : ν B = z • ν Set.univ := by
    let finiteL (I : Finset (Set.Iic s)) := (ν B).map I.restrict
    have hn (F : Set (ℝ≥0 → S)) : IsFiniteMeasure (ν F) := by
      dsimp [ν, μ]
      infer_instance
    have (I : Finset (Set.Iic s)) : IsFiniteMeasure (finiteL I) := by
      dsimp [finiteL]
      exact Measure.isFiniteMeasure_map ..
    apply (show IsProjectiveLimit (ν B) finiteL from fun _ ↦ rfl).unique; intro I
    apply Measure.ext_of_singleton; intro b
    let b' (t : Set.Iic s) := if h : t ∈ I then b ⟨t, h⟩ else k
    have hm : Measurable (I.restrict (π := fun _ ↦ S)) := measurable_pi_iff.mpr fun _ ↦
      measurable_pi_apply _
    have elem (F : Set (ℝ≥0 → S)) : (ν F).real (I.restrict ⁻¹' {b}) =
      μ.real (pattern I b' 0 k F) := by
      dsimp only [ν, measureReal_def]
      rw [Measure.map_apply (past_m s) (hm (measurableSet_singleton _)),
        Measure.restrict_apply ((past_m s) (hm (measurableSet_singleton _)))]
      congr 2
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, pattern,
        Set.mem_ofPred_eq, pinned, tsub_zero]
      apply and_congr_left'
      constructor
      · intro e u hu
        simpa only [Finset.restrict, past, b', dite_eq_left hu] using congrFun e ⟨u, hu⟩
      · intro e
        funext u
        simpa only [Finset.restrict, past, b', dite_eq_left u.2] using e u u.2
    have fac := atom_factor hQ I b' k hB i 0 (by simp)
    rw [← elem B, ← elem Set.univ] at fac
    change ((z • ν Set.univ).map I.restrict) {b} = ((ν B).map I.restrict) {b}
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hm (measurableSet_singleton _), smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top zero (measure_ne_top _ _))
      (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul, mul_comm]; exact fac.symm
  have val := congrArg (fun m : Measure (Set.Iic s → S) ↦ (m C).toReal) eq
  simpa only [ν, smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.map_apply (past_m s) hC,
    Measure.restrict_apply (past_m s hC), measureReal_def, z, μ, mul_comm] using val
end Past

private lemma projected_law {M : ℕ} (f : Bool) (a d : ℝ≥0) (i : Marked M) (t : ℝ≥0) (j : Occ M) :
    (law (valid f M a d).isRateMatrix i).real {w | (w t).1 = j} =
      ctmcTransition (generator f M a d) t i.1 j := by
  let L := K (M := M) f a d
  let Q := generator f M a d
  let hQ := (valid f M a d).isRateMatrix
  let p := law hQ i
  have entry (y : Marked M) : p.real {w | w t = y} = ctmcTransition L.rateMatrix t i y := by
    rw [show p = (ctmcInputMeasure hQ).map (fun w t ↦ ctmcPath L.rateMatrix i w t) from rfl,
      map_measureReal_apply (measurable_pi_iff.mpr (measurable_ctmcPath i))
      (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
    exact hQ.ctmcInputMeasure_real_ctmcPath_eq i y t
  have sum : p.real {w | (w t).1 = j} = (ctmcTransition L.rateMatrix t * observe M) i j := by
    have eq : {w : ℝ≥0 → Marked M | (w t).1 = j} = ⋃ y : Marked M, {w | w t = y ∧ y.1 = j} := by
      ext w
      simp
    rw [eq, measureReal_iUnion_fintype, Matrix.mul_apply]
    · apply sum_congr rfl
      intro y _
      by_cases h : y.1 = j <;> simp [h, observe, entry]
    · intro y z ne
      exact Set.disjoint_left.mpr fun h hy hz ↦ ne (hy.1.symm.trans hz.1)
    · intro y
      by_cases h : y.1 = j <;> simp [h,
        measurableSet_eq_fun (measurable_pi_apply t) measurable_const]
  change p.real _ = _
  rw [sum, ctmcTransition, intertwine_exp (intertwine f M a d), Matrix.mul_apply]
  simp [observe, ctmcTransition]

private lemma projected_markov {M : ℕ} (f : Bool) (a d : ℝ≥0) (x : Marked M) (Z : ℝ≥0 → Ω →
    Marked M) (hm : Measurable (Function.uncurry Z)) (hlaw : P.map (fun ω t ↦ Z t ω) =
    law (valid f M a d).isRateMatrix x)
    (s t : ℝ≥0) (j : Occ M) (E : Set Ω) (hE : MeasurableSet[MeasurableSpace.comap (fun ω (u :
      Set.Iic s) ↦ (Z u ω).1) inferInstance] E) :
    P.real (E ∩ {ω | (Z (s + t) ω).1 = j}) = ∫ ω in E,
      ctmcTransition (generator f M a d) t (Z s ω).1 j ∂P := by
  let L := K (M := M) f a d
  let Q := generator f M a d
  let hQ := (valid f M a d).isRateMatrix
  let lawX := law hQ x; let w (o : Ω) (u : ℝ≥0) := Z u o
  have mz (u : ℝ≥0) : Measurable (Z u) := hm.comp (measurable_const.prodMk measurable_id)
  have mw : Measurable w := measurable_pi_iff.mpr mz
  obtain ⟨C, hC, eqC⟩ := hE
  let obs (v : Set.Iic s → Marked M) (u : Set.Iic s) := (v u).1
  have mo : Measurable obs := measurable_pi_iff.mpr fun u ↦ measurable_fst.comp
    (measurable_pi_apply u)
  let H := obs ⁻¹' C; have hH : MeasurableSet H := mo hC
  let B := {v : ℝ≥0 → Marked M | (v t).1 = j}
  have hB : MeasurableSet B := measurableSet_eq_fun (measurable_fst.comp
    (measurable_pi_apply t)) measurable_const
  have read (F : Set (ℝ≥0 → Marked M)) (mF : MeasurableSet F) : lawX.real F = P.real (w ⁻¹' F) := by
    change (law hQ x).real F = _
    rw [← hlaw, map_measureReal_apply mw mF]
  have eq (i : Marked M) : P.real ((E ∩ {ω | Z s ω = i}) ∩ {ω | (Z (s + t) ω).1 = j}) = P.real (E ∩
    {ω | Z s ω = i}) * ctmcTransition Q t i.1 j := by
    have h := past_factor hQ x i s hB hH
    rw [read _ ((past_m s hH).inter (pinned_m _ _ hB)),
      read _ ((past_m s hH).inter (pinned_m _ _ MeasurableSet.univ)), projected_law] at h
    have first : w ⁻¹' (past s ⁻¹' H ∩ pinned s i B) =
        ((E ∩ {o | Z s o = i}) ∩ {o | (Z (s + t) o).1 = j}) := by
      rw [← eqC]
      ext o
      simp [past, pinned, w, H, B, obs, shift, and_assoc]
    have second : w ⁻¹' (past s ⁻¹' H ∩ pinned s i Set.univ) = E ∩ {o | Z s o = i} := by
      rw [← eqC]
      ext o
      simp [past, pinned, w, H, obs]
    rwa [first, second] at h
  have Em : MeasurableSet E := eqC ▸ (measurable_pi_iff.mpr fun u : Set.Iic s ↦ measurable_fst.comp
    (mz u)) hC
  have un : E ∩ {ω | (Z (s + t) ω).1 = j} =
      ⋃ i : Marked M, ((E ∩ {ω | Z s ω = i}) ∩ {ω | (Z (s + t) ω).1 = j}) := by
    ext o
    simp [and_assoc]
  rw [un, measureReal_iUnion_fintype]
  rotate_left
  · intro i k ne
    exact Set.disjoint_left.mpr fun o hi hk ↦ ne (hi.1.2.symm.trans hk.1.2)
  · intro i
    exact (Em.inter (measurableSet_eq_fun (mz s) measurable_const)).inter
      (measurableSet_eq_fun (measurable_fst.comp (mz _)) measurable_const)
  simp_rw [eq]
  let g (i : Marked M) := ctmcTransition Q t i.1 j
  change _ = ∫ o in E, g (Z s o) ∂P
  rw [← integral_map (mz s).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro i _
  rw [map_measureReal_apply (mz _) (measurableSet_singleton i), measureReal_restrict_apply ((mz _)
    (measurableSet_singleton i)), Set.inter_comm]
  rfl

/- Notes on the proof; the docstring below stays as in the wanted declaration.

The construction normalizes the two supplied gap sequences to unit exponential clocks.
A hidden bit records every event, including a rejected arrival. The observed process
forgets this bit: the marked generator intertwines with the occupancy generator, and so
do their exponentials. Finite past observations determine the natural-past identity
by uniqueness of finite measures on cylinders. Pathwise, the two residual internal clocks
locate each event and recover the displayed balance; at a loss-system attempt the decision
uses the occupancy immediately *before* that event. -/
/-- **Finite single-server queue occupancy from two prescribed Poisson clocks.**

For `finiteSource = false`, `M = K` is total capacity, including the customer in service.
Independent rate-`λ` Poisson arrival attempts are accepted precisely when the state just
before the attempt is below `K`; rejected attempts are lost without retry. The independent
rate-`μ` service clock runs on busy time. Thus the upward rate is `λ` below capacity and zero
at capacity, and the downward rate is `μ` when nonempty and zero when empty.

For `finiteSource = true`, `M = N` is the number of machines. The state counts down machines,
including the machine being repaired. The failure clock runs on accumulated working-machine
time, giving upward rate `(N - n)λ`; one repairer gives downward rate `μ` above zero. The
source's working-machine index is `i = N - n`: failure decreases `i` at rate `iλ`, and repair
increases `i` at rate `μ`. Only neighboring states have nonzero off-diagonal rates, and each
diagonal is minus the total exit rate.

The returned subtype includes the rate-matrix condition, joint measurability, almost-sure
càdlàg paths, the CTMC transition law against every event in the full natural past, the
specified initial state, and the clock balance equation. The transition matrix is
`exp (t Q)`. Positive rates and almost-sure càdlàg Poisson clocks specify the usual
exponential-clock models; any initial state is allowed.

Source: R. C. Larson and A. R. Odoni,
[*Urban Operations Research*, §4.6.3, figure 4.8](https://web.mit.edu/urban_or_book/www/book/chapter4/4.6.3.html),
for total capacity and loss without retry.

Source: I. Glaropoulos, *M/M/m systems with limited number of customers*, exercise 6.6 and
figure 1, pp. 1–2 (KTH, 2012), as cited for the finite-source rates in
`ProbabilityTheory.finiteSourceRateMatrix`. These references are for the queue models, not the
construction from the two prescribed clocks. -/
public noncomputable def finiteSingleServerQueueModels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (finiteSource : Bool) (M : ℕ)
    (arrivalRate serviceRate : ℝ≥0) (hArrivalRate : 0 < arrivalRate)
    (hServiceRate : 0 < serviceRate) (n₀ : Fin (M + 1))
    (A D : ℝ≥0 → Ω → ℕ) (hA : IsPoissonProcess A arrivalRate P)
    (hD : IsPoissonProcess D serviceRate P)
    (hind : IndepFun (fun ω t => A t ω) (fun ω t => D t ω) P)
    (hAc : ∀ᵐ ω ∂P, IsCadlag fun t => A t ω)
    (hDc : ∀ᵐ ω ∂P, IsCadlag fun t => D t ω) :
    {X : ℝ≥0 → Ω → Fin (M + 1) //
      IsRateMatrix (generator finiteSource M arrivalRate serviceRate) ∧
      Measurable (Function.uncurry X) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t => X t ω) ∧
      (∀ (s t : ℝ≥0) (j : Fin (M + 1)) (E : Set Ω),
        MeasurableSet[MeasurableSpace.comap
          (fun ω (u : Set.Iic s) => X u ω) inferInstance] E →
        P.real (E ∩ {ω | X (s + t) ω = j}) =
          ∫ ω in E, NormedSpace.exp
            ((t : ℝ) • generator finiteSource M arrivalRate serviceRate) (X s ω) j ∂P) ∧
      ∀ᵐ ω ∂P, X 0 ω = n₀ ∧ ∀ t : ℝ≥0,
        (X t ω).val + D (elapsed M X (fun n => if 0 < n.val then 1 else 0) t ω) ω =
          n₀.val + arrivalCount finiteSource M A X t ω} := by
  classical
  apply Classical.choice
  by_cases h : M = 0
  · subst M
    have z0 : n₀ = 0 := by fin_cases n₀; rfl
    subst n₀
    have q : generator finiteSource 0 arrivalRate serviceRate = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [generator, upwardRate, downwardRate]
    refine ⟨⟨fun _ _ ↦ 0, rate_valid .., measurable_const, Eventually.of_forall (fun _ ↦
      IsCadlag.const), ?_, ?_⟩⟩
    · intro s t j E _; fin_cases j
      simp [q]
    · filter_upwards [hA.ae_zero, hD.ae_zero] with ω az dz
      refine ⟨rfl, fun t ↦ ?_⟩
      cases finiteSource <;> simp [elapsed, arrivalCount, az, dz]
  · have hM := Nat.pos_of_ne_zero h
    obtain ⟨Z, hm, hl, hr⟩ := realization finiteSource (n₀,
      false) hA hD hArrivalRate hServiceRate hind hAc hDc hM
    refine ⟨⟨fun t ω ↦ (Z t ω).1, rate_valid .., measurable_fst.comp hm, ?_,
      projected_markov finiteSource arrivalRate serviceRate (n₀, false) Z hm hl, ?_⟩⟩
    · filter_upwards [hr] with ω hω; exact hω.1.continuous_comp continuous_fst
    · filter_upwards [hr] with ω hω; exact ⟨congrArg Prod.fst hω.2.1, hω.2.2⟩

end
end WantedExt.Probability.FiniteSingleServerQueue
