/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.BernoulliShift
public import MathlibExt.Probability.Renewal.ElementaryRate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence and growth on a tree of words

A list stores its active tip first. A clock of constant rate drives independent commands:
attach a letter or try to remove a specified letter. A removal that does not match the tip
is a self-loop. The clock counts these attempts too, so the physical time variable is not
the number of changes to the word.
-/

@[expose] public noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open MathlibExt.Dynamics.Ergodic.BernoulliShift
open scoped ENNReal NNReal

namespace Copolymerization

/-- Positive attachment and detachment rates for a nonempty alphabet of size `d + 1`. -/
structure Rates (d : ℕ) where
  /-- Attachment rates independent of the word. -/
  add : Fin (d + 1) → ℝ
  /-- Detachment rate of each possible tip. -/
  drop : Fin (d + 1) → ℝ
  /-- Every letter can attach. -/
  push_pos : ∀ i, 0 < add i
  /-- Every letter can detach. -/
  drop_pos : ∀ i, 0 < drop i

variable {d : ℕ}
local notation "I" => Fin (d + 1)
local notation "Cmd" => (Fin (d + 1) ⊕ Fin (d + 1))

/-- A left command pushes a letter. A right command removes the tip only if it matches. -/
def step (w : List I) : Cmd → List I
  | .inl i => i :: w
  | .inr i => match w with
    | [] => []
    | j :: u => if i = j then u else w

/-- The word after `n` commands, with initial word `w`. The first command is numbered zero. -/
def walk (w : List I) (x : ℕ → Cmd) : ℕ → List I
  | 0 => w
  | n + 1 => step (walk w x n) (x n)

private theorem first_step (w : List I) (x : ℕ → Cmd) (n : ℕ) :
    walk w x (n + 1) = walk (step w (x 0)) (shift x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, walk, shift_apply]

/-- Command streams on which the word starting at `w` avoids the root up to and including
step `n`. In particular a singleton survives while its original letter is still attached. -/
def alive (w : List I) (n : ℕ) : Set (ℕ → Cmd) := {x | ∀ k ≤ n, walk w x k ≠ []}

private theorem alive_antitone (w : List I) : Antitone (alive w) :=
  fun _ _ h _ hx k hk => hx k (hk.trans h)

private theorem alive_succ {w : List I} (hw : w ≠ []) (n : ℕ) (x : ℕ → Cmd) :
    x ∈ alive w (n + 1) ↔ shift x ∈ alive (step w (x 0)) n := by
  constructor
  · intro h k hk
    rw [← first_step]
    exact h _ (Nat.succ_le_succ hk)
  · intro h k hk
    cases k with
    | zero => exact hw
    | succ k => rw [first_step]; exact h k (Nat.le_of_succ_le_succ hk)

private theorem alive_nil (n : ℕ) : alive ([] : List I) n = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hx 0 (Nat.zero_le _) rfl

private theorem alive_zero {w : List I} (hw : w ≠ []) : alive w 0 = Set.univ := by
  ext x
  simp [alive, walk, hw]

private def first (c : Cmd) (B : Set (ℕ → Cmd)) := {x : ℕ → Cmd | x 0 = c} ∩ (shift ⁻¹' B)

private theorem command_singleton (c : Cmd) : MeasurableSet ({c} : Set Cmd) :=
  measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩

private theorem first_meas (c : Cmd) {B : Set (ℕ → Cmd)} (hB : MeasurableSet B) :
    MeasurableSet (first c B) :=
  ((command_singleton c).preimage (show Measurable (fun x : ℕ → Cmd => x 0) from
    measurable_pi_apply _)).inter (hB.preimage measurable_shift)

private theorem alive_split {w : List I} (hw : w ≠ []) (n : ℕ) :
    alive w (n + 1) = ⋃ c : Cmd, first c (alive (step w c) n) := by
  ext x
  simp only [alive_succ hw, Set.mem_iUnion, first, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_preimage, exists_eq_left']

private theorem alive_meas (n : ℕ) (w : List I) : MeasurableSet (alive w n) := by
  induction n generalizing w with
  | zero =>
    by_cases hw : w = []
    · rw [hw, alive_nil]; exact MeasurableSet.empty
    · rw [alive_zero hw]; exact MeasurableSet.univ
  | succ n ih =>
    by_cases hw : w = []
    · rw [hw, alive_nil]; exact MeasurableSet.empty
    rw [alive_split hw]
    exact MeasurableSet.iUnion fun c => first_meas c (ih _)

namespace Rates

variable (r : Rates d)

/-- Rate of the common clock, including ineffective removal attempts. -/
def rate : ℝ := (∑ i, r.add i) + ∑ i, r.drop i

/-- Sum of attachment rates divided by shifted detachment rates. The value at zero is
`α`; in the transient regime the positive solution of `ratio m = 1` is the speed.
Outside nonnegative arguments the formula uses total division. -/
def ratio (h : ℝ) : ℝ := ∑ i, r.add i / (h + r.drop i)

private theorem rate_pos : 0 < r.rate :=
  add_pos (sum_pos (fun i _ => r.push_pos i) univ_nonempty)
    (sum_pos (fun i _ => r.drop_pos i) univ_nonempty)

/-- Probability of the given command: its attempt rate divided by the sum of all rates. -/
def mass (c : Cmd) : ℝ := Sum.elim r.add r.drop c / r.rate

private theorem mass_pos (c : Cmd) : 0 < r.mass c := by
  apply div_pos _ r.rate_pos
  cases c with
  | inl i => exact r.push_pos i
  | inr i => exact r.drop_pos i

private theorem sum_mass : ∑ c, r.mass c = 1 := by
  simp only [mass, ← sum_div, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact div_self r.rate_pos.ne'

private def avg (w : List I) (f : List I → ℝ) : ℝ := ∑ c, r.mass c * f (step w c)

private theorem avg_mono (w : List I) {f g : List I → ℝ} (h : ∀ u, f u ≤ g u) :
    r.avg w f ≤ r.avg w g :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _) (r.mass_pos c).le

private def potential (h : ℝ) (w : List I) : ℝ := (w.map fun i => r.drop i / (h + r.drop i)).prod

private def discount (h : ℝ) := r.rate / (r.rate + h * (1 - r.ratio h))

private theorem potential_cons (h : ℝ) (i : I) (w : List I) :
    r.potential h (i :: w) = r.drop i / (h + r.drop i) * r.potential h w := by
  simp [potential]

-- Each push multiplies the potential by a fixed factor; the matching pop reverses it.
private theorem harmonic {h : ℝ} (hh : 0 < h) (ht : r.ratio h < 1) {w : List I} (hw : w ≠ []) :
    r.discount h * r.avg w (r.potential h) = r.potential h w := by
  obtain _ | ⟨i, w⟩ := w
  · contradiction
  let u := i :: w
  have push : ∑ j, r.add j * r.potential h (j :: u) =
      ((∑ j, r.add j) - h * r.ratio h) * r.potential h u := by
    rw [ratio, Finset.mul_sum, ← sum_sub_distrib, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [potential_cons]
    have := r.drop_pos j
    field_simp
    ring
  have pop (j : I) : r.drop j * r.potential h (step u (.inr j)) =
      r.drop j * r.potential h u + if j = i then h * r.potential h u else 0 := by
    by_cases hji : j = i
    · subst j
      have := r.drop_pos i
      simp only [u, step, ite_true, potential_cons]
      field_simp
      ring
    · simp [u, step, hji]
  have he : r.avg u (r.potential h) =
      ((r.rate + h * (1 - r.ratio h)) * r.potential h u) / r.rate := by
    unfold avg mass
    simp only [div_mul_eq_mul_div, ← sum_div, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [pop, show ∀ j, step u (.inl j) = j :: u from fun _ => rfl,
      sum_add_distrib, sum_ite_eq', mem_univ, ite_true, push, ← sum_mul]
    unfold rate
    ring
  have hr := r.rate_pos
  have hd := add_pos hr (mul_pos hh (sub_pos.mpr ht))
  change r.discount h * r.avg u (r.potential h) = r.potential h u
  rw [he, discount]
  field_simp

/-- One command of the constant-rate construction. At a tick of rate `r.rate`, a left
command for letter `i` has probability `r.add i / r.rate` and a right command has
probability `r.drop i / r.rate`. The latter is effective only at a tip of type `i`. -/
def command : PMF Cmd := PMF.ofFintype (fun c => ENNReal.ofReal (r.mass c)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => (r.mass_pos c).le), sum_mass, ENNReal.ofReal_one])

/-- The independent command stream, each coordinate distributed as `command`. -/
abbrev law : Measure (ℕ → Cmd) := Measure.infinitePi fun _ : ℕ => r.command.toMeasure

private theorem first_prob (c : Cmd) {B : Set (ℕ → Cmd)} (hB : MeasurableSet B) :
    r.law.real (first c B) = r.mass c * r.law.real B := by
  let S : Finset ℕ := {0}
  let i : S := ⟨0, by simp [S]⟩
  let T := {x : S → Cmd | x i = c}
  have hm : MeasurableSet T := (command_singleton c).preimage
    (show Measurable (fun x : S → Cmd => x i) from measurable_pi_apply _)
  have h := measure_cylinder_inter_preimage_iterate r.command.toMeasure (s := S) hm hB
    (n := 1) (by simp [S])
  have he : cylinder (α := fun _ : ℕ => Cmd) S T = {x : ℕ → Cmd | x 0 = c} := by rfl
  rw [he, Function.iterate_one] at h
  have h0 : r.law {x | x 0 = c} = ENNReal.ofReal (r.mass c) := by
    have hm' := (measurePreserving_eval_infinitePi (fun _ : ℕ => r.command.toMeasure) 0
      ).measure_preimage (command_singleton c).nullMeasurableSet
    rw [PMF.toMeasure_apply_singleton _ _ (command_singleton c)] at hm'
    exact hm'
  change (r.law ({x | x 0 = c} ∩ shift ⁻¹' B)).toReal = _
  rw [h, h0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (r.mass_pos c).le]
  rfl

private def survival (n : ℕ) (w : List I) := r.law.real (alive w n)

private theorem survival_next (n : ℕ) {w : List I} (hw : w ≠ []) :
    r.survival (n + 1) w = r.avg w (r.survival n) := by
  unfold survival avg
  rw [alive_split hw, measureReal_iUnion_fintype _ (fun c => first_meas c (alive_meas _ _))]
  · exact sum_congr rfl fun c _ => r.first_prob _ (alive_meas _ _)
  · intro c c' hn
    exact Set.disjoint_left.mpr fun _ hx hy => hn (hx.1.symm.trans hy.1)

private def partialMean (z : ℝ) (n : ℕ) (w : List I) :=
  ∑ k ∈ range n, z ^ k * r.survival k w

private theorem partial_succ (z : ℝ) (n : ℕ) {w : List I} (hw : w ≠ []) :
    r.partialMean z (n + 1) w = 1 + z * r.avg w (r.partialMean z n) := by
  have h0 : r.survival 0 w = 1 := by rw [survival, alive_zero hw, probReal_univ]
  unfold partialMean
  rw [sum_range_succ', h0, pow_zero, one_mul, add_comm]
  simp only [r.survival_next _ hw, avg, mul_sum]
  rw [sum_comm (s := range n)]
  refine congrArg (1 + ·) (sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_)
  rw [pow_succ]; ring

private theorem discount_mem {h : ℝ} (hh : 0 < h) (ht : r.ratio h < 1) :
    r.discount h ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt := mul_pos hh (sub_pos.mpr ht)
  have hd := add_pos r.rate_pos hlt
  exact ⟨div_pos r.rate_pos hd, (div_lt_one hd).mpr (lt_add_of_pos_right _ hlt)⟩

private theorem pot_mem {h : ℝ} (hh : 0 < h) (w : List I) :
    r.potential h w ∈ Set.Icc (0 : ℝ) 1 := by
  induction w with
  | nil => simp [potential]
  | cons i w ih =>
    rw [potential_cons]
    have hx := div_pos (r.drop_pos i) (add_pos hh (r.drop_pos i))
    have hu : r.drop i / (h + r.drop i) ≤ 1 :=
      (div_le_one (add_pos hh (r.drop_pos i))).mpr (le_add_of_nonneg_left hh.le)
    exact ⟨mul_nonneg hx.le ih.1, (mul_le_mul_of_nonneg_left ih.2 hx.le).trans
      ((mul_one _).le.trans hu)⟩

private theorem avg_scale (w : List I) (c : ℝ) (f : List I → ℝ) :
    r.avg w (fun u => c * f u) = c * r.avg w f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_add (w : List I) (f g : List I → ℝ) :
    r.avg w (fun u => f u + g u) = r.avg w f + r.avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

-- The residual after n steps is bounded by the discounted chance of still being alive.
private theorem sandwich {h : ℝ} (hh : 0 < h) (ht : r.ratio h < 1) (n : ℕ) (w : List I) :
    let z := r.discount h
    (1 - z) * r.partialMean z n w ≤ 1 - r.potential h w ∧
    1 - r.potential h w ≤ (1 - z) * r.partialMean z n w + z ^ n * r.survival n w := by
  intro z
  have hz : 0 < z := (r.discount_mem hh ht).1
  induction n generalizing w with
  | zero =>
    by_cases hw : w = []
    · simp [hw, partialMean, survival, alive_nil, potential]
    · have h0 := r.pot_mem hh w
      simp only [partialMean, range_zero, sum_empty, mul_zero, zero_add, pow_zero, one_mul,
        survival, alive_zero hw, probReal_univ]
      exact ⟨sub_nonneg.mpr h0.2, sub_le_self _ h0.1⟩
  | succ n ih =>
    by_cases hw : w = []
    · simp [hw, partialMean, survival, alive_nil, potential]
    have he : 1 - r.potential h w = (1 - z) + z * r.avg w (fun u => 1 - r.potential h u) := by
      have hpot : z * r.avg w (r.potential h) = r.potential h w := r.harmonic hh ht hw
      simp only [avg, mul_sub, mul_one, sum_sub_distrib, sum_mass] at hpot ⊢
      linarith
    rw [he, r.partial_succ z n hw, r.survival_next n hw]
    constructor
    · have hle := mul_le_mul_of_nonneg_left (r.avg_mono w
        (f := fun u => (1 - z) * r.partialMean z n u) (g := fun u => 1 - r.potential h u)
        (fun u => (ih u).1)) hz.le
      rw [r.avg_scale] at hle
      linarith
    · have hle := mul_le_mul_of_nonneg_left (r.avg_mono w
        (f := fun u => 1 - r.potential h u)
        (g := fun u => (1 - z) * r.partialMean z n u + z ^ n * r.survival n u)
        (fun u => (ih u).2)) hz.le
      rw [r.avg_add, r.avg_scale, r.avg_scale] at hle
      rw [pow_succ]
      linarith

private theorem ratio_anti : StrictAntiOn r.ratio (Set.Ici 0) := by
  intro x hx y _ hxy
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    div_lt_div_of_pos_left (r.push_pos i) (add_pos_of_nonneg_of_pos hx (r.drop_pos i))
      (by linarith : x + r.drop i < y + r.drop i)

private theorem ratio_cont {m : ℝ} (hm : 0 ≤ m) : ContinuousAt r.ratio m := by
  unfold ratio
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.div
    (tendsto_id.add_const (r.drop i)) (add_pos_of_nonneg_of_pos hm (r.drop_pos i)).ne'

private theorem root (h : 1 < r.ratio 0) : ∃! m : ℝ, 0 < m ∧ r.ratio m = 1 := by
  have hr := r.rate_pos
  have hsmall : r.ratio r.rate < 1 := by
    calc
      _ < ∑ i, r.add i / r.rate := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        div_lt_div_of_pos_left (r.push_pos i) hr (lt_add_of_pos_right _ (r.drop_pos i))
      _ ≤ 1 := by
        rw [← sum_div, div_le_iff₀ hr, one_mul]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ => (r.drop_pos i).le)
  have hc : ContinuousOn r.ratio (Set.Icc 0 r.rate) :=
    fun _ hx => (r.ratio_cont hx.1).continuousWithinAt
  obtain ⟨m, hm, hm'⟩ := intermediate_value_Icc' hr.le hc (show 1 ∈ _ from ⟨hsmall.le, h.le⟩)
  have hp : 0 < m := lt_of_le_of_ne hm.1 fun he => h.ne (by rw [he, hm'])
  refine ⟨m, ⟨hp, hm'⟩, fun y hy => ?_⟩
  exact r.ratio_anti.injOn hy.1.le hp.le (hy.2.trans hm'.symm)

private theorem discount_limit {m : ℝ} (hm : 0 ≤ m) (he : m = 0 ∨ r.ratio m = 1) :
    Tendsto r.discount (𝓝[>] m) (𝓝 1) := by
  have hz : m * (1 - r.ratio m) = 0 := by rcases he with he | he <;> simp [he]
  have hd : r.rate + m * (1 - r.ratio m) ≠ 0 := by rw [hz, add_zero]; exact r.rate_pos.ne'
  have hc : ContinuousAt r.discount m := continuousAt_const.div
    (continuousAt_const.add (continuousAt_id.mul (continuousAt_const.sub (r.ratio_cont hm)))) hd
  have h1 : r.discount m = 1 := by rw [discount, hz, add_zero, div_self r.rate_pos.ne']
  rw [← h1]
  exact hc.continuousWithinAt

private theorem survival_limit (w : List I) :
    Tendsto (fun n => r.survival n w) atTop (𝓝 (r.law.real (⋂ n, alive w n))) := by
  have h := tendsto_measure_iInter_atTop (μ := r.law)
    (fun n => (alive_meas n w).nullMeasurableSet) (alive_antitone w) ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

private theorem one_sub_potential {h : ℝ} (hh : 0 ≤ h) (i : I) :
    1 - r.potential h [i] = h / (h + r.drop i) := by
  have hd := add_pos_of_nonneg_of_pos hh (r.drop_pos i)
  simp only [potential, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  field_simp
  ring

-- The infinite avoidance probability is bounded above by every discounted potential gap.
private theorem escape_le {h : ℝ} (hh : 0 < h) (ht : r.ratio h < 1) (i : I) :
    r.law.real (⋂ n, alive [i] n) ≤ h / (h + r.drop i) := by
  let p := r.law.real (⋂ n, alive [i] n)
  let z := r.discount h
  obtain ⟨hz, hz'⟩ := r.discount_mem hh ht
  have hlim : Tendsto (fun n : ℕ => (1 - z ^ n) * p) atTop (𝓝 p) := by
    simpa only [sub_zero, one_mul] using
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz')
        ).mul_const p
  apply le_of_tendsto' hlim
  intro n
  rw [← r.one_sub_potential hh.le i]
  apply le_trans _ (r.sandwich hh ht n [i]).1
  rw [← mul_neg_geom_sum, mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hz'.le)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.iInter_subset (alive [i]) k)) (pow_nonneg hz.le _)

private theorem partial_limit {m : ℝ} (hm : 0 ≤ m) (he : m = 0 ∨ r.ratio m = 1)
    (n : ℕ) (i : I) :
    Tendsto (fun h => r.partialMean (r.discount h) n [i]) (𝓝[>] m)
      (𝓝 (∑ k ∈ range n, r.survival k [i])) := by
  unfold partialMean
  exact tendsto_finsetSum _ fun k _ => by
    simpa only [one_pow, one_mul] using ((r.discount_limit hm he).pow k).mul_const
      (r.survival k [i])

-- First remove the discount at fixed horizon to obtain the reverse inequality, then
-- let the horizon increase. This also handles the critical case m = 0.
private theorem escape {m : ℝ} (hm : 0 ≤ m) (he : m = 0 ∨ r.ratio m = 1)
    (hl : r.ratio m ≤ 1) (i : I) :
    r.law.real (⋂ n, alive [i] n) = m / (m + r.drop i) := by
  have hq : Tendsto (fun h => h / (h + r.drop i)) (𝓝[>] m) (𝓝 (m / (m + r.drop i))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.div (tendsto_id.add_const _)
      (add_pos_of_nonneg_of_pos hm (r.drop_pos i)).ne')
  have hgood : ∀ᶠ h in 𝓝[>] m, 0 < h ∧ r.ratio h < 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hmh : m < h := hh
    exact ⟨hm.trans_lt hmh, (r.ratio_anti hm (hm.trans hmh.le) hmh).trans_le hl⟩
  apply le_antisymm
  · exact ge_of_tendsto hq (hgood.mono fun _ hh => r.escape_le hh.1 hh.2 i)
  apply ge_of_tendsto' (r.survival_limit [i])
  intro n
  have hd := r.discount_limit hm he
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hd).mul
    (r.partial_limit hm he n i)).add ((hd.pow n).mul_const (r.survival n [i]))
  simp only [sub_self, zero_mul, one_pow, one_mul, zero_add] at hlim
  apply le_of_tendsto_of_tendsto hq hlim
  filter_upwards [hgood] with h hh
  rw [← r.one_sub_potential hh.1.le i]
  exact (r.sandwich hh.1 hh.2 n [i]).2

-- Dividing by the distance of the discount from one distinguishes positive from null
-- recurrence. The same finite-horizon inequalities control both cases.
private theorem resolvent {h : ℝ} (hh : 0 < h) (ht : r.ratio h < 1) (i : I) :
    (1 - r.potential h [i]) / (1 - r.discount h) =
      (r.rate + h * (1 - r.ratio h)) / ((h + r.drop i) * (1 - r.ratio h)) := by
  have hr := r.rate_pos
  have h1 := sub_pos.mpr ht
  have hi := add_pos hh (r.drop_pos i)
  have hd := add_pos hr (mul_pos hh h1)
  rw [r.one_sub_potential hh.le, discount, sub_div' hd.ne', one_mul, add_sub_cancel_left]
  field_simp

private theorem mean_finite (ha : r.ratio 0 < 1) (i : I) :
    Summable (fun n => r.survival n [i]) := by
  have hi := r.drop_pos i
  have h1 := sub_pos.mpr ha
  apply summable_of_sum_range_le (c := r.rate / (r.drop i * (1 - r.ratio 0)))
    (fun _ => measureReal_nonneg)
  intro n
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    ((r.ratio_cont (le_refl 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hlim := (tendsto_const_nhds (x := r.rate) |>.add (hid.mul hs)).div
    ((hid.add_const (r.drop i)).mul hs) (by rw [zero_add]; exact (mul_pos hi h1).ne')
  simp only [zero_mul, zero_add, add_zero] at hlim
  apply le_of_tendsto_of_tendsto (r.partial_limit (le_refl 0) (Or.inl rfl) n i) hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have ht := (r.ratio_anti (le_refl 0) hh'.le hh').trans ha
  rw [Pi.div_apply, ← r.resolvent hh' ht i,
    le_div_iff₀ (sub_pos.mpr (r.discount_mem hh' ht).2), mul_comm]
  exact (r.sandwich hh' ht n [i]).1

private theorem mean_infinite (ha : r.ratio 0 = 1) (i : I) :
    ¬Summable (fun n => r.survival n [i]) := by
  intro hsum
  let K := ∑' n, r.survival n [i]
  have bound (h : ℝ) (hh : 0 < h) :
      r.rate + h * (1 - r.ratio h) ≤ K * ((h + r.drop i) * (1 - r.ratio h)) := by
    have ht := (r.ratio_anti (le_refl 0) hh.le hh).trans_eq ha
    have hz := r.discount_mem hh ht
    rw [← div_le_iff₀ (mul_pos (add_pos hh (r.drop_pos i)) (sub_pos.mpr ht)),
      ← r.resolvent hh ht i, div_le_iff₀ (sub_pos.mpr hz.2), mul_comm]
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2
    have hup := (tendsto_const_nhds (x := (1 - r.discount h) * K)).add hlim
    rw [add_zero] at hup
    apply ge_of_tendsto' hup
    intro n
    apply (r.sandwich hh ht n [i]).2.trans
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hz.2.le)) ?_
    · exact (sum_le_sum fun k _ => mul_le_of_le_one_left measureReal_nonneg
        (pow_le_one₀ hz.1.le hz.2.le)).trans (hsum.sum_le_tsum _ fun _ _ => measureReal_nonneg)
    · exact mul_le_of_le_one_right (pow_nonneg hz.1.le _) measureReal_le_one
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    ((r.ratio_cont (le_refl 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hle := le_of_tendsto_of_tendsto ((hid.mul hs).const_add r.rate)
    (((hid.add_const (r.drop i)).mul hs).const_mul K)
    (by filter_upwards [self_mem_nhdsWithin] with h hh; exact bound h hh)
  simp only [ha, sub_self, mul_zero, add_zero] at hle
  exact r.rate_pos.not_ge hle

section Clock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : RenewalProcess μ)

/-- The time spent away from the root after leaving it with the single letter `i`.
The command and clock streams have product law. Each interval contributes its full duration
if the root has not been visited by the tick at its start. A path that never returns and
whose epochs tend to infinity contributes `∞`. -/
def excursion (i : I) (y : (ℕ → Cmd) × Ω) : ℝ≥0∞ :=
  ∑' n, (alive [i] n).indicator (1 : (ℕ → Cmd) → ℝ≥0∞) y.1 * ENNReal.ofReal (p.gap n y.2)

/-- Physical time from a genuine departure of type `i` to the next visit to the empty word,
in expectation. This excludes the initial holding time at the root. -/
def meanExcursion (i : I) : ℝ≥0∞ := ∫⁻ y, excursion p i y ∂(r.law.prod μ)

private theorem mean_eq (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ) (i : I) :
    r.meanExcursion p i = (∑' n, r.law (alive [i] n)) * ENNReal.ofReal r.rate⁻¹ := by
  have hm (n : ℕ) : Measurable ((alive [i] n).indicator (1 : (ℕ → Cmd) → ℝ≥0∞)) :=
    measurable_one.indicator (alive_meas _ _)
  have ht (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (p.gap n ω)) :=
    (p.measurable_gap n).ennreal_ofReal
  unfold meanExcursion excursion
  rw [lintegral_tsum (f := fun n (y : (ℕ → Cmd) × Ω) =>
    (alive [i] n).indicator (1 : (ℕ → Cmd) → ℝ≥0∞) y.1 * ENNReal.ofReal (p.gap n y.2))
    (fun n => ((hm n |>.comp measurable_fst).mul ((ht n).comp measurable_snd)).aemeasurable),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  have hlaw := (p.identDistrib_gap n).symm.hasLaw hp
  rw [lintegral_prod_mul (hm n).aemeasurable (ht n).aemeasurable,
    lintegral_indicator_one (alive_meas _ _), ← ofReal_integral_eq_lintegral_ofReal
      (hlaw.integrable_of_expMeasure r.rate_pos) (ae_of_all _ (p.gap_nonneg n)),
    hlaw.integral_eq_inv_of_expMeasure r.rate_pos]

private theorem mean_lt_top_iff (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ) (i : I) :
    r.meanExcursion p i < ⊤ ↔ Summable (fun n => r.survival n [i]) := by
  rw [r.mean_eq p hp i]
  constructor
  · intro h
    apply ENNReal.summable_toReal (f := fun n => r.law (alive [i] n))
    intro he
    exact h.ne (ENNReal.mul_eq_top.mpr (.inr ⟨he,
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr r.rate_pos)).ne'⟩))
  · intro h
    apply ENNReal.mul_lt_top _ ENNReal.ofReal_lt_top
    simpa only [survival, ofReal_measureReal (measure_ne_top r.law _)] using h.tsum_ofReal_lt_top

/-- The continuous-time word with initial value `w`. Commands and clock are independent
under `r.law.prod μ`. With exponential gaps of rate `r.rate`, the attachment intensity is
`r.add i` and the intensity of detachment from a tip `i` is `r.drop i`. The counting process
uses zero as its default on paths with infinitely many ticks by a finite time. -/
def polymer (w : List I) (t : ℝ≥0) (y : (ℕ → Cmd) × Ω) : List I :=
  walk w y.1 (PoissonProcess.count p.gap t y.2)

-- At every epoch the word agrees with the corresponding discrete word, so avoiding
-- the root at all physical times is exactly avoiding it at the ticks.
private theorem avoid_prob (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ) (i : I) :
    (r.law.prod μ).real {y | ∀ t : ℝ≥0, polymer p [i] t y ≠ []} =
      r.law.real (⋂ n, alive [i] n) := by
  let E := ⋂ n, alive [i] n
  have hE : MeasurableSet E := MeasurableSet.iInter fun n => alive_meas n _
  have hall (n : ℕ) := (p.identDistrib_gap n).symm.hasLaw hp
  have hpos := PoissonProcess.ae_interarrival_pos (r := ⟨r.rate, r.rate_pos.le⟩)
    (NNReal.coe_pos.mp r.rate_pos) hall
  have h : {y | ∀ t : ℝ≥0, polymer p [i] t y ≠ []} =ᵐ[r.law.prod μ] Prod.fst ⁻¹' E := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpos] with y hy
    change (∀ t, polymer p [i] t y ≠ []) ↔ y.1 ∈ E
    constructor
    · intro hx
      refine Set.mem_iInter.mpr fun n k _ => ?_
      let t := PoissonProcess.arrivalTime p.gap k y.2
      have ht : 0 ≤ t := sum_nonneg fun j _ => p.gap_nonneg j _
      have hs : t < PoissonProcess.arrivalTime p.gap (k + 1) y.2 :=
        PoissonProcess.arrivalTime_strictMono hy (Nat.lt_succ_self k)
      have he := PoissonProcess.count_of_gap p.gap y.2 (fun j => (hy j).le) (t := ⟨t, ht⟩) k
        ⟨le_rfl, hs⟩
      simpa only [polymer, he] using hx ⟨t, ht⟩
    · intro hx t
      let n := PoissonProcess.count p.gap t y.2
      exact Set.mem_iInter.mp hx n n le_rfl
  rw [measureReal_def, measure_congr h,
    measurePreserving_fst.measure_preimage hE.nullMeasurableSet]
  rfl

/-- **Recurrence criterion for stochastic copolymerization.** Let each of finitely many
letters have positive attachment and removal rates. Use independent commands with an
independent renewal clock whose first gap is exponential of rate `r.rate`. The clock is
Poisson, and the rates of the two commands for `i` are the prescribed rates. Removal
requires a matching tip.

Use the empty word as the reference state. Test recurrence after each possible genuine
departure to a singleton `[i]`, excluding the initial hold at the root. For
`α = ∑ i, add i / drop i < 1`, return is almost sure with finite mean duration
(positive recurrence). For `α = 1`, return is almost sure with infinite mean duration
(null recurrence). For `α > 1`, every such excursion has positive probability of never
returning (transience). The time variable is physical time, not the number of commands.

Source: D. F. Anderson, J. Ma, P. Gagrani, "Mathematical analysis for a class of stochastic
copolymerization processes", *Bulletin of Mathematical Biology* 88(2) (2026), 15, Theorem 3.1,
Theorems 4.1 and 4.2, Propositions 4.3-4.5, Theorem 5.1,
<https://doi.org/10.1007/s11538-025-01585-0> (preprint arXiv:2510.05383) (not read; unverified). -/
theorem recurrence (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ) :
    let α := ∑ i, r.add i / r.drop i
    let escapeProb := fun i : I => (r.law.prod μ).real {y | ∀ t : ℝ≥0, polymer p [i] t y ≠ []}
    IsPoissonProcess (PoissonProcess.count p.gap) r.rate.toNNReal μ ∧
    (∀ i, r.rate * r.command.toMeasure.real {Sum.inl i} = r.add i ∧
      r.rate * r.command.toMeasure.real {Sum.inr i} = r.drop i) ∧
    (α < 1 → ∀ i, escapeProb i = 0 ∧ r.meanExcursion p i < ⊤) ∧
    (α = 1 → ∀ i, escapeProb i = 0 ∧ r.meanExcursion p i = ⊤) ∧
    (1 < α → ∀ i, 0 < escapeProb i) := by
  intro α escapeProb
  have ha : r.ratio 0 = α := by simp [ratio, α]
  have hrec (hl : α ≤ 1) (i : I) : escapeProb i = 0 := by
    unfold escapeProb
    rw [r.avoid_prob p hp, r.escape (le_refl 0) (Or.inl rfl) (ha.trans_le hl), zero_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (p.rate_eq_and_isPoissonProcess_count (Real.toNNReal_pos.mpr r.rate_pos)
      (by rwa [Real.coe_toNNReal _ r.rate_pos.le])).2
  · intro i
    have he (c : Cmd) : r.command.toMeasure.real {c} = r.mass c := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (command_singleton c)]
      exact ENNReal.toReal_ofReal (r.mass_pos c).le
    rw [he, he]
    exact ⟨mul_div_cancel₀ _ r.rate_pos.ne', mul_div_cancel₀ _ r.rate_pos.ne'⟩
  · intro hl i
    exact ⟨hrec hl.le i, (r.mean_lt_top_iff p hp i).mpr (r.mean_finite (ha.trans_lt hl) i)⟩
  · intro hl i
    exact ⟨hrec hl.le i, not_lt_top_iff.mp (fun ht =>
      r.mean_infinite (ha.trans hl) i ((r.mean_lt_top_iff p hp i).mp ht))⟩
  · intro hl i
    obtain ⟨m, ⟨hm, he⟩, _⟩ := r.root (hl.trans_eq ha.symm)
    unfold escapeProb
    rw [r.avoid_prob p hp, r.escape hm.le (Or.inr he) he.le]
    exact div_pos hm (add_pos hm (r.drop_pos i))

end Clock
end Rates

/-! ## Counting letters still present -/

-- Coupling with the same commands leaves at most a suffix of the initial word.
private theorem suffix (w : List I) (x : ℕ → Cmd) (n : ℕ) :
    ∃ u : List I, walk w x n = walk [] x n ++ u ∧ u.length ≤ w.length := by
  induction n with
  | zero => exact ⟨w, rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, hlen⟩ := ih
    rw [walk, walk, hu]
    cases x n with
    | inl j => exact ⟨u, rfl, hlen⟩
    | inr j =>
      cases walk [] x n with
      | nil =>
        refine ⟨step u (.inr j), rfl, le_trans ?_ hlen⟩
        cases u with
        | nil => exact le_rfl
        | cons k l => simp only [step]; split <;> simp
      | cons k l =>
        refine ⟨u, ?_, hlen⟩
        by_cases h : j = k <;> simp [step, h]

-- Until the original letter is removed the two words differ by exactly that letter.
-- At its removal the comparison word is empty and the same pop has no effect on it.
private theorem singleton_word (i : I) (x : ℕ → Cmd) (n : ℕ) :
    (x ∈ alive [i] n → walk [i] x n = walk [] x n ++ [i]) ∧
    (x ∉ alive [i] n → walk [i] x n = walk [] x n) := by
  induction n with
  | zero => simp [alive_zero, walk]
  | succ n ih =>
    by_cases h : x ∈ alive [i] n
    · have hm : x ∈ alive [i] (n + 1) ↔ walk [i] x (n + 1) ≠ [] := by
        refine ⟨fun hx => hx _ le_rfl, fun hn j hj => ?_⟩
        rcases (Nat.le_succ_iff.mp hj) with hj | rfl
        · exact h _ hj
        · exact hn
      rw [hm, walk, walk, ih.1 h]
      cases x n with
      | inl j => simp [step]
      | inr j =>
        cases walk [] x n with
        | nil => by_cases he : j = i <;> simp [step, he]
        | cons k l => by_cases he : j = k <;> simp [step, he]
    · exact ⟨fun hx => (h (alive_antitone [i] (Nat.le_succ n) hx)).elim, fun _ => by
        rw [walk, walk, ih.2 h]⟩

private def mark (i : I) (B : Set (ℕ → Cmd)) : (ℕ → Cmd) → ℝ :=
  (first (.inl i) B).indicator 1

private theorem mark_mono (i : I) {A B : Set (ℕ → Cmd)} (h : A ⊆ B) (x : ℕ → Cmd) :
    mark i A x ≤ mark i B x := by
  unfold mark
  exact Set.indicator_le_indicator_of_subset
    (Set.inter_subset_inter_right _ (Set.preimage_mono h)) (fun _ => zero_le_one) x

private theorem count_step (i : I) (x : ℕ → Cmd) (n : ℕ) :
    ((walk [] x (n + 1)).count i : ℝ) =
      ((walk [] (shift x) n).count i : ℝ) + mark i (alive [i] n) x := by
  classical
  rw [first_step]
  cases hx : x 0 with
  | inr j => simp [step, mark, first, Set.indicator, hx]
  | inl j =>
    by_cases h : shift x ∈ alive [j] n
    · rw [show step [] (.inl j) = [j] from rfl, (singleton_word j (shift x) n).1 h]
      by_cases he : j = i
      · subst j; simp [mark, first, Set.indicator, hx, h]
      · simp [mark, first, Set.indicator, hx, he]
    · rw [show step [] (.inl j) = [j] from rfl, (singleton_word j (shift x) n).2 h]
      by_cases he : j = i
      · subst j; simp [mark, first, Set.indicator, hx, h]
      · simp [mark, first, Set.indicator, hx, he]

private def hits (i : I) (B : Set (ℕ → Cmd)) (n : ℕ) (x : ℕ → Cmd) : ℝ :=
  ∑ k ∈ range n, mark i B (shift^[k] x)

private theorem hits_succ (i : I) (B : Set (ℕ → Cmd)) (n : ℕ) (x : ℕ → Cmd) :
    hits i B (n + 1) x = hits i B n (shift x) + mark i B x := by
  simp only [hits, sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero_apply]

-- A surviving push either survives its first L subsequent commands, or was made in the
-- last L steps. Permanent pushes give a lower bound without a boundary correction.
private theorem count_bounds (i : I) (L n : ℕ) (x : ℕ → Cmd) :
    hits i (⋂ j, alive [i] j) n x ≤ ((walk [] x n).count i : ℝ) ∧
    ((walk [] x n).count i : ℝ) ≤ hits i (alive [i] L) n x + (min L n : ℕ) := by
  induction n generalizing x with
  | zero => simp [hits, walk]
  | succ n ih =>
    rw [hits_succ, hits_succ, count_step]
    refine ⟨add_le_add (ih (shift x)).1 (mark_mono i (Set.iInter_subset _ n) x), ?_⟩
    have h := (ih (shift x)).2
    by_cases hn : L ≤ n
    · rw [min_eq_left (hn.trans (Nat.le_succ n))]
      rw [min_eq_left hn] at h
      linarith [mark_mono i (alive_antitone [i] hn) x]
    · have hs : n + 1 ≤ L := Nat.lt_of_not_ge hn
      rw [min_eq_right hs, Nat.cast_add, Nat.cast_one]
      rw [min_eq_right (le_trans (Nat.le_succ _) hs)] at h
      have hle : mark i (alive [i] n) x ≤ 1 := by
        unfold mark; simp only [Set.indicator, Pi.one_apply]; split <;> simp
      have hge : 0 ≤ mark i (alive [i] L) x := by
        unfold mark; simp only [Set.indicator, Pi.one_apply]; split <;> simp
      linarith

private theorem count_length (w : List I) : ∑ i, w.count i = w.length := by
  simpa only [Multiset.coe_count, Multiset.coe_card] using
    (Multiset.sum_count_eq_card (m := (w : Multiset I)) (s := univ) (fun i _ => mem_univ i))

namespace Rates

variable (r : Rates d)

private theorem hits_limit (i : I) {B : Set (ℕ → Cmd)} (hB : MeasurableSet B) :
    ∀ᵐ x ∂r.law, Tendsto (fun n : ℕ => hits i B n x / n) atTop
      (𝓝 (r.mass (.inl i) * r.law.real B)) := by
  have h := first_meas (.inl i) hB
  have hi : Integrable (mark i B) r.law := (integrable_const (1 : ℝ)).indicator h
  have he : (∫ x, mark i B x ∂r.law) = r.mass (.inl i) * r.law.real B :=
    (integral_indicator_one h).trans (r.first_prob _ hB)
  rw [← he]
  filter_upwards [MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic
    (ergodic_shift r.command.toMeasure) hi] with x hx
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, hits, div_eq_inv_mul] using hx

-- The permanent-letter event depends on the entire future. The shift theorem applies
-- to this event just as it does to finite windows; no independence of the indicators is used.
private theorem count_limit (w : List I) (i : I) :
    ∀ᵐ x ∂r.law, Tendsto (fun n : ℕ => ((walk w x n).count i : ℝ) / n) atTop
      (𝓝 (r.mass (.inl i) * r.law.real (⋂ n, alive [i] n))) := by
  have hA := MeasurableSet.iInter fun n => alive_meas n [i]
  filter_upwards [r.hits_limit i hA,
    ae_all_iff.mpr (fun L => r.hits_limit i (alive_meas L [i]))] with x hforever hwindow
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hforever.eventually (lt_mem_nhds ha)] with n hn
    obtain ⟨u, hu, _⟩ := suffix w x n
    rw [hu, List.count_append, Nat.cast_add]
    exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right ((count_bounds i 0 n x).1.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  · obtain ⟨L, hL⟩ := (((r.survival_limit [i]).const_mul (r.mass (.inl i))).eventually
      (gt_mem_nhds hb)).exists
    have hup := (hwindow L).add (tendsto_const_div_atTop_nhds_zero_nat ((L : ℝ) + w.length))
    rw [add_zero] at hup
    filter_upwards [hup.eventually (gt_mem_nhds hL)] with n hn
    obtain ⟨u, hu, hlen⟩ := suffix w x n
    rw [hu, List.count_append, Nat.cast_add]
    apply lt_of_le_of_lt _ hn
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hu' : (u.count i : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length.trans hlen
    have hl : ((min L n : ℕ) : ℝ) ≤ L := by exact_mod_cast min_le_left L n
    linarith [(count_bounds i L n x).2]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : RenewalProcess μ)

private theorem clock_limit (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 => (PoissonProcess.count p.gap t ω : ℝ) / t) atTop
      (𝓝 r.rate) := by
  have h := p.ae_tendsto_count_div (p.isPositiveRecurrent_iff_integrable.mpr
    (hp.integrable_of_expMeasure r.rate_pos))
  rw [(p.rate_eq_and_isPoissonProcess_count (r := ⟨r.rate, r.rate_pos.le⟩)
    (NNReal.coe_pos.mp r.rate_pos) hp).1] at h
  exact h

private theorem physical_counts (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ)
    {m : ℝ} (hm : 0 < m) (he : r.ratio m = 1) (w : List I) :
    ∀ᵐ y ∂r.law.prod μ, ∀ i : I,
      Tendsto (fun t : ℝ≥0 => ((polymer p w t y).count i : ℝ) / t) atTop
        (𝓝 (m * (r.add i / (m + r.drop i)))) := by
  have hevent := ae_all_iff.mpr fun i => r.count_limit w i
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hevent,
    Measure.quasiMeasurePreserving_snd.ae (r.clock_limit p hp)] with y hx hc
  let N (t : ℝ≥0) := PoissonProcess.count p.gap t y.2
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hN : Tendsto N atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (hc.pos_mul_atTop r.rate_pos ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t h
    exact div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr h.ne')
  intro i
  have hl := ((hx i).comp hN).mul hc
  rw [r.escape hm.le (Or.inr he) he.le] at hl
  have hcst : r.mass (.inl i) * (m / (m + r.drop i)) * r.rate = m * (r.add i / (m + r.drop i)) := by
    have := r.rate_pos
    simp only [mass, Sum.elim_inl]
    field_simp
  rw [hcst] at hl
  refine hl.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with t h
  exact div_mul_div_cancel₀ (by exact_mod_cast h.ne' : (N t : ℝ) ≠ 0)

private theorem flux {m : ℝ} (hm : 0 < m) (he : r.ratio m = 1) :
    (∑ i, r.add i) - ∑ i, r.drop i * (r.add i / (m + r.drop i)) = m := by
  calc
    _ = m * r.ratio m := by
      rw [← sum_sub_distrib, ratio, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hi := add_pos hm (r.drop_pos i)
      field_simp
      ring
    _ = m := by rw [he, mul_one]

/-- **Limiting composition and growth speed of stochastic copolymerization.** On a finite
nonempty alphabet with positive attachment and detachment rates, suppose the sum of the
attachment-to-detachment ratios is greater than one. Use the independent command stream
with an independent renewal clock whose first gap is exponential with rate `r.rate`.

There is exactly one positive `m` for which the fractions `r.add i / (m + r.drop i)` sum
to one. From any initial finite word, almost surely, every type's fraction in the current
word converges to that value and length divided by physical time tends to `m`. This speed
is the total attachment rate minus the sum of the detachment rates weighted by the limiting
fractions. Fractions in the empty word and division by zero at time zero use the value zero.

Source: D. F. Anderson, J. Ma, P. Gagrani, "Mathematical analysis for a class of stochastic
copolymerization processes", *Bulletin of Mathematical Biology* 88(2) (2026), 15, Theorem 3.1,
Theorems 4.1 and 4.2, Propositions 4.3-4.5, Theorem 5.1,
<https://doi.org/10.1007/s11538-025-01585-0> (preprint arXiv:2510.05383) (not read; unverified). -/
theorem composition_and_speed (hp : HasLaw (p.gap 0) (expMeasure r.rate) μ)
    (ha : 1 < ∑ i, r.add i / r.drop i) :
    ∃ m : ℝ, 0 < m ∧ r.ratio m = 1 ∧ (∀ u, 0 < u → r.ratio u = 1 → u = m) ∧
      (∑ i, r.add i) - ∑ i, r.drop i * (r.add i / (m + r.drop i)) = m ∧
      ∀ w : List I, ∀ᵐ y ∂r.law.prod μ,
        Tendsto (fun t : ℝ≥0 => ((polymer p w t y).length : ℝ) / t) atTop (𝓝 m) ∧
        ∀ i, Tendsto (fun t : ℝ≥0 =>
          ((polymer p w t y).count i : ℝ) / (polymer p w t y).length) atTop
            (𝓝 (r.add i / (m + r.drop i))) := by
  obtain ⟨m, ⟨hm, he⟩, hu⟩ := r.root (by simpa [ratio] using ha)
  refine ⟨m, hm, he, fun u h₁ h₂ => hu u ⟨h₁, h₂⟩, r.flux hm he, fun w => ?_⟩
  filter_upwards [r.physical_counts p hp hm he w] with y h
  have hlen : Tendsto (fun t : ℝ≥0 => ((polymer p w t y).length : ℝ) / t) atTop (𝓝 m) := by
    have hsum := tendsto_finsetSum univ (fun i _ => h i)
    have hmass : ∑ i, m * (r.add i / (m + r.drop i)) = m := by
      rw [← mul_sum]; exact (congrArg (m * ·) he).trans (mul_one m)
    simpa only [← sum_div, ← Nat.cast_sum, count_length, hmass] using hsum
  refine ⟨hlen, fun i => ?_⟩
  have hfrac := (h i).div hlen hm.ne'
  rw [mul_div_cancel_left₀ _ hm.ne'] at hfrac
  refine hfrac.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact div_div_div_cancel_right₀ (NNReal.coe_ne_zero.mpr ht.ne') _ _

end Rates
end Copolymerization
