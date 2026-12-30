/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHitting
import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import MathlibExt.Analysis.Integration.UniformMeshRiemannSums
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invasion and the potential barrier of the stochastic logistic process

For a nearest-neighbor population process, first passage to either endpoint can be studied
on the finite interval between them, stopped at both ends. The jump chain determines which
endpoint is reached first; the hitting times themselves are in continuous time.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Real Finset
open MathlibExt.Probability.BirthDeathChain MathlibExt.Analysis.Integration
open scoped ENNReal NNReal

namespace StochasticLogistic

section Absorption

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Q : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem absorbing_path {a : S} (ha : Q a a = 0) (ω : ℕ → (S → S) × ℝ) (t : ℝ≥0) :
    ctmcPath Q a ω t = a := by
  rw [ctmcPath_eq_ite, ctmcHoldingTime, ctmcJumpChain, ite_eq_left ha,
    ite_eq_left ENNReal.coe_lt_top]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem visit_index (i : S) {ω : ℕ → (S → S) × ℝ}
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) (t : ℝ≥0) :
    ∃ n, ctmcPath Q i ω t = ctmcJumpChain i ω n ∧ ctmcJumpTime Q i ω n < ∞ := by
  have h : ∃ n, (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1) :=
    ((hω.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds ENNReal.coe_lt_top)).exists
  classical
  have hle : ctmcJumpTime Q i ω (Nat.find h) ≤ t := by
    generalize hn : Nat.find h = n
    cases n with
    | zero => simp [ctmcJumpTime]
    | succ n => exact not_lt.mp (Nat.find_min h (show n < Nat.find h by omega))
  exact ⟨_, ctmcPath_eq_of_mem i ω hle (Nat.find_spec h), hle.trans_lt ENNReal.coe_lt_top⟩

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem absorbing_index {a : S} (ha : Q a a = 0) {i : S} {ω : ℕ → (S → S) × ℝ}
    {j k : ℕ} (hj : ctmcJumpChain i ω j = a) (hk : ctmcJumpTime Q i ω k < ∞) : k ≤ j := by
  by_contra! h
  have hf := (ctmcJumpTime_mono i ω (Nat.succ_le_of_lt h)).trans_lt hk
  rw [ctmcJumpTime, sum_range_succ, ctmcHoldingTime, hj, ite_eq_left ha, add_top] at hf
  exact lt_irrefl _ hf

-- A visit to an absorbing state precludes a visit to a different absorbing state, even
-- for a path with some zero holding times. Non-explosion rules out the default path value.
private theorem first_hit_eq_jump (hQ : IsRateMatrix Q) {a b : S} (ha : Q a a = 0)
    (hb : Q b b = 0) (hne : a ≠ b) (i : S) :
    (ctmcInputMeasure hQ).real {ω | ctmcHittingTime Q i {a} ω < ctmcHittingTime Q i {b} ω} =
      ctmcJumpHitProb hQ {a} i := by
  apply le_antisymm
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω ht
    have hex : ∃ t, ctmcPath Q i ω t ∈ ({a} : Set S) := by
      by_contra! h
      have he : ctmcHittingTime Q i {a} ω = ∞ := iInf₂_eq_top.mpr fun t h' => (h t h').elim
      exact not_lt_of_ge (he.ge.trans' le_top) ht
    obtain ⟨t, ht⟩ := hex
    obtain ⟨n, hn, _⟩ := visit_index i hω t
    exact ⟨n, hn ▸ ht⟩
  · apply (ctmcJumpHitProb_le_real_path hQ {a} i).trans
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω hw
    obtain ⟨t, _, ht⟩ := hw
    have he : ctmcHittingTime Q i {b} ω = ∞ := by
      apply iInf₂_eq_top.mpr
      intro u hu
      obtain ⟨j, hj, hj'⟩ := visit_index i hω t
      obtain ⟨k, hk, hk'⟩ := visit_index i hω u
      have hja : ctmcJumpChain i ω j = a := hj.symm.trans ht
      have hkb : ctmcJumpChain i ω k = b := hk.symm.trans hu
      have hjk := le_antisymm (absorbing_index hb hkb hj') (absorbing_index ha hja hk')
      exact (hne (hja.symm.trans (hjk ▸ hkb))).elim
    change ctmcHittingTime Q i {a} ω < ctmcHittingTime Q i {b} ω
    rw [he]
    exact lt_of_le_of_lt (iInf₂_le t ht) ENNReal.coe_lt_top

private theorem jump_never (hQ : IsRateMatrix Q) {a b : S} (hb : Q b b = 0) (hne : a ≠ b) :
    ctmcJumpHitProb hQ {a} b = 0 := by
  refine le_antisymm ((ctmcJumpHitProb_le_real_path hQ {a} b).trans ?_)
    (ctmcJumpHitProb_nonneg _ _ _)
  simp [absorbing_path hb, Ne.symm hne]

end Absorption

/-! ## The stopped population process -/

/-- Per-capita rates on nonnegative densities. Birth is positive and nonincreasing, death
is nonnegative and nondecreasing, and both are continuous. Death is positive at every
positive density, so the log ratio is finite there. Its value at zero need not be finite
in the limiting sense: death at zero may vanish. Values at negative densities are unused. -/
structure Rates where
  /-- Per-capita birth rate. -/
  birth : ℝ → ℝ
  /-- Per-capita death rate. -/
  death : ℝ → ℝ
  /-- Birth rates are continuous on the density domain. -/
  birth_cont : ContinuousOn birth (Set.Ici 0)
  /-- Death rates are continuous on the density domain. -/
  death_cont : ContinuousOn death (Set.Ici 0)
  /-- Birth decreases weakly with density. -/
  birth_anti : AntitoneOn birth (Set.Ici 0)
  /-- Death increases weakly with density. -/
  death_mono : MonotoneOn death (Set.Ici 0)
  /-- A density in the model has positive birth rate. -/
  birth_pos : ∀ x, 0 ≤ x → 0 < birth x
  /-- The limiting death rate at zero is nonnegative. -/
  death_zero : 0 ≤ death 0
  /-- The death rate is positive in the interior. -/
  death_pos : ∀ x, 0 < x → 0 < death x

namespace Rates

variable (r : Rates)

/-- Generator at scale `n`, stopped on hitting `0` or `B`. For `0 < i < B`, the rates to
`i+1` and `i-1` are `i birth(i/n)` and `i death(i/n)`. The diagonal is minus their sum.
For the unused scale `n = 0` the density argument defaults to zero. -/
def generator (n B : ℕ) : Matrix (Fin (B + 1)) (Fin (B + 1)) ℝ := fun i j =>
  if 0 < i.val ∧ i.val < B then
    let x := (i.val : ℝ) / n
    if j.val = i.val + 1 then i.val * r.birth x
    else if j.val + 1 = i.val then i.val * r.death x
    else if i = j then -(i.val * (r.birth x + r.death x)) else 0
  else 0

private def up (n B i : ℕ) : ℝ :=
  if 0 < i ∧ i < B then r.birth (i / (n : ℝ)) / (r.birth (i / (n : ℝ)) + r.death (i / (n : ℝ)))
  else 0

private def down (n B i : ℕ) : ℝ :=
  if 0 < i ∧ i < B then r.death (i / (n : ℝ)) / (r.birth (i / (n : ℝ)) + r.death (i / (n : ℝ)))
  else 0

private theorem nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ r.death x :=
  r.death_zero.trans (r.death_mono (le_refl 0) hx hx)

private theorem total_pos (n i : ℕ) :
    0 < r.birth (i / (n : ℝ)) + r.death (i / (n : ℝ)) :=
  add_pos_of_pos_of_nonneg (r.birth_pos _ (by positivity)) (r.nonneg _ (by positivity))

private theorem step_sum (n : ℕ) {B i : ℕ} (h : 0 < i ∧ i < B) :
    r.up n B i + r.down n B i = 1 := by
  rw [up, down, ite_eq_left h, ite_eq_left h, ← add_div, div_self (r.total_pos n i).ne']

private theorem step_le (n B : ℕ) (i : ℕ) (_ : i ≤ B) :
    0 ≤ r.up n B i ∧ 0 ≤ r.down n B i ∧ r.up n B i + r.down n B i ≤ 1 := by
  by_cases h : 0 < i ∧ i < B
  · have ht := (r.total_pos n i).le
    rw [r.step_sum n h, up, down, ite_eq_left h, ite_eq_left h]
    exact ⟨div_nonneg (r.birth_pos _ (by positivity)).le ht,
      div_nonneg (r.nonneg _ (by positivity)) ht, le_rfl⟩
  · simp [up, down, h]

private theorem step_pos {n : ℕ} (hn : 0 < n) (B : ℕ) (i : ℕ) (hi : 0 < i) (hiB : i < B) :
    0 < r.up n B i ∧ 0 < r.down n B i := by
  rw [up, down, ite_eq_left ⟨hi, hiB⟩, ite_eq_left ⟨hi, hiB⟩]
  exact ⟨div_pos (r.birth_pos _ (by positivity)) (r.total_pos n i),
    div_pos (r.death_pos _ (by positivity)) (r.total_pos n i)⟩

private def stepMatrix (n B : ℕ) := Matrix.of (prob (r.up n B) (r.down n B) B)

private theorem stochastic (n B : ℕ) :
    r.stepMatrix n B ∈ Matrix.rowStochastic ℝ (Fin (B + 1)) :=
  of_prob_mem_rowStochastic (r.step_le n B) (by simp [up]) (by simp [down])
    (by simp [up]) (by simp [down])

private theorem boundary_step {B : ℕ} (n : ℕ) (i j : Fin (B + 1))
    (h : ¬(0 < i.val ∧ i.val < B)) : r.stepMatrix n B i j = if i = j then 1 else 0 := by
  have he : i = 0 ∨ i = Fin.last B := by
    have := i.isLt
    rcases (show i.val = 0 ∨ i.val = B by omega) with he | he
    · exact .inl (Fin.ext he)
    · exact .inr (Fin.ext he)
  change prob (r.up n B) (r.down n B) B i j = _
  rcases he with rfl | rfl
  · rw [prob_zero (a := r.up n B) (b := r.down n B) (by simp [up]) (by simp [down])]
    simp only [eq_comm (a := j)]
  · rw [prob_last (a := r.up n B) (b := r.down n B) (by simp [up]) (by simp [down])]
    simp only [eq_comm (a := j)]

private theorem generator_entry (n B : ℕ) (i j : Fin (B + 1)) :
    r.generator n B i j = (i.val * (r.birth (i.val / (n : ℝ)) + r.death (i.val / (n : ℝ)))) *
      (r.stepMatrix n B i j - if i = j then 1 else 0) := by
  have ht := r.total_pos n i.val
  by_cases h : 0 < i.val ∧ i.val < B
  · have hsum := r.step_sum n h
    rw [generator, ite_eq_left h]
    simp only [stepMatrix, Matrix.of_apply, prob]
    by_cases he : i = j
    · subst j
      simp only [Nat.ne_of_lt (Nat.lt_succ_self _), Nat.succ_ne_self, ite_false, ite_true]
      rw [show 1 - r.up n B i.val - r.down n B i.val = 0 by linarith]; ring
    · simp only [he, Ne.symm he, ite_false, sub_zero, up, down, ite_eq_left h]
      split_ifs <;> first | exact (mul_zero _).symm | field_simp
  · rw [generator, ite_eq_right h, r.boundary_step n i j h, sub_self, mul_zero]

/-- For rates as in `Rates` and any natural numbers `n` and `B`, the stopped generator
has nonnegative off-diagonal entries and zero row sums. Its boundary states `0` and `B`
absorb. At `n = 0` the density defaults to zero. If `B ≤ 1` there is no interior state. -/
theorem isRateMatrix (n B : ℕ) : IsRateMatrix (r.generator n B) := by
  have hp := Matrix.mem_rowStochastic_iff_sum.mp (r.stochastic n B)
  constructor
  · intro i j h
    rw [generator_entry, ite_eq_right h, sub_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (r.total_pos n i.val).le) (hp.1 i j)
  · intro i
    simp only [r.generator_entry, ← mul_sum, sum_sub_distrib, hp.2 i, sum_ite_eq, mem_univ,
      ite_true, sub_self, mul_zero]

private theorem jump_eq (n B : ℕ) : ctmcJumpMatrix (r.generator n B) = r.stepMatrix n B := by
  ext i j
  by_cases h : 0 < i.val ∧ i.val < B
  · have hd : r.generator n B i i =
        -(i.val * (r.birth (i.val / (n : ℝ)) + r.death (i.val / (n : ℝ)))) := by
      simp [generator, h]
    have ht := mul_pos (Nat.cast_pos.mpr h.1 : (0 : ℝ) < i.val) (r.total_pos n i.val)
    rw [ctmcJumpMatrix, hd, ite_eq_right (neg_ne_zero.mpr ht.ne'), neg_neg]
    by_cases he : i = j
    · subst j
      simp [stepMatrix, prob, show 1 - r.up n B i.val - r.down n B i.val = 0 by
        linarith [r.step_sum n h]]
    · rw [ite_eq_right he, generator_entry, ite_eq_right he, sub_zero,
        mul_div_cancel_left₀ _ ht.ne']
  · have he : r.generator n B i i = 0 := by rw [generator, ite_eq_right h]
    rw [ctmcJumpMatrix, ite_eq_left he, r.boundary_step n i j h]

/-- Probability of hitting zero before population `B`, at positive scale `n` from `m`.
The continuous-time chain stops at either endpoint. Starting at or above `B` gives zero:
a nearest-neighbor path to extinction must meet `B` first. This includes `B = 0`, when
the two hitting times coincide. The scale `n = 0` is unused and returns zero. -/
def extinctionFirst (n B m : ℕ) : ℝ :=
  if h : 0 < n ∧ m < B then
    let i : Fin (B + 1) := ⟨m, by omega⟩
    (ctmcInputMeasure (r.isRateMatrix n B)).real {ω |
      ctmcHittingTime (r.generator n B) i {0} ω <
        ctmcHittingTime (r.generator n B) i {Fin.last B} ω}
  else 0

/-- Probability of reaching population `B` or higher before extinction, from `m` at
positive scale `n` and with `B > 0`. Below `B` this uses the actual hitting times of the
stopped chain. From `m ≥ B` the threshold is already attained. The default is one for
`B = 0` and for the unused scale `n = 0`. -/
def reachFirst (n B m : ℕ) : ℝ :=
  if h : 0 < n ∧ m < B then
    let i : Fin (B + 1) := ⟨m, by omega⟩
    (ctmcInputMeasure (r.isRateMatrix n B)).real {ω |
      ctmcHittingTime (r.generator n B) i {Fin.last B} ω <
        ctmcHittingTime (r.generator n B) i {0} ω}
  else 1

-- The complement of the jump-chain hitting probability at zero is harmonic with
-- boundary values zero and one. Identify it using the existing birth-death scale formula.
private theorem jump_scale {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (i : Fin (B + 1)) :
    ctmcJumpHitProb (r.isRateMatrix n B) {0} i =
      1 - scale (r.up n B) (r.down n B) i.val / scale (r.up n B) (r.down n B) B ∧
    ctmcJumpHitProb (r.isRateMatrix n B) {Fin.last B} i =
      1 - ctmcJumpHitProb (r.isRateMatrix n B) {0} i := by
  let P := r.stepMatrix n B
  let H := ctmcJumpHitProb (r.isRateMatrix n B) ({0} : Set (Fin (B + 1)))
  let z := Fin.last B
  have hne : (0 : Fin (B + 1)) ≠ z := fun he => hB.ne (congrArg Fin.val he)
  have hreach : ∀ x ∉ ({0, z} : Set (Fin (B + 1))),
      ∃ k, ∃ b ∈ ({0, z} : Set (Fin (B + 1))), 0 < (P ^ k) x b := by
    intro x hx
    have hx0 : x ≠ 0 := fun he => hx (by simp [he])
    obtain ⟨k, hk⟩ := exists_pow_apply_pos_last (r.step_le n B)
      (fun j hj hjB => (r.step_pos hn B j hj hjB).1) x
      (Nat.pos_of_ne_zero fun he => hx0 (Fin.ext he))
    exact ⟨k, z, by simp, hk⟩
  have hh (x : Fin (B + 1)) (hx : x ∉ ({0, z} : Set (Fin (B + 1)))) :
      1 - H x = ∑ y, P x y * (1 - H y) := by
    have h : H x = ∑ y, P x y * H y := by
      unfold H P
      rw [← jump_eq]
      exact ctmcJumpHitProb_eq_sum _ (fun he => hx (Set.mem_insert_iff.mpr (Or.inl he)))
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [← h, (Matrix.mem_rowStochastic_iff_sum.mp (r.stochastic n B)).2 x]
  have hz : H z = 0 := jump_never _ (by simp [z, generator]) hne
  have h0 : H 0 = 1 := ctmcJumpHitProb_of_mem _ rfl
  have hlim := Matrix.limUnder_pow_apply_eq_of_harmonic (r.stochastic n B)
    (B := {0, z}) (by
      rintro b (rfl | rfl)
      · exact of_prob_zero_zero (by simp [up]) (by simp [down])
      · exact of_prob_last_last (by simp [up]) (by simp [down]))
    hreach (z := z) (by simp) (φ := fun x => 1 - H x) hh (by rw [hz, sub_zero])
    (by
      rintro x (rfl | rfl) hx
      · rw [h0, sub_self]
      · exact (hx rfl).elim) i
  have hs := tendsto_pow_apply_last hB.ne' (r.step_le n B) (r.step_pos hn B)
    (by simp [up]) (by simp [down]) (by simp [up]) (by simp [down]) i
  constructor
  · rw [← hs.limUnder_eq,
      show Matrix.of (prob (r.up n B) (r.down n B) B) = r.stepMatrix n B from rfl,
      hlim, sub_sub_cancel]
  · apply Matrix.eq_of_harmonic (r.stochastic n B) hreach
      (f := ctmcJumpHitProb (r.isRateMatrix n B) {z}) (g := fun x => 1 - H x) _ hh _ i
    · intro x hx
      rw [← jump_eq]
      exact ctmcJumpHitProb_eq_sum _ (fun he => hx (Set.mem_insert_of_mem _ he))
    · rintro x (rfl | rfl)
      · rw [jump_never _ (by simp [generator]) hne.symm, h0, sub_self]
      · rw [ctmcJumpHitProb_of_mem _ (Set.mem_singleton z), hz, sub_zero]

private theorem reach_eq (n B m : ℕ) : r.reachFirst n B m = 1 - r.extinctionFirst n B m := by
  by_cases h : 0 < n ∧ m < B
  · have hB := (Nat.zero_le m).trans_lt h.2
    have hne : (0 : Fin (B + 1)) ≠ Fin.last B := fun he => hB.ne (congrArg Fin.val he)
    have h0 : r.generator n B 0 0 = 0 := by simp [generator]
    have h1 : r.generator n B (Fin.last B) (Fin.last B) = 0 := by simp [generator]
    simp only [reachFirst, extinctionFirst, dite_eq_left h,
      first_hit_eq_jump (r.isRateMatrix n B) h0 h1 hne,
      first_hit_eq_jump (r.isRateMatrix n B) h1 h0 hne.symm]
    exact (r.jump_scale h.1 hB _).2
  · simp only [reachFirst, extinctionFirst, dite_eq_right h, sub_zero]

private def ratio (x : ℝ) := r.death x / r.birth x

private def weight (n k : ℕ) := ∏ i ∈ range k, r.ratio (((i : ℝ) + 1) / n)

private def total (n m : ℕ) := ∑ k ∈ range m, r.weight n k

private theorem scale_total {B m : ℕ} (n : ℕ) (hm : m ≤ B) :
    scale (r.up n B) (r.down n B) m = r.total n m := by
  refine sum_congr rfl fun k hk => prod_congr rfl fun i hi => ?_
  have h : 0 < i + 1 ∧ i + 1 < B := by
    have := mem_range.mp hk
    have := mem_range.mp hi
    omega
  rw [down, up, ite_eq_left h, ite_eq_left h, div_div_div_cancel_right₀ (r.total_pos n (i + 1)).ne',
    Nat.cast_add, Nat.cast_one, ratio]

private theorem extinction_eq {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (m : ℕ) :
    r.extinctionFirst n B m = 1 - r.total n (min m B) / r.total n B := by
  have hs : 0 < r.total n B := by
    rw [← r.scale_total n (le_refl B)]
    exact scale_pos (r.step_pos hn B) hB le_rfl
  by_cases hm : m < B
  · rw [extinctionFirst, dite_eq_left ⟨hn, hm⟩, min_eq_left hm.le]
    let i : Fin (B + 1) := ⟨m, by omega⟩
    have hne : (0 : Fin (B + 1)) ≠ Fin.last B := fun he => hB.ne (congrArg Fin.val he)
    refine (first_hit_eq_jump (r.isRateMatrix n B) (by simp [generator]) (by simp [generator])
      hne i).trans ?_
    rw [(r.jump_scale hn hB i).1, r.scale_total n i.is_le, r.scale_total n (le_refl B)]
  · rw [min_eq_right (not_lt.mp hm), div_self hs.ne', sub_self]
    simp [extinctionFirst, hm]

/-! ## Potential and logarithmic scale weights -/

/-- The potential at density `x` is the integral from zero to `x` of the logarithm of
the death-to-birth ratio. It is used at nonnegative densities where this integral is
finite. The integrand's value at zero does not affect the integral, even if death at
zero vanishes. The interval integral defaults to zero for a nonintegrable function. -/
def V (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, log (r.death t / r.birth t)

private def g (x : ℝ) := log (r.ratio x)

private theorem ratio_pos {x : ℝ} (hx : 0 < x) : 0 < r.ratio x :=
  div_pos (r.death_pos _ hx) (r.birth_pos _ hx.le)

private theorem g_mono : MonotoneOn r.g (Set.Ioi 0) := by
  intro x hx y hy hxy
  apply log_le_log (r.ratio_pos hx)
  exact (div_le_div_of_nonneg_right (r.death_mono (Set.mem_Ioi.mp hx).le (Set.mem_Ioi.mp hy).le hxy)
    (r.birth_pos x (Set.mem_Ioi.mp hx).le).le).trans
    (div_le_div_of_nonneg_left (r.death_pos _ hy).le (r.birth_pos _ (Set.mem_Ioi.mp hy).le)
      (r.birth_anti (Set.mem_Ioi.mp hx).le (Set.mem_Ioi.mp hy).le hxy))

private theorem integrable_all {η : ℝ} (hη : 0 < η) (hf : IntervalIntegrable r.g volume 0 η)
    (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable r.g volume 0 x := by
  rcases le_total x η with h | h
  · apply hf.mono_set
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hη.le]
    exact Set.Icc_subset_Icc_right h
  · apply hf.trans
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le h]
    exact r.g_mono.mono fun _ hu => hη.trans_le hu.1

private theorem potential_mono (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {κ : ℝ} (hκ : 0 < κ) (hlo : ∀ x, 0 ≤ x → x < κ → r.death x < r.birth x)
    (hhi : ∀ x, κ < x → r.birth x < r.death x) :
    StrictAntiOn r.V (Set.Icc 0 κ) ∧ StrictMonoOn r.V (Set.Ici κ) := by
  have adj (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      r.V a + (∫ t in a..b, r.g t) = r.V b :=
    intervalIntegral.integral_add_adjacent_intervals (hf a ha) ((hf a ha).symm.trans (hf b hb))
  constructor
  · intro a ha b hb hab
    have hneg := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hf a ha.1).symm.trans (hf b hb.1)).neg (fun x hx => by
        have hx0 := ha.1.trans_lt hx.1
        exact neg_pos.mpr (log_neg (r.ratio_pos hx0) ((div_lt_one (r.birth_pos x hx0.le)).mpr
          (hlo x hx0.le (hx.2.trans_le hb.2))))) hab
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
    linarith [adj a b ha.1 hb.1]
  · intro a ha b hb hab
    have ha0 := hκ.le.trans ha
    have hb0 := hκ.le.trans hb
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hf a ha0).symm.trans (hf b hb0)) (fun x hx => by
        have hxκ : κ < x := lt_of_le_of_lt ha hx.1
        exact log_pos ((one_lt_div (r.birth_pos x (hκ.trans hxκ).le)).mpr (hhi x hxκ))) hab
    linarith [adj a b ha0 hb0]

private theorem potential_limit (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {u : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hu : Tendsto u atTop (𝓝 a)) (h0 : ∀ n, 0 ≤ u n) :
    Tendsto (fun n => r.V (u n)) atTop (𝓝 (r.V a)) := by
  have hb : 0 ≤ a + 1 := by linarith
  have hc : ContinuousOn r.V (Set.Icc 0 (a + 1)) := by
    rw [← Set.uIcc_of_le hb]
    exact intervalIntegral.continuousOn_primitive_interval' (hf _ hb) Set.left_mem_uIcc
  apply (hc a ⟨ha, by linarith⟩).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hu, (hu.eventually (gt_mem_nhds
    (show a < a + 1 by linarith))).mono fun n hn => ⟨h0 n, hn.le⟩⟩

-- Start the upper comparison at h, not at zero: the logarithm may be unbounded there.
private theorem mesh (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    let L := ∑ i ∈ range k, r.g (((i : ℝ) + 1) * h)
    r.V (k * h) ≤ L * h ∧ L * h ≤ r.V (h + k * h) - r.V h := by
  intro L
  constructor
  · unfold L
    induction k with
    | zero => simp [V]
    | succ k ih =>
      let a := (k : ℝ) * h
      let b := ((k : ℝ) + 1) * h
      have ha : 0 ≤ a := by unfold a; positivity
      have hb : 0 ≤ b := by unfold b; positivity
      have hab : a ≤ b := by unfold a b; linarith
      have hi := (hf a ha).symm.trans (hf b hb)
      have hm : (∫ t in a..b, r.g t) ≤ (∫ _ in a..b, r.g b) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hab hi intervalIntegrable_const
          fun x hx => r.g_mono (ha.trans_lt hx.1) (ha.trans_lt (hx.1.trans hx.2)) hx.2.le
      have he : r.V a + (∫ t in a..b, r.g t) = r.V b :=
        intervalIntegral.integral_add_adjacent_intervals (hf a ha) hi
      rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = h by unfold a b; ring] at hm
      rw [Nat.cast_succ, sum_range_succ]
      change r.V b ≤ (_ + r.g b) * h
      rw [← he, add_mul _ (r.g b), mul_comm (r.g b)]
      exact add_le_add ih hm
  · have he : r.V h + (∫ t in h..h + k * h, r.g t) = r.V (h + k * h) :=
      intervalIntegral.integral_add_adjacent_intervals (hf h hh.le)
        ((hf h hh.le).symm.trans (hf _ (by positivity)))
    have hm := (sum_mul_le_integral_le_sum_mul_of_monotoneOn (k := k) (x₀ := h) hh
      (f := r.g) (r.g_mono.mono (fun _ hx => hh.trans_le hx.1))).1
    have hl : L = ∑ i ∈ range k, r.g (h + i * h) :=
      sum_congr rfl fun _ _ => congrArg r.g (by ring)
    rw [hl, ← he, add_sub_cancel_left]
    exact hm

private theorem weight_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < r.weight n k :=
  prod_pos fun _ _ => r.ratio_pos (by positivity)

private theorem log_weight {n : ℕ} (hn : 0 < n) (k : ℕ) :
    log (r.weight n k) = ∑ i ∈ range k, r.g (((i : ℝ) + 1) / n) := by
  rw [weight, Real.log_prod (fun i _ => (r.ratio_pos (by positivity)).ne')]
  rfl

private def edge (x : ℝ) (n : ℕ) := ⌊x * n⌋₊ - 1

private theorem edge_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (edge x n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 x) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_nat_floor_mul_atTop x hx).eventually_ge_atTop 1] with n hn
  rw [edge, Nat.cast_sub hn, Nat.cast_one, ← div_eq_mul_inv, sub_div]
  rfl

private theorem boundary_limit (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => log (r.weight n (edge x n)) / edge x n) atTop (𝓝 (r.V x / x)) := by
  have hh : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he := edge_limit hx
  have hp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ + edge x n * (n : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa only [zero_add] using hh.add he
  have hl := r.potential_limit hf hx.le he (fun _ => by positivity)
  have hu := (r.potential_limit hf hx.le hp (fun _ => by positivity)).sub
    (r.potential_limit hf le_rfl hh (fun _ => by positivity))
  rw [show r.V 0 = 0 by simp [V], sub_zero] at hu
  have hlim : Tendsto (fun n : ℕ => log (r.weight n (edge x n)) * (n : ℝ)⁻¹) atTop (𝓝 (r.V x)) := by
    have hm (n : ℕ) (hn : 0 < n) := r.mesh hf (by positivity : 0 < (n : ℝ)⁻¹) (edge x n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [r.log_weight hn]; simpa only [div_eq_mul_inv] using (hm n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [r.log_weight hn]; simpa only [div_eq_mul_inv] using (hm n hn).2
  apply (hlim.div he hx.ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, mul_div_mul_right _ _ (by positivity : (n : ℝ)⁻¹ ≠ 0)]

/-! ## Below the barrier -/

-- Initial averages of a nondecreasing sequence cannot exceed the full average.
private theorem prefix_sum_le {f : ℕ → ℝ} (hf : Monotone f) {j k : ℕ} (h : j ≤ k) :
    (∑ i ∈ range j, f i) * (k : ℝ) ≤ j * ∑ i ∈ range k, f i := by
  induction k, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ k h ih =>
    have h₁ : ∑ i ∈ range j, f i ≤ j * f k := by
      simpa using (sum_le_sum (s := range j) (f := f) (g := fun _ => f k)
        (fun i hi => hf ((mem_range.mp hi).le.trans h)))
    rw [Nat.cast_succ, sum_range_succ]
    linarith

private theorem prefix_bound {n k j : ℕ} (hn : 0 < n) (hk : 0 < k) (hj : j ≤ k) :
    log (r.weight n j) ≤ j * (log (r.weight n k) / k) := by
  have hm : Monotone (fun i : ℕ => r.g (((i : ℝ) + 1) / n)) := by
    intro a b hab
    apply r.g_mono (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    gcongr
  rw [r.log_weight hn, r.log_weight hn, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (k : ℝ))]
  exact prefix_sum_le hm hj

private theorem fixed_weight (k : ℕ) :
    Tendsto (fun n => r.weight n k) atTop (𝓝 (r.ratio 0 ^ k)) := by
  have hc : ContinuousOn r.ratio (Set.Ici 0) :=
    r.death_cont.div r.birth_cont (fun x hx => (r.birth_pos x hx).ne')
  have hlim (i : ℕ) : Tendsto (fun n : ℕ => r.ratio (((i : ℝ) + 1) / n)) atTop
      (𝓝 (r.ratio 0)) := by
    apply (hc 0 (le_refl 0)).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    exact Eventually.of_forall fun _ => Set.mem_Ici.mpr (by positivity)
  simpa only [prod_const, card_range, weight] using tendsto_finsetProd (range k) (fun i _ => hlim i)

private theorem fixed_total (m : ℕ) : Tendsto (fun n => r.total n m) atTop
    (𝓝 (∑ k ∈ range m, r.ratio 0 ^ k)) :=
  tendsto_finsetSum (range m) (fun k _ => r.fixed_weight k)

-- When the endpoint has negative potential, every earlier ratio product is bounded by
-- a common summable geometric sequence, including the terms beyond carrying capacity.
private theorem total_limit (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    (hq : r.ratio 0 < 1) {x : ℝ} (hx : 0 < x) (hv : r.V x < 0) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hb : ∀ n, u n ≤ ⌊x * n⌋₊) :
    Tendsto (fun n => r.total n (u n)) atTop (𝓝 ((1 - r.ratio 0)⁻¹)) := by
  obtain ⟨c, hvc, hc⟩ := exists_between (div_neg_of_neg_of_pos hv hx)
  let F (n j : ℕ) := if j < u n then r.weight n j else 0
  have hpoint (j : ℕ) : Tendsto (fun n => F n j) atTop (𝓝 (r.ratio 0 ^ j)) := by
    apply (r.fixed_weight j).congr'
    filter_upwards [hu.eventually_gt_atTop j] with n hn
    exact (ite_eq_left hn).symm
  have hE : Tendsto (edge x) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_mul_atTop x hx)
  have hbound : ∀ᶠ n in atTop, ∀ j, ‖F n j‖ ≤ exp c ^ j := by
    filter_upwards [eventually_gt_atTop 0, hE.eventually_gt_atTop 0,
      (r.boundary_limit hf hx).eventually (gt_mem_nhds hvc)] with n hn hk hlim j
    by_cases hj : j < u n
    · have hje : j ≤ edge x n := by unfold edge; have := hb n; omega
      unfold F
      rw [ite_eq_left hj, Real.norm_eq_abs, abs_of_pos (r.weight_pos hn j), ← Real.exp_nat_mul,
        ← Real.log_le_iff_le_exp (r.weight_pos hn j)]
      exact (r.prefix_bound hn hk hje).trans (mul_le_mul_of_nonneg_left hlim.le
        (Nat.cast_nonneg _))
    · simp only [F, ite_eq_right hj, norm_zero]; positivity
  have ht := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (exp_pos c).le (exp_lt_one_iff.mpr hc)) hpoint hbound
  have hq0 : 0 ≤ r.ratio 0 := div_nonneg r.death_zero (r.birth_pos 0 le_rfl).le
  rw [tsum_geometric_of_lt_one hq0 hq] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := range (u n)) (fun j hj => by simp [F, mem_range.not.mp hj])]
  exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)

private theorem fixed_start (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    (hq : r.ratio 0 < 1) {x : ℝ} (hx : 0 < x) (hv : r.V x < 0) (m : ℕ) :
    Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ m) atTop (𝓝 (r.ratio 0 ^ m)) := by
  have he := tendsto_nat_floor_mul_atTop x hx
  have ht := r.total_limit hf hq hx hv he (fun _ => le_rfl)
  have h := ((r.fixed_total m).div ht (inv_ne_zero (sub_pos.mpr hq).ne')).const_sub 1
  rw [div_inv_eq_mul, geom_sum_mul_neg, sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, he.eventually_gt_atTop m] with n hn hm
  rw [r.extinction_eq hn ((Nat.zero_le m).trans_lt hm), min_eq_left hm.le]
  rfl

private theorem growing_start (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    (hq : r.ratio 0 < 1) {x : ℝ} (hx : 0 < x) (hv : r.V x < 0)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 0) := by
  have he := tendsto_nat_floor_mul_atTop x hx
  have hmin : Tendsto (fun n => min (m n) ⌊x * n⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [he.eventually_ge_atTop b, hm.eventually_ge_atTop b] with n hn hm'
    exact le_min hm' hn
  have h₁ := r.total_limit hf hq hx hv hmin (fun _ => min_le_right _ _)
  have h₂ := r.total_limit hf hq hx hv he (fun _ => le_rfl)
  have hp := inv_ne_zero (sub_pos.mpr hq).ne'
  have h := (h₁.div h₂ hp).const_sub 1
  rw [div_self hp, sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, he.eventually_gt_atTop 0] with n hn hB
  exact (r.extinction_eq hn hB (m n)).symm

/-! ## Above the barrier -/

-- Each numerator term is exponentially small compared with the last term in the
-- denominator once the log weight has positive average and the indices are separated.
private theorem weight_ratio_bound {n k j : ℕ} (hn : 0 < n) (hk : 0 < k) (hj : j ≤ k)
    {c d : ℝ} (hc : 0 < c) (ha : c ≤ log (r.weight n k) / k)
    (hgap : d ≤ (k : ℝ) - j) : r.weight n j ≤ exp (-c * d) * r.weight n k := by
  have h := r.prefix_bound hn hk hj
  have he : (k : ℝ) * (log (r.weight n k) / k) = log (r.weight n k) :=
    mul_div_cancel₀ _ (by positivity)
  have hjk : (0 : ℝ) ≤ k - (j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  rw [← Real.exp_log (r.weight_pos hn k), ← exp_add,
    ← Real.log_le_iff_le_exp (r.weight_pos hn j)]
  linarith [mul_le_mul_of_nonneg_left hgap hc.le, mul_le_mul_of_nonneg_left ha hjk]

private theorem scale_ratio_bound {n B m : ℕ} (hn : 0 < n) (hB : 1 < B) (hm : m < B)
    {c d : ℝ} (hc : 0 < c) (ha : c ≤ log (r.weight n (B - 1)) / (B - 1 : ℕ))
    (hgap : d ≤ ((B - 1 : ℕ) : ℝ) - m) :
    r.total n m / r.total n B ≤ m * exp (-c * d) := by
  have hlast : r.weight n (B - 1) ≤ r.total n B :=
    single_le_sum (f := r.weight n) (fun i _ => (r.weight_pos hn i).le)
      (mem_range.mpr (by omega))
  have hpos := (r.weight_pos hn _).trans_le hlast
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ ∑ _j ∈ range m, exp (-c * d) * r.weight n (B - 1) := by
      apply sum_le_sum
      intro j hj
      have hjm := mem_range.mp hj
      exact r.weight_ratio_bound hn (by omega) (by omega) hc ha
        (hgap.trans (sub_le_sub_left (Nat.cast_le.mpr hjm.le) _))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hlast (by positivity)

private theorem above_barrier (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {x : ℝ} (hx : 0 < x) (hv : 0 < r.V x) {m : ℕ → ℕ} {ν : ℝ} (hν : ν < x)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) < ν * n) :
    Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 1) := by
  obtain ⟨c, hc, hcv⟩ := exists_between (div_pos hv hx)
  let D := (x - ν) / 2
  have hD : 0 < D := half_pos (sub_pos.mpr hν)
  have hD' : ν + D < x := by unfold D; linarith
  have hu : Tendsto (fun n : ℕ => x * n * exp (-(c * D) * n)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (mul_pos hc hD)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul x
    simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using h
  have he := tendsto_nat_floor_mul_atTop x hx
  have hratio : Tendsto (fun n : ℕ => r.total n (min (m n) ⌊x * n⌋₊) /
      r.total n ⌊x * n⌋₊) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_nonneg (sum_nonneg fun j _ => (r.weight_pos hn j).le)
        (sum_nonneg fun j _ => (r.weight_pos hn j).le)
    · filter_upwards [eventually_gt_atTop 0, he.eventually_gt_atTop 1, hm,
        (edge_limit hx).eventually (lt_mem_nhds hD'),
        (r.boundary_limit hf hx).eventually (lt_mem_nhds hcv)] with n hn hB hmn hd ha
      have hn' : (0 : ℝ) < n := by positivity
      have hbound : (ν + D) * n < (edge x n : ℝ) := by
        rw [← lt_div_iff₀ hn', div_eq_mul_inv]; exact hd
      have hgap : D * n ≤ (edge x n : ℝ) - m n := by linarith
      have hmB : m n < ⌊x * n⌋₊ := by
        have hj : (m n : ℝ) < edge x n := by linarith [mul_pos hD hn']
        have := Nat.cast_lt.mp hj
        unfold edge at this; omega
      rw [min_eq_left hmB.le]
      refine (r.scale_ratio_bound hn hB hmB hc ha.le hgap).trans ?_
      rw [show -c * (D * n) = -(c * D) * n by ring]
      exact mul_le_mul_of_nonneg_right (hmn.le.trans (mul_le_mul_of_nonneg_right hν.le hn'.le))
        (exp_pos _).le
  have h := hratio.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, he.eventually_gt_atTop 0] with n hn hB
  exact (r.extinction_eq hn hB (m n)).symm

/-! ## The three invasion limits -/

private theorem potential_finite {κ : ℝ} (hκ : 0 < κ)
    (hfin : r.death 0 = 0 → IntervalIntegrable r.g volume 0 κ) :
    ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x := by
  apply r.integrable_all hκ
  by_cases hz : r.death 0 = 0
  · exact hfin hz
  have hp := lt_of_le_of_ne r.death_zero (Ne.symm hz)
  have hd (x : ℝ) (hx : 0 ≤ x) : 0 < r.death x := hp.trans_le (r.death_mono (le_refl 0) hx hx)
  have hc : ContinuousOn r.g (Set.Ici 0) :=
    (r.death_cont.div r.birth_cont (fun x hx => (r.birth_pos x hx).ne')).log
      (fun x hx => (div_pos (hd x hx) (r.birth_pos x hx)).ne')
  exact ContinuousOn.intervalIntegrable_of_Icc hκ.le (hc.mono fun _ hx => hx.1)

private theorem barrier (hf : ∀ x, 0 ≤ x → IntervalIntegrable r.g volume 0 x)
    {κ : ℝ} (hκ : 0 < κ) (hhi : ∀ x, κ < x → r.birth x < r.death x)
    (hneg : r.V κ < 0) (hm : StrictMonoOn r.V (Set.Ici κ)) :
    ∃! η, κ < η ∧ r.V η = 0 := by
  let a := κ + 1
  have ha : κ < a := lt_add_one κ
  have ha0 := hκ.trans ha
  have hga : 0 < r.g a := log_pos ((one_lt_div (r.birth_pos _ ha0.le)).mpr (hhi a ha))
  let b := a + |r.V a| / r.g a
  have hab : a ≤ b := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hga.le)
  have hb0 := ha0.le.trans hab
  have hi := (hf a ha0.le).symm.trans (hf b hb0)
  have he : r.V a + (∫ t in a..b, r.g t) = r.V b :=
    intervalIntegral.integral_add_adjacent_intervals (hf a ha0.le) hi
  have hb : 0 ≤ r.V b := by
    have h : (∫ _ in a..b, r.g a) ≤ (∫ t in a..b, r.g t) :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
        (fun _ hx => r.g_mono ha0 (ha0.trans_le hx.1) hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = |r.V a| / r.g a from
      add_sub_cancel_left _ _, div_mul_cancel₀ _ hga.ne'] at h
    linarith [neg_le_abs (r.V a)]
  have hc : ContinuousOn r.V (Set.Icc 0 b) := by
    rw [← Set.uIcc_of_le hb0]
    exact intervalIntegral.continuousOn_primitive_interval' (hf b hb0) Set.left_mem_uIcc
  have hc' := hc.mono (Set.Icc_subset_Icc_left (b := b) hκ.le)
  obtain ⟨η, hη, hη'⟩ := intermediate_value_Icc (ha.le.trans hab) hc'
    (show 0 ∈ Set.Icc (r.V κ) (r.V b) from ⟨hneg.le, hb⟩)
  refine ⟨η, ⟨lt_of_le_of_ne hη.1 ?_, hη'⟩, fun y hy => hm.injOn hy.1.le hη.1
    (hy.2.trans hη'.symm)⟩
  exact fun heq => hneg.ne (heq.symm ▸ hη')

private theorem reach_limit {x z : ℝ} {m : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => r.reachFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 (1 - z)) := by
  simpa only [reach_eq] using h.const_sub 1

/-- **Invasion probability and the potential barrier of the stochastic logistic process.**
Let `r` have continuous nonincreasing positive births and continuous nondecreasing deaths,
nonnegative at zero and positive at positive densities. Suppose per-capita birth exceeds
death on `(0, κ)`, equals it at the positive carrying capacity `κ`, and is less above it.
If death at zero vanishes, require the log ratio to be integrable on `[0, κ]`, so the
potential is finite. The integrand's point value at zero does not affect the integral.

The death rate is below the birth rate at zero. The potential strictly decreases on
`[0, κ]` and strictly increases on `[κ, ∞)`, with a unique zero `η > κ`. At positive
integer scale `n`, stop the chain at `0` or `B = ⌊x n⌋`. For `0 < i < B`, the rates to
`i+1` and `i-1` are `i birth(i/n)` and `i death(i/n)`. Starting at or above `B` counts
as reaching it, including the zero threshold. The limits below are as `n → ∞`.

* For `0 < x < η` and fixed initial population `m ≥ 1`, the probability of extinction
  first tends to `(death(0) / birth(0))^m`, and that of reaching the threshold first
  tends to one minus this value.
* For `0 ≤ x < η` and initial populations tending to infinity, these limits are zero and
  one, respectively.
* For `x > η` and initial populations eventually less than `ν n` for some `ν < x`, the
  limits are one and zero, respectively.

Source: Todd L. Parsons, *Invasion probabilities, hitting times, and some fluctuation theory
for the stochastic logistic process*, arXiv:1704.02168, Propositions 1, 2 and 3 (Section 2).
<https://doi.org/10.48550/arXiv.1704.02168> Published version: Journal of Mathematical Biology
77 (2018) 1193–1231, <https://doi.org/10.1007/s00285-018-1250-x> (not read; unverified). -/
theorem invasion_and_barrier {κ : ℝ} (hκ : 0 < κ)
    (hlo : ∀ x, 0 < x → x < κ → r.death x < r.birth x) (_heq : r.birth κ = r.death κ)
    (hhi : ∀ x, κ < x → r.birth x < r.death x)
    (hfin : r.death 0 = 0 →
      IntervalIntegrable (fun t => log (r.death t / r.birth t)) volume 0 κ) :
    r.death 0 < r.birth 0 ∧ StrictAntiOn r.V (Set.Icc 0 κ) ∧ StrictMonoOn r.V (Set.Ici κ) ∧
    (∃! η, κ < η ∧ r.V η = 0) ∧
    ∀ η, κ < η → r.V η = 0 →
      (∀ x : ℝ, 0 < x → x < η → ∀ m : ℕ, 1 ≤ m →
        Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ m) atTop
          (𝓝 ((r.death 0 / r.birth 0) ^ m)) ∧
        Tendsto (fun n : ℕ => r.reachFirst n ⌊x * n⌋₊ m) atTop
          (𝓝 (1 - (r.death 0 / r.birth 0) ^ m))) ∧
      (∀ x : ℝ, 0 ≤ x → x < η → ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
        Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => r.reachFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 1)) ∧
      (∀ x : ℝ, η < x → ∀ m : ℕ → ℕ, ∀ ν : ℝ, ν < x →
        (∀ᶠ n : ℕ in atTop, (m n : ℝ) < ν * n) →
        Tendsto (fun n : ℕ => r.extinctionFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 1) ∧
        Tendsto (fun n : ℕ => r.reachFirst n ⌊x * n⌋₊ (m n)) atTop (𝓝 0)) := by
  have h0 : r.death 0 < r.birth 0 := by
    have hx := half_pos hκ
    exact (r.death_mono (le_refl 0) hx.le hx.le).trans_lt
      ((hlo _ hx (half_lt_self hκ)).trans_le (r.birth_anti (le_refl 0) hx.le hx.le))
  have hlow (x : ℝ) (hx : 0 ≤ x) (hxκ : x < κ) : r.death x < r.birth x := by
    rcases hx.eq_or_lt with h | h
    · rwa [← h]
    · exact hlo x h hxκ
  have hf := r.potential_finite hκ hfin
  obtain ⟨ha, hm⟩ := r.potential_mono hf hκ hlow hhi
  have hneg (x : ℝ) (hx : 0 < x) (hle : x ≤ κ) : r.V x < 0 := by
    have h := ha (Set.left_mem_Icc.mpr hκ.le) ⟨hx.le, hle⟩ hx
    rwa [show r.V 0 = 0 by simp [V]] at h
  have hq : r.ratio 0 < 1 := (div_lt_one (r.birth_pos 0 le_rfl)).mpr h0
  refine ⟨h0, ha, hm, r.barrier hf hκ hhi (hneg κ hκ le_rfl) hm, ?_⟩
  intro η hη hv
  have hlo' (x : ℝ) (hx : 0 < x) (hxη : x < η) : r.V x < 0 := by
    rcases le_total x κ with h | h
    · exact hneg x hx h
    · exact (hm h hη.le hxη).trans_eq hv
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hxη m _
    have h := r.fixed_start hf hq hx (hlo' x hx hxη) m
    exact ⟨h, r.reach_limit (m := fun _ => m) h⟩
  · intro x hx hxη m hlim
    rcases hx.eq_or_lt with h | h
    · subst x; simp [extinctionFirst, reachFirst]
    have he := r.growing_start hf hq h (hlo' x h hxη) hlim
    exact ⟨he, by simpa only [sub_zero] using r.reach_limit he⟩
  · intro x hx m ν hν hmn
    have hx' := hη.trans hx
    have hp : 0 < r.V x := hv.symm.trans_lt (hm hη.le hx'.le hx)
    have he := r.above_barrier hf (hκ.trans hx') hp hν hmn
    exact ⟨he, by simpa only [sub_self] using r.reach_limit he⟩

/-! ## An upper bound over all times -/

/-- At scale `n > 0` and density bound `x ≥ 0`, the probability that the population from
`m`, divided by `n`, ever strictly exceeds `x`, including at time zero. Stop at zero and
at the first violating integer `B = ⌊x n⌋ + 1`. Start at `min m B`, so an initial
exceedance counts immediately. Stopping does not change whether a nearest-neighbor path
crosses the bound. The formula uses total division, giving density zero at `n = 0`. -/
def everAbove (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  let B := ⌊x * n⌋₊ + 1
  let i : Fin (B + 1) := ⟨min m B, by omega⟩
  (ctmcInputMeasure (r.isRateMatrix n B)).real {ω | ∃ t : ℝ≥0,
    x < ((ctmcPath (r.generator n B) i ω t).val : ℝ) / n}

/-- Exceeding `x` strictly means visiting `⌊x n⌋ + 1`, not merely reaching `⌊x n⌋`.
This also holds if the starting density already exceeds `x`. -/
theorem everAbove_eq_reachFirst {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    r.everAbove n x m = r.reachFirst n (⌊x * n⌋₊ + 1) m := by
  let B := ⌊x * n⌋₊ + 1
  let i : Fin (B + 1) := ⟨min m B, by omega⟩
  have hQ := r.isRateMatrix n B
  have hstate (j : Fin (B + 1)) : x < (j.val : ℝ) / n ↔ j = Fin.last B := by
    rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ)), ← Nat.floor_lt (mul_nonneg hx
      (Nat.cast_nonneg n)), Fin.ext_iff, Fin.val_last]
    unfold B at *
    omega
  have he : r.everAbove n x m = ctmcJumpHitProb hQ {Fin.last B} i := by
    apply le_antisymm
    · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω hw
      obtain ⟨t, ht⟩ := hw
      obtain ⟨j, hj, _⟩ := visit_index i hω t
      exact ⟨j, hj.symm.trans ((hstate _).mp ht)⟩
    · apply (ctmcJumpHitProb_le_real_path hQ {Fin.last B} i).trans
      refine measureReal_mono ?_
      rintro ω ⟨t, _, ht⟩
      exact ⟨t, (hstate _).mpr ht⟩
  rw [he]
  change _ = r.reachFirst n B m
  by_cases hm : m < B
  · have hne : Fin.last B ≠ (0 : Fin (B + 1)) := fun h =>
      (show B ≠ 0 by unfold B; omega) (congrArg Fin.val h)
    have hi : i = ⟨m, by omega⟩ := Fin.ext (min_eq_left hm.le)
    rw [hi, reachFirst, dite_eq_left ⟨hn, hm⟩]
    exact (first_hit_eq_jump hQ (by simp [generator]) (by simp [generator]) hne _).symm
  · have hi : i = Fin.last B := Fin.ext (min_eq_right (not_lt.mp hm))
    rw [hi, ctmcJumpHitProb_of_mem hQ (Set.mem_singleton _)]
    simp [reachFirst, hm]

private theorem reach_succ_le {n : ℕ} (hn : 0 < n) (B m : ℕ) :
    r.reachFirst n (B + 1) m ≤ r.reachFirst n B m := by
  by_cases hm : m < B
  · have hB := (Nat.zero_le m).trans_lt hm
    rw [reach_eq, reach_eq, r.extinction_eq hn (Nat.succ_pos _), r.extinction_eq hn hB,
      sub_sub_cancel, sub_sub_cancel, min_eq_left hm.le, min_eq_left (by omega : m ≤ B + 1)]
    have hp : 0 < r.total n B := sum_pos (fun i _ => r.weight_pos hn i) ⟨0, mem_range.mpr hB⟩
    apply div_le_div_of_nonneg_left (sum_nonneg fun i _ => (r.weight_pos hn i).le) hp
    rw [total, total, sum_range_succ]
    exact le_add_of_nonneg_right (r.weight_pos hn B).le
  · have he : r.reachFirst n B m = 1 := by simp [reachFirst, hm]
    rw [he, reachFirst]
    split
    · exact measureReal_le_one
    · exact le_rfl

/-- **Stochastic bound over all times.** Under the hypotheses of `invasion_and_barrier`,
the probability of ever exceeding density `η + ε` tends to zero for every `ε > 0` if and
only if the initial densities have limit superior at most `η`, expressed by the eventual
bounds below. This includes time zero.

The final clause of item 3 does not follow from the hypothesis for a single target `x`:
with `η = 2`, `x = 4`, `ν = 7/2` and `mₙ = 3n`, the initial density exceeds `η + 1/2`.
The eventual bounds are the added hypothesis for this clause alone. This correction is
derived here. The source credited at `invasion_and_barrier` was not read. -/
theorem tendsto_everAbove_iff {κ η : ℝ} (hκ : 0 < κ)
    (hlo : ∀ x, 0 < x → x < κ → r.death x < r.birth x) (heq : r.birth κ = r.death κ)
    (hhi : ∀ x, κ < x → r.birth x < r.death x)
    (hfin : r.death 0 = 0 →
      IntervalIntegrable (fun t => log (r.death t / r.birth t)) volume 0 κ)
    (hη : κ < η) (hv : r.V η = 0) (m : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => r.everAbove n (η + ε) (m n)) atTop (𝓝 0)) ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (m n : ℝ) / n ≤ η + δ := by
  have hη' := hκ.trans hη
  constructor
  · intro h δ hδ
    filter_upwards [(h δ hδ).eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℕ)] with n hp hn
    by_contra! hstart
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < n), ← Nat.floor_lt (by positivity :
      0 ≤ (η + δ) * n)] at hstart
    have hm := not_lt.mpr (Nat.succ_le_of_lt hstart)
    rw [r.everAbove_eq_reachFirst hn (by positivity), reachFirst,
      dite_eq_right (fun h => hm h.2)] at hp
    exact lt_irrefl _ hp
  · intro h ε hε
    have hstart : ∀ᶠ n : ℕ in atTop, (m n : ℝ) < (η + ε / 2) * n := by
      filter_upwards [h (ε / 4) (by positivity), eventually_gt_atTop (0 : ℕ)] with n hm hn
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp (hm.trans_lt (by linarith))
    have hlim := ((r.invasion_and_barrier hκ hlo heq hhi hfin).2.2.2.2 η hη hv).2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlim (η + ε) (by linarith) m (η + ε / 2) (by linarith) hstart).2
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [r.everAbove_eq_reachFirst hn (by positivity)]
    exact r.reach_succ_le hn _ _

end Rates
end StochasticLogistic
