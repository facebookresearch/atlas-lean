/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PhyCConvergenceTest

/-!
# Tests for the PhyC branch-length null

Fixtures: three branches `ℓex = (1, 2, 3)` of tree length `6` with the resistant set
`Rex = {0, 2}` of length `4`, so the resistant fraction is `2/3`; signed lengths
`ℓsigned = (1, -2, 3)` of total `2`; two branches `ℓtwo = (1, 3)` of masses `1/4` and `3/4`; two
branches `ℓeq = (1, 1)` of equal mass `1/2`; and a three-point sample space `CoarseSpace` whose
only measurable sets are the preimages of `fun ω => decide (ω = 0)`.

The value tests evaluate the definitions with base lemmas only, never with a theorem of the tested
module: tree and branch-set lengths (signed lengths too), the resistant fraction (empty, full,
signed (above `1` and below `0`) and zero-length trees), hit counts of a branch set and of its
complement (with no events too), the p-value with `n = 3` trials at `x = 0`, `2` and `4`, the branch
law at each branch (and on a tree of total length `0`), and the null measure of one placement. The
placements `fun i a => a i` under `nullMeasure ℓtwo 2` satisfy the null, shown from base lemmas,
which witnesses that the null is satisfiable. Four placements fail it: coordinates of the uniform
product law against `ℓtwo` (wrong law), two copies of one uniform draw (dependent), one uniform draw
against zero lengths (the probabilities are not `ℓ b / 0 = 0`), and a placement of one event on
`true` at the point `1` of `CoarseSpace`, which is not measurable. The last section applies every
theorem of the module to the fixtures, among them the law, mass function, tail, source event and
validity of the p-value under `nullMeasure ℓex n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.MultipleTesting

namespace DomainsTest.Biology.Phylogenetics.PhyCConvergenceTest

open Domains.Biology.Phylogenetics.PhyCConvergenceTest

/-! ### Lengths, fractions, hit counts and p-values -/

/-- Three branches of lengths `1`, `2` and `3`. -/
noncomputable def ℓex : Fin 3 → ℝ := ![1, 2, 3]

/-- Three branches of signed lengths `1`, `-2` and `3`. -/
noncomputable def ℓsigned : Fin 3 → ℝ := ![1, -2, 3]

/-- The resistant branches `0` and `2`. -/
def Rex : Finset (Fin 3) := {0, 2}

/-- The tree `ℓex` has length `1 + 2 + 3 = 6`. -/
theorem totalLength_ex : totalLength ℓex = 6 := by
  norm_num [totalLength, Fin.sum_univ_three, ℓex]

/-- The signed lengths `ℓsigned` sum to `1 - 2 + 3 = 2`. -/
theorem totalLength_signed : totalLength ℓsigned = 2 := by
  norm_num [totalLength, Fin.sum_univ_three, ℓsigned]

/-- The resistant branches `0` and `2` of `ℓex` have length `1 + 3 = 4`. -/
theorem branchSetLength_ex : branchSetLength ℓex Rex = 4 := by
  rw [branchSetLength, Rex, sum_pair (by decide)]
  norm_num [ℓex]

/-- The sensitive branch `1` of `ℓex` has length `2`. -/
theorem branchSetLength_compl_ex : branchSetLength ℓex Rexᶜ = 2 := by
  rw [branchSetLength, show Rexᶜ = {1} by decide, sum_singleton]
  norm_num [ℓex]

/-- The resistant fraction of `ℓex` is `4 / 6 = 2/3`. -/
theorem resistantFraction_ex : resistantFraction ℓex Rex = 2 / 3 := by
  rw [resistantFraction, branchSetLength_ex, totalLength_ex]
  norm_num

/-- The sensitive fraction of `ℓex` is `2 / 6 = 1/3`. -/
theorem resistantFraction_compl_ex : resistantFraction ℓex Rexᶜ = 1 / 3 := by
  rw [resistantFraction, branchSetLength_compl_ex, totalLength_ex]
  norm_num

/-- With signed lengths the quotient is not clamped: `(1 + 3) / 2 = 2`. -/
theorem resistantFraction_signed : resistantFraction ℓsigned Rex = 2 := by
  rw [resistantFraction, totalLength_signed, branchSetLength, Rex, sum_pair (by decide)]
  norm_num [ℓsigned]

/-- A branch set of negative length: `-2 / 2 = -1`, again not clamped. -/
theorem resistantFraction_signed_neg : resistantFraction ℓsigned {1} = -1 := by
  rw [resistantFraction, totalLength_signed, branchSetLength, sum_singleton]
  norm_num [ℓsigned]

/-- No resistant branch: the fraction is `0`. -/
theorem resistantFraction_empty : resistantFraction ℓex ∅ = 0 := by
  simp [resistantFraction, branchSetLength]

/-- Every branch resistant: the fraction is `1`. -/
theorem resistantFraction_univ : resistantFraction ℓex univ = 1 := by
  rw [resistantFraction, branchSetLength, ← totalLength, totalLength_ex]
  norm_num

/-- A tree of length `0` has resistant fraction `0`, by the convention `x / 0 = 0`. -/
theorem resistantFraction_zero_length :
    resistantFraction (fun _ : Fin 3 => (0 : ℝ)) Rex = 0 := by
  simp [resistantFraction, totalLength]

/-- Of the events placed on branches `0, 1, 2, 2`, three hit `Rex = {0, 2}`. -/
theorem hitCount_ex : hitCount Rex ![0, 1, 2, 2] = 3 := by
  decide

/-- Of the events placed on branches `0, 1, 2, 2`, one hits the sensitive branch `1`. -/
theorem hitCount_compl_ex : hitCount Rexᶜ ![0, 1, 2, 2] = 1 := by
  decide

/-- With no events there is no hit. -/
theorem hitCount_nil : hitCount Rex (![] : Fin 0 → Fin 3) = 0 := by
  decide

/-- The p-value of `2` resistant events among `3` at fraction `2/3`:
`3 (2/3)^2 (1/3) + (2/3)^3 = 20/27`. -/
theorem phycPValue_ex : phycPValue ℓex Rex 3 2 = 20 / 27 := by
  rw [phycPValue, resistantFraction_ex, binomTail, show Icc 2 3 = {2, 3} by decide,
    sum_pair (by decide)]
  norm_num [Nat.choose]

/-- The p-value of `0` resistant events is the whole binomial mass, `1`. -/
theorem phycPValue_zero_ex : phycPValue ℓex Rex 3 0 = 1 := by
  rw [phycPValue, resistantFraction_ex, binomTail, show Icc 0 3 = {0, 1, 2, 3} by decide]
  simp [sum_insert, Nat.choose]
  norm_num

/-- More resistant events than events: the p-value is the empty sum `0`. -/
theorem phycPValue_gt_ex : phycPValue ℓex Rex 3 4 = 0 := by
  rw [phycPValue, binomTail, show Icc 4 3 = ∅ by decide, sum_empty]

/-! ### The branch law, the null measure and the null -/

/-- Two branches of lengths `1` and `3`. -/
noncomputable def ℓtwo : Fin 2 → ℝ := ![1, 3]

/-- Two branches of equal length `1`. -/
noncomputable def ℓeq : Fin 2 → ℝ := ![1, 1]

/-- The tree `ℓtwo` has length `4`. -/
theorem totalLength_two : totalLength ℓtwo = 4 := by
  norm_num [totalLength, Fin.sum_univ_two, ℓtwo]

/-- The tree `ℓeq` has length `2`. -/
theorem totalLength_eq : totalLength ℓeq = 2 := by
  norm_num [totalLength, Fin.sum_univ_two, ℓeq]

/-- The branch law of `ℓtwo` has mass `ℓtwo b / 4` at each branch `b`. -/
theorem branchLaw_two_apply (b : Fin 2) : branchLaw ℓtwo {b} = ENNReal.ofReal (ℓtwo b / 4) := by
  classical
  fin_cases b <;> simp [branchLaw, totalLength_two]

/-- The branch law of `ℓeq` has mass `1/2` at each branch. -/
theorem branchLaw_eq_apply (b : Fin 2) : branchLaw ℓeq {b} = ENNReal.ofReal (1 / 2) := by
  classical
  simp only [branchLaw, totalLength_eq]
  fin_cases b <;> simp [ℓeq]

/-- A tree of total length `0` (lengths `1` and `-1`) gives branch `0` mass `0`, by the convention
`x / 0 = 0`. -/
theorem branchLaw_zero_total : branchLaw (![1, -1] : Fin 2 → ℝ) {0} = 0 := by
  classical
  simp [branchLaw, totalLength, Fin.sum_univ_two]

/-- The branch law of `ℓtwo` has total mass `1/4 + 3/4 = 1`. -/
instance isProbabilityMeasure_branchLaw_two : IsProbabilityMeasure (branchLaw ℓtwo) := by
  constructor
  simp only [branchLaw, totalLength_two, Fin.sum_univ_two, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num [ℓtwo]) (by norm_num [ℓtwo])]
  norm_num [ℓtwo]

/-- The branch law of `ℓeq` has total mass `1/2 + 1/2 = 1`. -/
instance isProbabilityMeasure_branchLaw_eq : IsProbabilityMeasure (branchLaw ℓeq) := by
  constructor
  simp only [branchLaw, totalLength_eq, Fin.sum_univ_two, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num [ℓeq]) (by norm_num [ℓeq])]
  norm_num [ℓeq]

/-- The null measure of two events gives the placement `(0, 1)` mass `(1/4) (3/4)`. -/
theorem nullMeasure_two_point :
    nullMeasure ℓtwo 2 {![0, 1]} = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (3 / 4) := by
  rw [nullMeasure, Measure.pi_singleton, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, branchLaw_two_apply]
  norm_num [ℓtwo]

/-- **Non-vacuity.** The coordinates of `nullMeasure ℓtwo 2` satisfy the null for `ℓtwo`, shown
from base lemmas. -/
theorem isBranchLengthNull_two :
    IsBranchLengthNull ℓtwo (nullMeasure ℓtwo 2) (fun i a => a i) := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i b => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · have hmp : (Measure.pi fun _ : Fin 2 => branchLaw ℓtwo)
        ((fun a : Fin 2 → Fin 2 => a i) ⁻¹' {b}) = branchLaw ℓtwo {b} :=
      (measurePreserving_eval (fun _ : Fin 2 => branchLaw ℓtwo) i).measure_preimage
        (measurableSet_singleton b).nullMeasurableSet
    have hb : 0 ≤ ℓtwo b := by fin_cases b <;> norm_num [ℓtwo]
    rw [measureReal_def, nullMeasure, hmp, branchLaw_two_apply, totalLength_two,
      ENNReal.toReal_ofReal (by positivity)]

/-- The coordinate of the uniform law on two branches fails the null for `ℓtwo`: it lands on
branch `0` with probability `1/2`, not `1/4`. -/
theorem not_isBranchLengthNull_wrong_law :
    ¬ IsBranchLengthNull ℓtwo (nullMeasure ℓeq 1) (fun i a => a i) := by
  intro h
  have h0 := h.measureReal_preimage_singleton 0 0
  have hmp : (Measure.pi fun _ : Fin 1 => branchLaw ℓeq)
      ((fun a : Fin 1 → Fin 2 => a 0) ⁻¹' {0}) = branchLaw ℓeq {0} :=
    (measurePreserving_eval (fun _ : Fin 1 => branchLaw ℓeq) 0).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet
  rw [measureReal_def, nullMeasure, hmp, branchLaw_eq_apply, ENNReal.toReal_ofReal (by norm_num),
    totalLength_two] at h0
  norm_num [ℓtwo] at h0

/-- Two copies of one uniform draw have the right marginals for `ℓeq` but are dependent: both land
on branch `0` with probability `1/2`, not `1/4`. -/
theorem not_isBranchLengthNull_dependent :
    ¬ IsBranchLengthNull ℓeq (branchLaw ℓeq) (fun (_ : Fin 2) (ω : Fin 2) => ω) := by
  intro h
  have hi := h.indep.measure_inter_preimage_eq_mul univ (sets := fun _ => ({0} : Set (Fin 2)))
    fun _ _ => measurableSet_singleton 0
  simp only [mem_univ, Fin.isValue, Set.preimage_id', Set.iInter_const, branchLaw_eq_apply,
    one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat, prod_const,
    card_univ, Fintype.card_fin] at hi
  have h2 := congrArg ENNReal.toReal hi
  norm_num at h2

/-- A uniform draw fails the null for branch lengths `0`: it lands on branch `0` with probability
`1/2`, not `0 / 0 = 0`. -/
theorem not_isBranchLengthNull_zero_lengths :
    ¬ IsBranchLengthNull (fun _ : Fin 2 => (0 : ℝ)) (branchLaw ℓeq)
      (fun (_ : Fin 1) (ω : Fin 2) => ω) := by
  intro h
  have h0 := h.measureReal_preimage_singleton 0 0
  rw [Set.preimage_id', measureReal_def, branchLaw_eq_apply, ENNReal.toReal_ofReal (by norm_num)]
    at h0
  norm_num at h0

/-- A three-point sample space whose only measurable sets are the preimages of
`fun ω => decide (ω = 0)`: `∅`, `{0}`, `{1, 2}` and the whole space. -/
def CoarseSpace : Type := Fin 3

instance : MeasurableSpace CoarseSpace :=
  MeasurableSpace.comap (fun ω : Fin 3 => decide (ω = 0)) ⊤

/-- The points `0`, `1` and `2` of `CoarseSpace`. -/
def coarsePoint (k : Fin 3) : CoarseSpace := k

/-- Branch lengths `0` for the branch `true` and `1` for the branch `false`. -/
noncomputable def ℓbool : Bool → ℝ := fun b => if b then 0 else 1

/-- One event placed on the branch `true` exactly at the point `1` of `CoarseSpace`. -/
def coarsePlacement : Fin 1 → CoarseSpace → Bool := fun _ (ω : Fin 3) => decide (ω = 1)

/-- The placement `coarsePlacement` is not measurable (`{1}` is not a measurable set of
`CoarseSpace`), so it fails the null for `ℓbool` under the point mass at `0`. -/
theorem not_isBranchLengthNull_coarse :
    ¬ IsBranchLengthNull (Ω := CoarseSpace) ℓbool (Measure.dirac (coarsePoint 0))
      coarsePlacement := by
  intro h
  obtain ⟨t, -, ht⟩ := h.measurable 0 (measurableSet_singleton true)
  have e1 : decide ((1 : Fin 3) = 0) ∈ t ↔
      coarsePlacement 0 (coarsePoint 1) ∈ ({true} : Set Bool) :=
    Set.ext_iff.mp ht (coarsePoint 1)
  have e2 : decide ((2 : Fin 3) = 0) ∈ t ↔
      coarsePlacement 0 (coarsePoint 2) ∈ ({true} : Set Bool) :=
    Set.ext_iff.mp ht (coarsePoint 2)
  simp only [Fin.isValue, one_ne_zero, decide_false, coarsePlacement, coarsePoint, decide_true,
    Set.mem_singleton_iff, iff_true, Fin.reduceEq, Bool.false_eq_true, iff_false] at e1 e2
  exact e2 e1

/-! ### The module's theorems at the fixtures -/

/-- The lengths `ℓex` are nonnegative. -/
theorem ℓex_nonneg (b : Fin 3) : 0 ≤ ℓex b := by
  fin_cases b <;> norm_num [ℓex]

/-- The coordinates of `nullMeasure ℓex n` satisfy the null for `ℓex`
(`isBranchLengthNull_nullMeasure`, with `totalLength_pos`). -/
theorem isBranchLengthNull_ex (n : ℕ) :
    IsBranchLengthNull ℓex (nullMeasure ℓex n) (fun i a => a i) :=
  isBranchLengthNull_nullMeasure ℓex_nonneg
    (totalLength_pos fun b => by fin_cases b <;> norm_num [ℓex]) n

/-- `branchLaw_singleton` at `ℓtwo` agrees with the direct evaluation. -/
example (b : Fin 2) : branchLaw ℓtwo {b} = ENNReal.ofReal (ℓtwo b / 4) := by
  rw [branchLaw_singleton, totalLength_two]

/-- `isProbabilityMeasure_branchLaw` at `ℓex`. -/
example : IsProbabilityMeasure (branchLaw ℓex) :=
  isProbabilityMeasure_branchLaw ℓex_nonneg (by rw [totalLength_ex]; norm_num)

/-- `resistantFraction_mem_unitInterval` at `ℓex`: `2/3 ∈ [0, 1]`. -/
example : resistantFraction ℓex Rex ∈ unitInterval :=
  resistantFraction_mem_unitInterval ℓex_nonneg Rex

/-- `hitCount_add_hitCount_compl` at the placement `0, 1, 2, 2`: `3 + 1 = 4`. -/
example : hitCount Rex ![0, 1, 2, 2] + hitCount Rexᶜ ![0, 1, 2, 2] = 4 :=
  hitCount_add_hitCount_compl Rex _

/-- One event lands on a resistant branch of `ℓex` with probability `4 / 6 = 2/3`
(`IsBranchLengthNull.measureReal_preimage`). -/
example : (nullMeasure ℓex 1).real ((fun a : Fin 1 → Fin 3 => a 0) ⁻¹' Rex) = 2 / 3 := by
  rw [(isBranchLengthNull_ex 1).measureReal_preimage 0 Rex, branchSetLength_ex, totalLength_ex]
  norm_num

/-- The events of landing on a resistant branch are independent
(`IsBranchLengthNull.iIndepSet_preimage`). -/
example : iIndepSet (fun i : Fin 3 => (fun a : Fin 3 → Fin 3 => a i) ⁻¹' Rex)
    (nullMeasure ℓex 3) :=
  (isBranchLengthNull_ex 3).iIndepSet_preimage Rex

/-- Exactly one of two events lands on a resistant branch with probability
`2 (2/3) (1/3) = 4/9` (`IsBranchLengthNull.measureReal_hitCount_eq`). -/
example : (nullMeasure ℓex 2).real {a | hitCount Rex a = 1} = 4 / 9 := by
  have h := (isBranchLengthNull_ex 2).measureReal_hitCount_eq Rex 1
  rw [resistantFraction_ex] at h
  norm_num at h
  exact h

/-- The number of resistant events among three has the law `binomial 3 (2/3)`
(`IsBranchLengthNull.hasLaw_hitCount`). -/
example : HasLaw (fun a : Fin 3 → Fin 3 => hitCount Rex a)
    (binomial 3 ⟨resistantFraction ℓex Rex, resistantFraction_mem_unitInterval ℓex_nonneg Rex⟩)
    (nullMeasure ℓex 3) :=
  (isBranchLengthNull_ex 3).hasLaw_hitCount ℓex_nonneg Rex

/-- At least two of three events land on resistant branches with probability `20/27`
(`IsBranchLengthNull.measureReal_le_hitCount`). -/
example : (nullMeasure ℓex 3).real {a | 2 ≤ hitCount Rex a} = 20 / 27 := by
  rw [← phycPValue_ex]
  exact (isBranchLengthNull_ex 3).measureReal_le_hitCount Rex 2

/-- The source's event with `x = 2`, `y = 1`: at least two resistant and at most one sensitive
event among three, again of probability `20/27`
(`IsBranchLengthNull.measureReal_le_hitCount_and_hitCount_compl_le`). -/
example : (nullMeasure ℓex 3).real {a | 2 ≤ hitCount Rex a ∧ hitCount Rexᶜ a ≤ 1} = 20 / 27 := by
  rw [← phycPValue_ex]
  exact (isBranchLengthNull_ex 3).measureReal_le_hitCount_and_hitCount_compl_le Rex rfl

/-- The p-value at the observed count is valid under `nullMeasure ℓex 3`
(`IsBranchLengthNull.isValidPValue_phycPValue`). -/
example : IsValidPValue (nullMeasure ℓex 3) (fun a => phycPValue ℓex Rex 3 (hitCount Rex a)) :=
  (isBranchLengthNull_ex 3).isValidPValue_phycPValue ℓex_nonneg Rex

end DomainsTest.Biology.Phylogenetics.PhyCConvergenceTest
