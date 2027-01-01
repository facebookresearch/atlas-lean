/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LOVOStructuralAlignment
public import MathlibExt.Analysis.Calculus.ReciprocalNormSqHessian
public import MathlibExt.Analysis.Optimization.QuadraticBacktracking
public import MathlibExt.Analysis.Optimization.ShiftedNewton
public import MathlibExt.Geometry.Euclidean.ProperMotionParameters
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One safeguarded Newton step for the actual STRUCTAL score

The smooth six-parameter proper displacement gives twice differentiable branches of the
negated score. The true Hessian contains the second derivative of the moving atom. A chosen
active correspondence determines the Newton shift, but acceptance tests the lower envelope
rather than requiring decrease of that fixed correspondence. This formalizes one step of
Martínez–Andreani–Martínez, BMC Bioinformatics 8 (2007), 306, Methods, Algorithm A1 and
Theorem 1, doi:10.1186/1471-2105-8-306. No claim about convergence of successive poses or
minimizers of an indefinite quadratic is made.
-/

public section

open scoped RealInnerProductSpace

namespace Domains.Biology.ComputationalBiology.StructalNewton

open Cslib.Algorithms.Lean
open ProteinStructuralAlignment LOVOStructuralAlignment
open MathlibExt.Geometry.Euclidean.ProperMotion
open MathlibExt.Analysis.Calculus
open MathlibExt.Analysis.Optimization.LowOrderValue
open MathlibExt.Analysis.Optimization.ShiftedNewton
open MathlibExt.Analysis.Optimization.QuadraticBacktracking

/-- The negated STRUCTAL branch on the proper-displacement parameters of the current pose. -/
noncomputable abbrev branch (a b : List Position) (p : Pose) :
    Correspondence a.length b.length → Parameters → ℝ := negStructalScore a b (displacement p)

/-- The target minus the atom after the actual proper displacement. -/
@[expose] noncomputable def residual
    (p : Pose) (target moving : Position) (x : Parameters) : Position :=
  target - displacement p x moving

/-- The strictly positive denominator of the actual STRUCTAL pair score. -/
@[expose] noncomputable def pairDenominator
    (p : Pose) (target moving : Position) (x : Parameters) : ℝ :=
  1 + ‖residual p target moving x‖ ^ 2 / (2.24 : ℝ) ^ 2

/-- The negated score of one actual aligned pair. -/
@[expose] noncomputable def negPair (p : Pose) (target moving : Position) (x : Parameters) : ℝ :=
  -pairScore (dist target (displacement p x moving))

private theorem contDiff_residual (p : Pose) (target moving : Position) {n : WithTop ℕ∞} :
    ContDiff ℝ n (residual p target moving) := contDiff_const.sub (contDiff_displacement p moving)

private theorem denominator_ne_zero (p : Pose) (target moving : Position) (x : Parameters) :
    pairDenominator p target moving x ≠ 0 := by
  unfold pairDenominator
  positivity

private theorem contDiff_pairDenominator (p : Pose) (target moving : Position) {n : WithTop ℕ∞} :
    ContDiff ℝ n (pairDenominator p target moving) :=
  contDiff_const.add (((contDiff_residual p target moving).norm_sq ℝ).div_const _)

/-- The negative pair score is exactly `−20 / s` with the squared-distance denominator, also
when the two atoms coincide. -/
theorem negPair_eq (p : Pose) (target moving : Position) :
    negPair p target moving = fun y => -20 / pairDenominator p target moving y := by
  funext y
  simp [negPair, pairScore, pairDenominator, residual, dist_eq_norm, div_pow, neg_div]

/-- The actual first differential of a pair contribution is `20 Ds[v] / s²`. -/
theorem fderiv_negPair (p : Pose) (target moving : Position) (x v : Parameters) :
    fderiv ℝ (negPair p target moving) x v =
      20 * fderiv ℝ (pairDenominator p target moving) x v /
        (pairDenominator p target moving x) ^ 2 := by
  rw [negPair_eq, fderiv_const_div_apply
    ((contDiff_pairDenominator (n := 1) p target moving).differentiable_one x)
    (denominator_ne_zero p target moving x)]
  ring

/-- For the actual residual `r`, `Ds[v] = 2 ⟪r, Dr[v]⟫ / 2.24²`. -/
theorem fderiv_pairDenominator (p : Pose) (target moving : Position) (x v : Parameters) :
    fderiv ℝ (pairDenominator p target moving) x v =
      2 * ⟪residual p target moving x, fderiv ℝ (residual p target moving) x v⟫ / (2.24 : ℝ) ^ 2 :=
  fderiv_one_add_normSq_div ((contDiff_residual (n := 1) p target moving).differentiable_one x) _ v

/-- The second derivative of the denominator includes `⟪r, D²r[u,v]⟫`. Here `r` is the
actual nonlinear rigid-motion residual, not its affine approximation. -/
theorem secondDifferential_pairDenominator (p : Pose) (target moving : Position)
    (x u v : Parameters) :
    let r := residual p target moving
    secondDifferential (pairDenominator p target moving) x u v =
      2 * (⟪fderiv ℝ r x u, fderiv ℝ r x v⟫ + ⟪r x, secondDifferential r x u v⟫) / (2.24 : ℝ) ^ 2 :=
  secondDifferential_one_add_normSq_div (contDiff_residual p target moving) _ x u v

/-- The true Hessian of the actual aligned-pair contribution: `20 D²s / s² − 40 Ds ⊗ Ds / s³`.
`secondDifferential_pairDenominator` expands the term containing the second motion derivative. -/
theorem secondDifferential_negPair (p : Pose) (target moving : Position) (x u v : Parameters) :
    let s := pairDenominator p target moving
    secondDifferential (negPair p target moving) x u v =
      20 / (s x) ^ 2 * secondDifferential s x u v -
        40 / (s x) ^ 3 * fderiv ℝ s x u * fderiv ℝ s x v := by
  rw [negPair_eq]
  convert secondDifferential_neg_div (contDiff_pairDenominator p target moving)
    (denominator_ne_zero p target moving) 20 x u v using 1; norm_num

/-- The negated contribution of a column of the current alignment. Gap columns contribute
zero here; the fixed gap-run penalty is accounted for separately. -/
@[expose] noncomputable def negColumn (a b : List Position) (p : Pose)
    (c : Option ℕ × Option ℕ) (x : Parameters) : ℝ := -matchScore a b (displacement p x) c

private theorem contDiff_negPair (p : Pose) (target moving : Position) {n : WithTop ℕ∞} :
    ContDiff ℝ n (negPair p target moving) := by
  rw [negPair_eq]
  exact contDiff_const.div (contDiff_pairDenominator p target moving)
    (denominator_ne_zero p target moving)

private theorem contDiff_negColumn (a b : List Position) (p : Pose)
    (c : Option ℕ × Option ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (negColumn a b p c) := by
  have hc : ContDiff ℝ n (fun _ : Parameters => -(0 : ℝ)) := contDiff_const
  rcases c with ⟨_ | i, _ | j⟩
  · exact hc
  · exact hc
  · exact hc
  · change ContDiff ℝ n (fun x : Parameters => -(match a[i]?, b[j]? with
        | some target, some moving => pairScore (dist target (displacement p x moving))
        | _, _ => 0))
    rcases a[i]? with _ | target <;> rcases b[j]? with _ | moving
    · exact hc
    · exact hc
    · exact hc
    · exact contDiff_negPair p target moving

private theorem branch_eq_columns (a b : List Position) (p : Pose)
    (A : Correspondence a.length b.length) :
    branch a b p A = fun x => (A.1.map (fun c => negColumn a b p c x)).sum + 10 * gapCount A.1 := by
  funext x
  change -((A.1.map (matchScore a b (displacement p x))).sum - 10 * gapCount A.1) = _
  have he (L : Alignment ℕ) : -(L.map (matchScore a b (displacement p x))).sum =
      (L.map (fun c => negColumn a b p c x)).sum := by
    induction L with
    | nil => simp
    | cons c L ih => simp only [List.map_cons, List.sum_cons, neg_add, ih, negColumn]
  rw [neg_sub, ← he A.1]
  ring

private theorem fderiv_listSumMap {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ι → Parameters → V) (hf : ∀ c, Differentiable ℝ (f c)) (L : List ι) (x : Parameters) :
    fderiv ℝ (fun y => (L.map (fun c => f c y)).sum) x =
      (L.map (fun c => fderiv ℝ (f c) x)).sum := by
  have hsum : ∀ K : List ι, Differentiable ℝ (fun y => (K.map (fun c => f c y)).sum) := by
    intro K
    induction K with
    | nil => exact differentiable_const 0
    | cons c K ih => exact (hf c).add ih
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [fderiv_fun_add (hf c x) (hsum L x), ih]

private theorem listSumMap_apply {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ι → Parameters →L[ℝ] V) (L : List ι) (v : Parameters) :
    (L.map f).sum v = (L.map (fun c => f c v)).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]

/-- Each actual branch is smooth in the proper parameters. -/
theorem contDiff_branch (a b : List Position) (p : Pose) (A : Correspondence a.length b.length)
    {n : WithTop ℕ∞} : ContDiff ℝ n (branch a b p A) :=
  (contDiff_dpScores a b (fun q => contDiff_displacement p q) A).neg

private theorem fderiv_branch (a b : List Position) (p : Pose)
    (A : Correspondence a.length b.length) (x : Parameters) :
    fderiv ℝ (branch a b p A) x = (A.1.map (fun c => fderiv ℝ (negColumn a b p c) x)).sum := by
  rw [branch_eq_columns, fderiv_add_const]
  exact fderiv_listSumMap (negColumn a b p)
    (fun c => (contDiff_negColumn (n := 1) a b p c).differentiable_one) A.1 x

/-- The actual score gradient pairs with a direction as the sum of the differentiated
column contributions. The fixed gap-run penalty differentiates to zero. -/
theorem inner_gradient_branch (a b : List Position) (p : Pose)
    (A : Correspondence a.length b.length) (x v : Parameters) :
    ⟪gradient (branch a b p A) x, v⟫ =
      (A.1.map (fun c => fderiv ℝ (negColumn a b p c) x v)).sum := by
  rw [inner_gradient_left, fderiv_branch, listSumMap_apply]

/-- The Hessian operator, obtained from the second Fréchet derivative by real Riesz duality. -/
noncomputable def branchHessian (a b : List Position) (p : Pose)
    (A : Correspondence a.length b.length) (x : Parameters) : Parameters →L[ℝ] Parameters :=
  InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ (branch a b p A)) x)

/-- The Hessian actually used for the solve is the sum of the second differentials of the
column scores, with no gap curvature. -/
theorem inner_branchHessian (a b : List Position) (p : Pose)
    (A : Correspondence a.length b.length) (x u v : Parameters) :
    ⟪branchHessian a b p A x u, v⟫ =
      (A.1.map (fun c => secondDifferential (negColumn a b p c) x u v)).sum := by
  rw [branchHessian, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rw [show fderiv ℝ (branch a b p A) = (fun y =>
    (A.1.map (fun c => fderiv ℝ (negColumn a b p c) y)).sum) from funext (fderiv_branch a b p A)]
  rw [fderiv_listSumMap (fun c => fderiv ℝ (negColumn a b p c))
    (fun c => differentiable_fderiv_of_contDiff_two (contDiff_negColumn a b p c)), listSumMap_apply]
  exact listSumMap_apply _ _ _

/-- Valid angle, length and sufficient-decrease parameters from Algorithm A1. -/
structure Safeguards where
  /-- The angle threshold. -/
  θ : ℝ
  /-- The minimum relative direction length. -/
  β : ℝ
  /-- The sufficient-decrease coefficient. -/
  α : ℝ
  /-- The angle threshold is positive. -/
  angle_pos : 0 < θ
  /-- The angle threshold is below one, so that for a nonzero gradient the solutions at large shifts
  meet the angle inequality strictly. -/
  angle_lt_one : θ < 1
  /-- The minimum relative length is positive. -/
  length_pos : 0 < β
  /-- The sufficient-decrease coefficient is positive. -/
  decrease_pos : 0 < α
  /-- The source requires the sufficient-decrease coefficient to be below one half. -/
  decrease_lt_half : α < 1 / 2

/-- The result of computing one noncritical step. The raw solve is kept separately from the
safeguarded direction. The new pose acts by `displacement p (length • direction)`. -/
structure Step where
  /-- The chosen shift in the Hessian system. -/
  shift : ℝ
  /-- The raw solution of the shifted system. -/
  rawDirection : Parameters
  /-- The direction after applying the length safeguard. -/
  direction : Parameters
  /-- The first accepted trial, numbered from zero. -/
  index : ℕ
  /-- The length of the first accepted trial. -/
  length : ℝ

section Step

variable (a b : List Position) (p : Pose) (A : Correspondence a.length b.length) (s : Safeguards)

/-- The objective tested along the proposed direction: the lower envelope of the real negated
STRUCTAL branches, not the chosen branch alone. -/
noncomputable def objectiveLine (d : Parameters) (t : ℝ) : ℝ := lovoMin (branch a b p) (t • d)

private theorem raw_direction_ne_zero {g : Parameters} {H : Parameters →L[ℝ] Parameters}
    {l : ℝ} {d : Parameters} (hg : g ≠ 0) (he : shifted H l d = -g) : d ≠ 0 := by
  intro hd
  rw [hd, map_zero, eq_comm, neg_eq_zero] at he
  exact hg he

private theorem line_exists_accepted (hA : A ∈ activeMin (branch a b p) 0)
    {d : Parameters} (hs : ⟪gradient (branch a b p A) 0, d⟫ < 0) :
    ∃ n, Accepts (objectiveLine a b p d) ⟪gradient (branch a b p A) 0, d⟫ s.α
      (trial (objectiveLine a b p d) ⟪gradient (branch a b p A) 0, d⟫ n) := by
  let φ : ℝ → ℝ := fun t => branch a b p A (t • d)
  have hd : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
  have hf := ((contDiff_branch (n := 1) a b p A).differentiable_one 0).hasFDerivAt
  have hφ : HasDerivAt φ ⟪gradient (branch a b p A) 0, d⟫ 0 := by
    rw [inner_gradient_left]
    exact hf.comp_hasDerivAt_of_eq (0 : ℝ) hd (zero_smul ℝ d).symm
  apply exists_accepted hφ (fun t => lovoMin_le (branch a b p) (t • d) A) _ hs
    (s.decrease_lt_half.trans (by norm_num))
  have he : branch a b p A 0 = lovoMin (branch a b p) 0 := hA
  simpa only [objectiveLine, φ, zero_smul] using he.symm

private noncomputable def directionData : ℝ × Parameters :=
  shiftedSolve (branchHessian a b p A 0) (gradient (branch a b p A) 0) s.angle_pos.le s.angle_lt_one

private theorem safeguarded_direction (hg : gradient (branch a b p A) 0 ≠ 0) :
    let z := directionData a b p A s
    let g := gradient (branch a b p A) 0
    let d := safeguardLength s.β g z.2
    DescentAngle s.θ g d ∧ s.β * ‖g‖ ≤ ‖d‖ ∧ ⟪g, d⟫ < 0 := by
  dsimp only
  let z := directionData a b p A s
  let g := gradient (branch a b p A) 0
  have hz := shiftedSolve_spec (branchHessian a b p A 0) g s.angle_pos.le s.angle_lt_one
  have hr : z.2 ≠ 0 := raw_direction_ne_zero hg hz.2.1
  obtain ⟨ha, hl⟩ := safeguardLength_spec (β := s.β) hr hz.2.2
  have hd : safeguardLength s.β g z.2 ≠ 0 := norm_pos_iff.mp
    ((mul_pos s.length_pos (norm_pos_iff.mpr hg)).trans_le hl)
  exact ⟨ha, hl, ha.inner_neg s.angle_pos hg hd⟩

private noncomputable def noncriticalStep (hA : A ∈ activeMin (branch a b p) 0)
    (hg : gradient (branch a b p A) 0 ≠ 0) : Step :=
  let z := directionData a b p A s
  let g := gradient (branch a b p A) 0
  let d := safeguardLength s.β g z.2
  let w := line_exists_accepted a b p A s hA (safeguarded_direction a b p A s hg).2.2
  let k := firstAccepted w
  ⟨z.1, z.2, d, k, trial (objectiveLine a b p d) ⟪g, d⟫ k⟩

/-- One actual safeguarded STRUCTAL displacement. `none` means the chosen active branch has
zero gradient. Otherwise it computes the shifted solve, enforces the length safeguard, and
returns the first successful clipped quadratic trial starting at one. -/
noncomputable def safeguardedStep (hA : A ∈ activeMin (branch a b p) 0) : Option Step := by
  classical
  exact if hg : gradient (branch a b p A) 0 = 0 then none
    else some (noncriticalStep a b p A s hA hg)

/-- The computation stops exactly at zero selected gradient. This implies LOVO criticality;
it does not say that all active gradients vanish or that the pose is a global optimum. -/
theorem safeguardedStep_none (hA : A ∈ activeMin (branch a b p) 0) :
    (safeguardedStep a b p A s hA = none ↔ gradient (branch a b p A) 0 = 0) ∧
      (safeguardedStep a b p A s hA = none → IsCritical (branch a b p) 0) := by
  classical
  have hi : safeguardedStep a b p A s hA = none ↔ gradient (branch a b p A) 0 = 0 := by
    unfold safeguardedStep
    split <;> simp_all
  refine ⟨hi, fun h => ?_⟩
  exact (negStructalScore_stationary a b (fun q => contDiff_displacement p q) ⟨A, hA, hi.mp h⟩).1

/-- For a nonzero selected gradient, the actual computed result has an invertible shifted
system, a raw solve, an angle- and length-safeguarded direction, and a positive first accepted
trial. Its proper displacement strictly decreases the negated STRUCTAL envelope. -/
theorem safeguardedStep_some (hA : A ∈ activeMin (branch a b p) 0)
    (hg : gradient (branch a b p A) 0 ≠ 0) :
    let g := gradient (branch a b p A) 0
    let H := branchHessian a b p A 0
    ∃ z : Step, safeguardedStep a b p A s hA = some z ∧
      Function.Injective (shifted H z.shift) ∧ shifted H z.shift z.rawDirection = -g ∧
      z.direction = safeguardLength s.β g z.rawDirection ∧
      DescentAngle s.θ g z.direction ∧ s.β * ‖g‖ ≤ ‖z.direction‖ ∧
      0 < z.length ∧ z.length = trial (objectiveLine a b p z.direction) ⟪g, z.direction⟫ z.index ∧
      Accepts (objectiveLine a b p z.direction) ⟪g, z.direction⟫ s.α z.length ∧
      (∀ k < z.index, ¬ Accepts (objectiveLine a b p z.direction) ⟪g, z.direction⟫ s.α
        (trial (objectiveLine a b p z.direction) ⟪g, z.direction⟫ k)) ∧
      lovoMin (branch a b p) (z.length • z.direction) < lovoMin (branch a b p) 0 := by
  classical
  dsimp only
  let z := noncriticalStep a b p A s hA hg
  let g := gradient (branch a b p A) 0
  have hsol := shiftedSolve_spec (branchHessian a b p A 0) g s.angle_pos.le s.angle_lt_one
  have hdir := safeguarded_direction a b p A s hg
  have w := line_exists_accepted a b p A s hA hdir.2.2
  have hn := firstAccepted_spec w
  have hp := (trial_bounds (objectiveLine a b p z.direction) ⟪g, z.direction⟫ z.index).1
  refine ⟨z, by simp [safeguardedStep, hg, z], hsol.1, hsol.2.1, rfl, hdir.1,
    hdir.2.1, hp, rfl, hn.1, hn.2, ?_⟩
  have hacc : Accepts (objectiveLine a b p z.direction) ⟪g, z.direction⟫ s.α z.length := hn.1
  have hh := strict_decrease (t := z.length) hdir.2.2 s.decrease_pos hp hacc
  change lovoMin (branch a b p) (z.length • z.direction) <
    lovoMin (branch a b p) ((0 : ℝ) • z.direction) at hh
  rwa [zero_smul] at hh

end Step

end Domains.Biology.ComputationalBiology.StructalNewton
