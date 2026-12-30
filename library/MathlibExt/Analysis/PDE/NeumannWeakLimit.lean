/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannMultiplier
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Simultaneous weak limits and moving tests

Use a common ultrafilter for all the bounded fields of a family of grids. On bounded
families weak convergence also allows the test to vary provided it converges strongly.
The pairing formulation is stable under sums and multiplication by a fixed bounded
real coefficient.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {l : Filter ι}
  {x y : ι → H} {u v : H}

/-- Convergence of the inner products with all strongly converging families of tests,
to the inner product of the two limits along `l`. -/
@[expose] public def Against (l : Filter ι) (x : ι → H) (u : H) : Prop :=
  ∀ {y : ι → H} {v : H}, Tendsto y l (𝓝 v) → Tendsto (fun i => ⟪x i, y i⟫) l (𝓝 ⟪u, v⟫)

/-- For an eventually bounded family, convergence against each fixed test also
gives convergence against strongly converging tests. -/
public theorem against_of_bounded {C : ℝ} (hb : ∀ᶠ i in l, ‖x i‖ ≤ C)
    (h : ∀ w, Tendsto (fun i => ⟪x i, w⟫) l (𝓝 ⟪u, w⟫)) : Against l x u := by
  intro y v hy
  have hd : Tendsto (fun i => ⟪x i, y i - v⟫) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul C
    rw [mul_zero] at ht
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hb] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hd.add (h v)

/-- In a real Hilbert space, a family eventually bounded along an ultrafilter
has a weak limit along that ultrafilter, allowing strongly varying tests.
This uses `WeakDual.isCompact_closedBall` and `InnerProductSpace.toDual`. -/
public theorem exists_against [CompleteSpace H] (L : Ultrafilter ι) {C : ℝ}
    (hb : ∀ᶠ i in (L : Filter ι), ‖x i‖ ≤ C) :
    ∃ u, Against L x u := by
  let R := InnerProductSpace.toDual ℝ H
  let F (i : ι) := StrongDual.toWeakDual (R (x i))
  have hmem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C ∈
      L.map F := by
    change ∀ᶠ i in (L : Filter ι), R (x i) ∈ Metric.closedBall (0 : StrongDual ℝ H) C
    simpa [Metric.mem_closedBall] using hb
  obtain ⟨w, _, hw⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C) (L.map F) hmem
  have ht : Tendsto F L (𝓝 w) := hw
  obtain ⟨u, hu⟩ := R.surjective (WeakDual.toStrongDual w)
  refine ⟨u, against_of_bounded hb (fun v => ?_)⟩
  have he : ⟪u, v⟫ = w v := congrArg (fun z : StrongDual ℝ H => z v) hu
  rw [he]
  exact ((WeakDual.eval_continuous v).tendsto w).comp ht

/-- Fixed tests are a special case of `Against` with a constant family. -/
public theorem Against.fixed (h : Against l x u) (w : H) :
    Tendsto (fun i => ⟪x i, w⟫) l (𝓝 ⟪u, w⟫) :=
  h tendsto_const_nhds

/-- Strong convergence gives convergence against varying tests by `Filter.Tendsto.inner`. -/
public theorem against_of_tendsto (h : Tendsto x l (𝓝 u)) : Against l x u :=
  by intro y v ht; exact h.inner ht

/-- Convergence against varying tests respects subtraction. -/
public theorem Against.sub (hx : Against l x u) (hy : Against l y v) :
    Against l (fun i => x i - y i) (u - v) := by
  intro z a ha
  simp only [inner_sub_left]
  exact (hx ha).sub (hy ha)

/-- Convergence against varying tests respects addition. -/
public theorem Against.add (hx : Against l x u) (hy : Against l y v) :
    Against l (fun i => x i + y i) (u + v) := by
  intro z a ha
  simp only [inner_add_left]
  exact (hx ha).add (hy ha)

/-- Convergence against varying tests respects real scalar multiplication. -/
public theorem Against.smul (hx : Against l x u) (c : ℝ) :
    Against l (fun i => c • x i) (c • u) := by
  intro z a ha
  simp only [real_inner_smul_left]
  exact (hx ha).const_mul c

/-- Multiplication by a fixed real essentially bounded coefficient preserves convergence
of space-time L² fields against strongly varying tests. -/
public theorem Against.act {n : ℕ} {U : Set (E n)} {T : ℝ} {f : ι → SpaceTimeL2 U T}
    {a : SpaceTimeL2 U T} (h : Against l f a) (A : Multiplier U T) :
    Against l (fun i => A.act (f i)) (A.act a) := by
  intro z w hw
  simp only [A.inner_act]
  apply h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul A.bound
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) ht
  have he : A.act (z i) - A.act w = A.act (z i - w) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left, A.inner_act, A.inner_act, A.inner_act, inner_sub_left]
  rw [he]
  exact A.norm_act _

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
