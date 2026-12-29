/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.DoubleLimitSpiral
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Path components of the double-limit spiral -/
noncomputable section
open Set Metric Function Topology Filter
open scoped unitInterval

namespace LimitSpiral

private lemma mono : StrictMono Real.tanh := by
  intro x y h
  exact (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).mp (by simpa only [Real.artanh_tanh] using h)

private lemma opposite (z : locus) (a : ℝ) (h : Circle.exp a = direction z) (d : ℝ)
    (hd : Circle.exp d ≠ 1) : ‖z.val‖ ≠ 2 + Real.tanh (a + d) := by
  rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
  · intro eq; rw [thread_val, radius] at eq
    have e := Real.tanh_injective (add_left_cancel eq)
    rw [direction_thread, e, Circle.exp_add] at h
    exact hd (mul_left_cancel ((mul_one _).trans h)).symm
  · rw [rim_norm]; cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [Real.neg_one_lt_tanh (a + d), Real.tanh_lt_one (a + d)]

private lemma cannot (u : ℝ) (b : Bool) (c : Circle) : ¬Joined (thread u) (rim b c) := by
  rintro ⟨p⟩
  let θ : C(I, Circle) :=
    (⟨direction, continuous_direction⟩ : C(locus, Circle)).comp p.toContinuousMap
  have start : θ 0 = Circle.exp u := by change direction (p 0) = _; rw [p.source, direction_thread]
  let L := Circle.isCoveringMap_exp.liftPath θ u start
  have read (t : I) : Circle.exp (L t) = direction (p t) :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts θ u start) t
  have bot : L 0 = u := Circle.isCoveringMap_exp.liftPath_zero ..
  let r (t : I) := ‖(p t).val‖
  have cr : Continuous r := (continuous_subtype_val.comp p.continuous).norm
  have at0 : r 0 = 2 + Real.tanh u := by
    change ‖(p 0).val‖ = _; rw [p.source]; exact (congrArg norm (thread_val u)).trans (radius u)
  have at1 : r 1 = if b then 3 else 1 := by change ‖(p 1).val‖ = _; rw [p.target, rim_norm]
  let band (d : ℝ) (t : I) := 2 + Real.tanh (L t + d)
  have cb (d : ℝ) : Continuous (band d) :=
    ((continuous_spiral.comp (L.continuous.add continuous_const)).norm).congr
      (fun t ↦ radius (L t + d))
  cases b
  · let d := -Real.pi
    have d0 : d < 0 := neg_lt_zero.mpr Real.pi_pos
    have hd : Circle.exp d ≠ 1 := by simpa [d] using Circle.exp_pi_ne_one
    have lo : band d 0 ≤ r 0 := by
      unfold band; rw [bot, at0]; exact add_le_add_right (mono.monotone (by linarith)) _
    have hi : r 1 ≤ band d 1 := by
      rw [at1]; change 1 ≤ 2 + Real.tanh _; linarith [Real.neg_one_lt_tanh (L 1 + d)]
    obtain ⟨t, eq⟩ := intermediate_value_univ₂ (cb d) cr lo hi
    exact opposite (p t) (L t) (read t) d hd eq.symm
  · let d := Real.pi
    have lo : r 0 ≤ band d 0 := by
      unfold band; rw [bot, at0]
      exact add_le_add_right (mono.monotone (by dsimp [d]; linarith [Real.pi_pos])) _
    have hi : band d 1 ≤ r 1 := by
      rw [at1]; change 2 + Real.tanh _ ≤ 3; linarith [Real.tanh_lt_one (L 1 + d)]
    obtain ⟨t, eq⟩ := intermediate_value_univ₂ cr (cb d) lo hi
    exact opposite (p t) (L t) (read t) d Circle.exp_pi_ne_one eq

private lemma rim_apart (c d : Circle) : ¬Joined (rim false c) (rim true d) := by
  rintro ⟨p⟩; let r := fun t : I ↦ ‖(p t).val‖
  have cr : Continuous r := (continuous_subtype_val.comp p.continuous).norm
  have lo : r 0 ≤ 2 := by change ‖(p 0).val‖ ≤ 2; rw [p.source, rim_norm]; norm_num
  have hi : 2 ≤ r 1 := by change 2 ≤ ‖(p 1).val‖; rw [p.target, rim_norm]; norm_num
  obtain ⟨t, eq⟩ := intermediate_value_univ₂ cr (continuous_const (y := (2 : ℝ))) lo hi
  rcases cases_point (p t) with ⟨u, hu⟩ | ⟨b, v, hv⟩
  · have w := (p.subpath t 1).cast hu p.target.symm
    exact cannot u true d ⟨w⟩
  · change ‖(p t).val‖ = 2 at eq; rw [← hv, rim_norm] at eq; cases b <;> norm_num at eq

private lemma rHomeo (b : Bool) : ∃ e : Circle ≃ₜ (range (rim b)), ∀ c, (e c).val = rim b c := by
  have ct := continuous_rim b
  exact ⟨{toFun := fun c ↦ ⟨rim b c, mem_range_self c⟩, invFun := fun v ↦ direction v.val,
          left_inv := direction_rim b, right_inv := by
            rintro ⟨_, c, rfl⟩; exact Subtype.ext (congrArg (rim b) (direction_rim b c)),
          continuous_toFun :=
            ct.subtype_mk _, continuous_invFun :=
            continuous_direction.comp continuous_subtype_val}, fun _ ↦ rfl⟩

/-- **The three path components of the planar double-limit spiral.**
The intervening spiral is homeomorphic to a line and each of the two limit circles is
homeomorphic to a circle. These three embedded images are entire path components, and
the lower and upper circles represent different components.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified),
§2.C, example following Theorem 2C.3; the results are derived here. -/
public theorem components : ∃ labels : ZerothHomotopy locus ≃ Option Bool,
    (∀ u, labels (.mk (thread u)) = none) ∧ (∀ b c, labels (.mk (rim b c)) = some b) ∧
    (∀ b, Nonempty (Circle ≃ₜ (range (rim b)))) ∧ Nonempty (ℝ ≃ₜ (range thread)) := by
  classical
  let cl : Option Bool → ZerothHomotopy locus :=
    fun i ↦ i.elim (.mk (thread 0)) (fun b ↦ .mk (rim b 1))
  have line_eq (u : ℝ) : ZerothHomotopy.mk (thread u) = .mk (thread 0) := by
    have ct : Continuous thread := continuous_thread
    exact ZerothHomotopy.sound ((PathConnectedSpace.somePath u 0).map ct)
  have rim_eq (b : Bool) (c : Circle) : ZerothHomotopy.mk (rim b c) = .mk (rim b 1) := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    exact ZerothHomotopy.sound ((PathConnectedSpace.somePath c 1).map (continuous_rim b))
  have inj : Injective cl := by
    rintro (_ | b) (_ | d) h
    · rfl
    · exact (cannot _ _ _ (Quotient.exact h)).elim
    · exact (cannot _ _ _ (Quotient.exact h.symm)).elim
    · cases b <;> cases d <;> first | rfl | exact (rim_apart _ _ (Quotient.exact h)).elim | exact
        (rim_apart _ _ (Quotient.exact h.symm)).elim
  have sur : Surjective cl := by
    intro c; obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
    rcases cases_point z with ⟨u, rfl⟩ | ⟨b, y, rfl⟩
    · exact ⟨none, (line_eq u).symm⟩
    · exact ⟨some b, (rim_eq b y).symm⟩
  let e := Equiv.ofBijective cl ⟨inj, sur⟩
  refine ⟨e.symm, fun u ↦ ?_, fun b c ↦ ?_, fun b ↦ ⟨(rHomeo b).choose⟩,?_⟩
  · rw [line_eq]; exact e.symm_apply_apply none
  · rw [rim_eq]; exact e.symm_apply_apply (some b)
  · exact ⟨thread_homeo.choose⟩

end LimitSpiral
end
