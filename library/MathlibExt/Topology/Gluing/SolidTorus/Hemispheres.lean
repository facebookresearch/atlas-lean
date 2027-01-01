/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Boundary
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-!
# The two disk charts in the identity gluing
-/

public noncomputable section
open Set Metric Function
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "S" => sphere (0 : WithLp 2 (ℂ × ℝ)) 1

private def height (b : D) := Real.sqrt (1 - ‖b.val‖ ^ 2)
private lemma height_sq (b : D) : height b ^ 2 = 1 - ‖b.val‖ ^ 2 := by
  have hb := mem_closedBall_zero_iff.mp b.property
  apply Real.sq_sqrt; nlinarith [mul_self_le_mul_self (norm_nonneg b.val) hb]

@[expose]
def hemisphere (north : Bool) (b : D) : S :=
  ⟨WithLp.toLp 2 (b.val, if north then Real.sqrt (1 - ‖b.val‖^2) else -Real.sqrt (1 - ‖b.val‖^2)),
    by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]; cases north <;>
        simpa [Real.norm_eq_abs, sq_abs, height] using (by linarith [height_sq b] :
          ‖b.val‖^2 + height b ^ 2 = 1)⟩

lemma continuous_hemisphere (n : Bool) : Continuous (hemisphere n) := by
  apply Continuous.subtype_mk; apply (WithLp.prod_continuous_toLp ..).comp
  cases n <;> apply Continuous.prodMk continuous_subtype_val <;> dsimp <;> fun_prop

lemma hemisphere_inj (n : Bool) : Injective (hemisphere n) := fun _ _ h =>
  Subtype.ext (congrArg (fun p : S => p.val.fst) h)

lemma meets (x y : D) : hemisphere true x = hemisphere false y ↔ x = y ∧ ‖x.val‖ = 1 := by
  constructor
  · intro h; have e : x = y := Subtype.ext (congrArg (fun p : S => p.val.fst) h); subst y
    have hh := congrArg (fun p : S => p.val.snd) h
    change height x = -height x at hh
    refine ⟨rfl, ?_⟩; nlinarith [height_sq x, norm_nonneg x.val]
  · rintro ⟨rfl, h⟩; apply Subtype.ext; simp [hemisphere, h]

/-- **The signed square-root charts cover the round two-sphere by two closed disks.**
On the unit sphere in $\mathbb C\oplus_2\mathbb R$, every point has the form
$(b,\sqrt{1-|b|^2})$ or $(b,-\sqrt{1-|b|^2})$ for $|b|\le1$.

Source: Derived here for the identity gluing posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.23, printed p. 123. -/
theorem hemispheres_cover (z : S) : z ∈ range (hemisphere true) ∨ z ∈ range (hemisphere false) := by
  have H := WithLp.prod_norm_sq_eq_of_L2 z.val
  rw [norm_eq_of_mem_sphere z, one_pow, Real.norm_eq_abs, sq_abs] at H
  have hb : ‖z.val.fst‖ ≤ 1 := by nlinarith [sq_nonneg z.val.snd, norm_nonneg z.val.fst]
  let b : D := ⟨z.val.fst, mem_closedBall_zero_iff.mpr hb⟩
  have eq : height b ^ 2 = z.val.snd ^ 2 := by rw [height_sq]; dsimp [b]; linarith
  have nn : 0 ≤ height b := Real.sqrt_nonneg _
  rcases le_total 0 z.val.snd with h | h
  · left; refine ⟨b, Subtype.ext ?_⟩; apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl ((sq_eq_sq₀ nn h).mp eq)
  · right; refine ⟨b, Subtype.ext ?_⟩; apply (WithLp.equiv 2 _).injective
    have Hh : -height b = z.val.snd := by
      rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg nn, abs_of_nonpos h] at eq; linarith
    exact Prod.ext rfl Hh

end Topology.SolidTorusGluing
