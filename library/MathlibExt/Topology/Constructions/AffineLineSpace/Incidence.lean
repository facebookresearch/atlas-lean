/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Normal equations for actual unoriented affine lines
-/

public noncomputable section
open Set Complex Submodule AffineSubspace Function
open scoped ComplexConjugate
namespace Topology.AffineLineSpace
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}

@[expose]
def normalLine (p : Circle × ℝ) : Lines :=
  ⟨mk' ((p.2 : ℂ) * p.1) (ℝ ∙ (I * (p.1 : ℂ))), by
    rw [direction_mk']; exact finrank_span_singleton (mul_ne_zero I_ne_zero (Circle.coe_ne_zero _))⟩

/-- **Incidence of an affine line with a unit normal and signed offset.**
The real affine line in the complex plane with unit normal $u$ and signed offset $t$ consists
of the points $z$ for which $\operatorname{Re}(z/u)=t$.

Source: Derived here for the space of plane lines posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a, b), printed p. 128. -/
theorem incidence (u : Circle) (t : ℝ) (z : ℂ) :
    z ∈ (normalLine (u, t)).val ↔ (z / (u : ℂ)).re = t := by
  rw [normalLine, mem_mk', mem_span_singleton]; change (∃ r : ℝ, r • (I * (u : ℂ)) = z - t * u) ↔ _
  have hu := Circle.coe_ne_zero u
  constructor
  · rintro ⟨r, h⟩; have e : z / u = (t : ℂ) + r * I := (div_eq_iff hu).mpr (by
      rw [Complex.real_smul] at h; linear_combination -h)
    simp [e]
  · intro h; refine ⟨(z / u).im, ?_⟩
    have H : (t : ℂ) + ((z / u).im : ℂ) * I = z / u := by rw [← h, Complex.re_add_im]
    rw [Complex.real_smul]; have K := (div_eq_iff hu).mp H.symm; linear_combination -K

lemma flip_line (u : Circle) (t : ℝ) : normalLine (-u, -t) = normalLine (u, t) := by
  apply Subtype.ext; ext z; simp only [incidence, Circle.coe_neg, div_neg, neg_re, neg_inj]

lemma onto_lines : Surjective normalLine := by
  intro A
  have hn : A.val.direction ≠ ⊥ := by
    intro h; have e : Module.finrank ℝ A.val.direction = 1 := A.property
    rw [h, finrank_bot] at e; omega
  obtain ⟨w, hw, hw0⟩ := A.val.direction.ne_bot_iff.mp hn
  let v : Circle := ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize hw0)⟩
  let u : Circle := ⟨-I * (v : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have e : I * (u : ℂ) = (v : ℂ) := by change I * (-I * (v : ℂ)) = _; rw [← mul_assoc]; simp
  have hd : (ℝ ∙ (I * (u : ℂ))) = A.val.direction := by
    rw [e, eq_span_singleton_of_mem_of_finrank_eq_one A.property hw hw0]
    change ℝ ∙ (‖w‖⁻¹ • w) = _
    exact span_singleton_smul_eq ((norm_ne_zero_iff.mpr hw0).isUnit.inv) w
  have nonempty : (A.val : Set ℂ).Nonempty :=
    A.val.nonempty_iff_ne_bot.mpr fun h => hn (h ▸ direction_bot ℝ ℂ ℂ)
  obtain ⟨p, hp⟩ := nonempty; let t := (p / (u : ℂ)).re
  exact ⟨(u, t), Subtype.ext (AffineSubspace.ext_of_direction_eq (by simpa [normalLine] using hd)
    ⟨p, (incidence ..).mpr rfl, hp⟩)⟩

end Topology.AffineLineSpace
