/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Two exterior readings attain the full-profile minimax curvature error across a blind core.**
Write $z$ for squared distance from the center. No reading is available at $z<a$, with
$a\ge0$. At every $z\ge a$ the observed ordinate differs from $u+vz$ by at most $e+bz^2$,
where $e,b>0$: the intercept and quadratic coefficient are unknown, and the envelope allows
both uniform readout error and a quartic remainder. Put $t=a+\sqrt{2a^2+2e/b}$.
The secant between $a$ and $t$ estimates $v$ with worst possible error $2bt$. No estimator,
linear or otherwise, can guarantee a smaller error even if it sees the entire exterior profile.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses regression with a specified design matrix.
Proved here: the exterior two-radius minimax recovery under the deterministic error envelope.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_core_curvature_recovery (a b e : ℝ) (an : 0 ≤ a) (bp : 0 < b) (ep : 0 < e) :
    let t := a+sqrt (2*a^2+2*e/b)
    let risk := fun (T : (ℝ → ℝ) → ℝ) r => ∀ (Y : ℝ → ℝ) (u v : ℝ),
      (∀ z≥a,|Y z-(u+v*z)|≤e+b*z^2) → |T Y-v|≤r
    risk (fun Y => (Y t-Y a)/(t-a)) (2*b*t) ∧
      IsLeast {r : ℝ | ∃ T,risk T r} (2*b*t) := by
  intro t risk; let k := 2*b*t
  have rad : 0<2*a^2+2*e/b := by positivity
  have at' : a<t := lt_add_of_pos_right _ (sqrt_pos.mpr rad)
  have h : b*(t-a)^2=2*b*a^2+2*e := by
    dsimp only [t]; rw [add_sub_cancel_left,sq_sqrt rad.le]; field_simp
  have value : k*(t-a)=(e+b*t^2)+(e+b*a^2) := by dsimp only [k]; linear_combination h
  have sec : risk (fun Y => (Y t-Y a)/(t-a)) k := by
    intro Y u v hy; have h₀ := abs_le.mp (hy a le_rfl); have h₁ := abs_le.mp (hy t at'.le)
    rw [div_sub' (sub_pos.mpr at').ne',abs_div,abs_of_pos (sub_pos.mpr at')]
    apply (div_le_iff₀ (sub_pos.mpr at')).mpr; rw [value]; apply abs_le.mpr; constructor <;>
      linarith only [h₀.1,h₀.2,h₁.1,h₁.2]
  refine ⟨sec,⟨⟨_,sec⟩,?_⟩⟩
  rintro r ⟨T,ht⟩; let u := -(e+b*a^2)-k*a
  have kpos : 0<k := by dsimp only [k]; have tp := an.trans_lt at'; positivity
  have band z (az : a≤z) : |u+k*z|≤e+b*z^2 := by
    apply abs_le.mpr; constructor
    · dsimp only [u]; nlinarith only [mul_nonneg kpos.le (sub_nonneg.mpr az),
        mul_nonneg bp.le (sub_nonneg.mpr (sq_le_sq₀ an (an.trans az) |>.mpr az))]
    · dsimp only [k,u]; nlinarith only [mul_nonneg bp.le (sq_nonneg (z-t)),h]
  let Y : ℝ → ℝ := fun _ => 0
  have pos := ht Y u k (by intro z az; change |0-(u+k*z)|≤_; rw [zero_sub,abs_neg]; exact band z az)
  have neg := ht Y (-u) (-k) (by intro z az; convert band z az using 2; dsimp [Y]; ring)
  have q := (abs_le.mp pos).1; have w := (abs_le.mp neg).2; linarith only [q,w]

end InformationTheory
