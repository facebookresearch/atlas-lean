/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.JensenCriticalDisks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JensenCriticalDisksTest
open Complex Polynomial

-- The critical point i of X³ + 3X is not a root of the polynomial.
example : let p : ℝ[X] := X ^ 3 + C 3 * X
    let P := p.map ofRealHom
    P.eval I ≠ 0 ∧ ∃ w ∈ P.roots, w.im ≠ 0 ∧ ‖I - (w.re : ℂ)‖ ≤ |w.im| := by
  let p : ℝ[X] := X ^ 3 + C 3 * X
  have d : p.natDegree = 3 := by
    rw [show p = _ from rfl, natDegree_add_eq_left_of_natDegree_lt] <;> norm_num
  have crit : (p.map ofRealHom).derivative.IsRoot I := by
    norm_num [p, IsRoot.def, derivative_pow, derivative_mul, I_sq]
  refine ⟨?_, jensen_critical_disk p (by omega) I (by simp) crit⟩
  change (p.map ofRealHom).eval I ≠ 0
  norm_num [p, pow_succ, I_sq]; intro h; have t := congrArg Complex.im h; norm_num at t

-- For (X² + 1)² the shared critical root i is exactly on the only Jensen disk's boundary.
example : let p : ℝ[X] := (X ^ 2 + 1) ^ 2
    let P := p.map ofRealHom
    P.derivative.IsRoot I ∧ P.IsRoot I ∧ ∀ w ∈ P.roots, ‖I - (w.re : ℂ)‖ = |w.im| := by
  let p : ℝ[X] := (X ^ 2 + 1) ^ 2
  change (p.map ofRealHom).derivative.IsRoot I ∧ (p.map ofRealHom).IsRoot I ∧ _
  refine ⟨by norm_num [p, IsRoot.def, derivative_pow, I_sq], by norm_num [p, IsRoot.def, I_sq], ?_⟩
  intro w hw
  have h := (isRoot_of_mem_roots hw).eq_zero
  change (p.map ofRealHom).eval w = 0 at h
  simp [p] at h
  have e : (w - I) * (w + I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.mp e with left | right
  · rw [sub_eq_zero.mp left]; simp
  · rw [eq_neg_of_add_eq_zero_left right]; simp

end JensenCriticalDisksTest
