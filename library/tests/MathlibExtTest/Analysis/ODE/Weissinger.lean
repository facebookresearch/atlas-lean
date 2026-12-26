/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.Weissinger

/-! # Fixed points for maps that become constant after two steps -/

namespace MathlibExtTest.Analysis.ODE.Weissinger

open Filter MathlibExt.Analysis.ODE

-- The first Lipschitz bound can exceed one, and the zeroth coefficient can be negative.
-- The error bound must vanish from the second step onward.
example {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    (core : NormedSpace.Core 𝕜 X) :
    letI := NormedAddCommGroup.ofCore core
    ∀ [CompleteSpace X] (C : Set X), IsClosed C → C.Nonempty →
    ∀ K : C → C, (∀ x y, ‖(K x).val - (K y).val‖ ≤ 2 * ‖x.val - y.val‖) →
      (∀ x y, K (K x) = K (K y)) →
      ∃ p, K p = p ∧ (∀ z, K z = z → z = p) ∧ ∀ x, K (K x) = p := by
  let := NormedAddCommGroup.ofCore core
  intro _ C hc hne K hfirst hsecond
  let q : ℕ → ℝ := fun n => if n = 0 then -1 else if n = 1 then 2 else 0
  have hzero (n : ℕ) (hn : 2 ≤ n) : q n = 0 := by
    simp [q, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hs : Summable q := summable_zero.congr_atTop <|
    (eventually_ge_atTop 2).mono fun n hn => (hzero n hn).symm
  have hq (n : ℕ) (hn : 0 < n) : 0 ≤ q n := by
    by_cases h : n = 1
    · simp [h, q]
    · rw [hzero n (by omega)]
  have hLip (n : ℕ) (hn : 0 < n) (x y : C) :
      ‖(K^[n] x : C).val - (K^[n] y : C).val‖ ≤ q n * ‖x.val - y.val‖ := by
    by_cases h : n = 1
    · subst n
      simpa [q] using hfirst x y
    have h2 : 2 ≤ n := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [hzero _ h2, Function.iterate_add_apply, Function.iterate_add_apply]
    simp [Function.iterate_succ_apply, hsecond (K^[j] x) (K^[j] y)]
  obtain ⟨p, hp, hu, htail⟩ := weissinger core C hc hne K q hq hs hLip
  refine ⟨p, hp, hu, fun x => Subtype.ext ?_⟩
  have h := htail x 2 (by decide)
  have hz (j : ℕ) : q (2 + j) = 0 := hzero _ (by omega)
  simpa [hz, Function.iterate_succ_apply, sub_eq_zero] using h

end MathlibExtTest.Analysis.ODE.Weissinger
