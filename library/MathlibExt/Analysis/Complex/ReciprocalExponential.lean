/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Values of the reciprocal exponential near zero

The imaginary parts of the logarithms of a fixed nonzero value are unbounded above. Reciprocals
of those logarithms therefore produce preimages of that value arbitrarily close to zero.
-/

public section

open Set Metric Real

namespace Complex

private theorem exists_large_logarithm {w : ℂ} (hw : w ≠ 0) (R : ℝ) :
    ∃ u : ℂ, R < ‖u‖ ∧ exp u = w := by
  have hp : 0 < 2 * π := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - (log w).im) / (2 * π))
  let u := log w + (n : ℂ) * (2 * π * I)
  have hi : u.im = (log w).im + n * (2 * π) := by simp [u, mul_assoc, mul_im]
  refine ⟨u, lt_of_lt_of_le ?_ (im_le_norm u), ?_⟩
  · rw [hi]
    linarith [(div_lt_iff₀ hp).mp hn]
  · change exp (log w + (n : ℂ) * (2 * π * I)) = w
    rw [exp_add, ← Int.cast_natCast, exp_int_mul_two_pi_mul_I, mul_one, exp_log hw]

/-- **The reciprocal exponential takes every nonzero value arbitrarily close to zero.**
For every nonzero complex number $w$ and every $r>0$, there is a nonzero complex number $z$
with $|z|<r$ and $\exp(1/z)=w$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4, Exercise 11.4.5,
p. 168. -/
theorem exists_exp_inv_eq_in_punctured_disk {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < r ∧ exp z⁻¹ = w := by
  obtain ⟨u, hu, he⟩ := exists_large_logarithm hw r⁻¹
  have hp : 0 < ‖u‖ := (inv_pos.mpr hr).trans hu
  exact ⟨u⁻¹, inv_ne_zero (norm_pos_iff.mp hp), by rwa [norm_inv, inv_lt_comm₀ hp hr],
    by rwa [inv_inv]⟩

/-- **Nonzero values have infinitely many preimages in every punctured disk.**
Fix a disk of positive radius about zero and remove its center. For the function $z\mapsto
\exp(1/z)$, a complex value $w$ has infinitely many preimages in that punctured disk if and
only if $w\ne0$.

Source: Attainment of each nonzero value arbitrarily close to zero is posed as an exercise in
Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4,
Exercise 11.4.5, p. 168. The infinite-fiber characterization is derived here. -/
theorem infinite_exp_inv_fiber_in_disk_iff (w : ℂ) {r : ℝ} (hr : 0 < r) :
    {z : ℂ | z ≠ 0 ∧ ‖z‖ < r ∧ exp z⁻¹ = w}.Infinite ↔ w ≠ 0 := by
  constructor
  · rintro hinf rfl
    obtain ⟨z, _, _, hz⟩ := hinf.nonempty
    exact exp_ne_zero _ hz
  · intro hw hfin
    have hcl : (0 : ℂ) ∈ closure {z : ℂ | z ≠ 0 ∧ ‖z‖ < r ∧ exp z⁻¹ = w} := by
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨z, hz, hsmall, he⟩ := exists_exp_inv_eq_in_punctured_disk hw (lt_min hr hε)
      exact ⟨z, ⟨hz, (lt_min_iff.mp hsmall).1, he⟩, by simpa using (lt_min_iff.mp hsmall).2⟩
    rw [hfin.isClosed.closure_eq] at hcl
    exact hcl.1 rfl

end Complex
