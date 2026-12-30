/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Removing finitely many zeros

For a complex analytic function on a neighborhood of a closed disk, nonzero at the center,
`exists_disk_zeros` lists the zeros on a smaller closed disk. A boundary bound of at least one
on the larger disk gives a bound on the sum of their orders by Jensen's inequality.

`exists_remove_zeros` divides out any finite set of zeros of finite order on a set of analyticity.
The quotient extends analytically and is nonzero at the removed zeros. The logarithmic derivative
away from the zeros splits into a finite sum of simple fractions and a regular term.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Metric Set Filter MeromorphicOn
open scoped Topology

variable {f : ℂ → ℂ} {U : Set ℂ} {Z : Finset ℂ}

/-- For an analytic function near the closed disk of radius `R`, nonzero at the center, with norm
at most `M ≥ 1` on the boundary, the zeros on the concentric closed disk of radius `0 < r < R`
form a finite set. Their orders are finite and sum to at most `log (M / ‖f c‖) / log (R / r)`.
This is `AnalyticOnNhd.sum_divisor_le` expressed with natural orders on the finite zero set. -/
theorem exists_disk_zeros {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      (∀ z ∈ Z, analyticOrderAt f z ≠ ⊤) ∧
      ((∑ z ∈ Z, analyticOrderNatAt f z : ℕ) : ℝ) ≤
        Real.log (M / ‖f c‖) / Real.log (R / r) := by
  classical
  have hf' := hf.mono (closedBall_subset_closedBall hrR.le)
  have ht (z) (hz : z ∈ closedBall c r) : analyticOrderAt f z ≠ ⊤ :=
    hf'.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
      (mem_closedBall_self hr.le) hz (by simp [analyticOrderAt_eq_zero.mpr (.inr hc)])
  let D := divisor f (closedBall c r)
  have hD (z) (hz : z ∈ closedBall c r) : D z = (analyticOrderNatAt f z : ℤ) := by
    unfold D
    rw [hf'.divisor_apply hz]
    unfold analyticOrderNatAt
    lift analyticOrderAt f z to ℕ using ht z hz with n
    simp
  let Z := (D.finiteSupport (isCompact_closedBall ..)).toFinset
  have hZ (z) : z ∈ Z ↔ D z ≠ 0 := by simp [Z, Function.mem_support]
  have hzD (z) (hz : z ∈ Z) := D.supportWithinDomain ((hZ z).mp hz)
  refine ⟨Z, ?_, fun z hz => ht z (hzD z hz), ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall c r
    · simp [hZ, hD z hz, analyticOrderNatAt, ENat.toNat_eq_zero, ht z hz, hz,
        (hf' z hz).analyticOrderAt_eq_zero]
    · exact iff_of_false (fun h => hz (hzD z h)) (by simp [hz])
  · have hsum : (∑ᶠ z, D z) = ↑(∑ z ∈ Z, analyticOrderNatAt f z : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Z) (fun z hz => (hZ z).mpr hz), Nat.cast_sum]
      exact Finset.sum_congr rfl fun z hz => hD z (hzD z hz)
    have ha := abs_of_pos hr
    have hA := abs_of_pos (hr.trans hrR)
    have h := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (c := c) (f := f)
      (by rwa [ha]) (by rwa [ha, hA]) hM (by rwa [hA]) hc (by rwa [hA])
    rw [ha, hsum, Int.cast_natCast] at h
    exact h

private lemma local_quotient (hf : AnalyticOnNhd ℂ f U)
    (hZ : ∀ z ∈ Z, z ∈ U ∧ analyticOrderAt f z ≠ ⊤) (x : ℂ) (hx : x ∈ U) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ (x ∈ Z → g x ≠ 0) ∧
      f =ᶠ[𝓝 x] fun z => (∏ a ∈ Z, (z - a) ^ analyticOrderNatAt f a) * g z := by
  classical
  let P := fun z => ∏ a ∈ Z.erase x, (z - a) ^ analyticOrderNatAt f a
  have hP : AnalyticAt ℂ P x := by
    unfold P
    exact Finset.analyticAt_fun_prod _ fun _ _ => by fun_prop
  have hp : P x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm)
  have hp' := hP.continuousAt.eventually_ne hp
  by_cases h : x ∈ Z
  · obtain ⟨u, hu, hu0, he⟩ := (hf x hx).analyticOrderAt_ne_top.mp (hZ x h).2
    refine ⟨fun z => u z / P z, hu.div hP hp, fun _ => div_ne_zero hu0 hp, ?_⟩
    filter_upwards [he, hp'] with z hz hpz
    rw [hz, smul_eq_mul, ← Finset.prod_erase_mul _ _ h]
    change _ = P z * _ * (u z / P z)
    field_simp
  · refine ⟨fun z => f z / P z, (hf x hx).div hP hp, fun h' => (h h').elim, ?_⟩
    filter_upwards [hp'] with z hz
    simpa only [P, Finset.erase_eq_of_notMem h] using (mul_div_cancel₀ (f z) hz).symm

/-- Given analyticity on a neighborhood of `U` and a finite subset `Z` of points of finite order
in `U`, one can factor out all the corresponding linear powers globally. The quotient is analytic
near `U` and nonzero on `Z`. -/
theorem exists_remove_zeros (hf : AnalyticOnNhd ℂ f U)
    (hZ : ∀ z ∈ Z, z ∈ U ∧ analyticOrderAt f z ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ Z, g z ≠ 0) ∧
      ∀ z, f z = (∏ a ∈ Z, (z - a) ^ analyticOrderNatAt f a) * g z := by
  classical
  choose! u hu hn he using local_quotient hf hZ
  let P := fun z => ∏ a ∈ Z, (z - a) ^ analyticOrderNatAt f a
  let g := fun z => if z ∈ Z then u z z else f z / P z
  have hp (z) (hz : z ∉ Z) : P z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (by grind))
  refine ⟨g, ?_, fun z hz => by simpa [g, hz] using hn z (hZ z hz).1 hz, ?_⟩
  · intro x hx
    apply (hu x hx).congr
    have h : ∀ᶠ z in 𝓝 x, ∀ a ∈ Z.erase x, z ≠ a :=
      (Finset.eventually_all _).mpr fun a ha => eventually_ne_nhds (Finset.mem_erase.mp ha).1.symm
    filter_upwards [h, he x hx] with z hz hez
    dsimp [g]
    split
    · have : z = x := by grind
      subst z
      rfl
    · rename_i h
      rw [hez]
      exact (mul_div_cancel_left₀ _ (hp z h)).symm
  · intro z
    dsimp [g]
    split
    · exact (he z (hZ z ‹_›).1).eq_of_nhds
    · exact (mul_div_cancel₀ _ (hp z ‹_›)).symm

/-- If `f` is a product of linear powers and `g`, then at each point where `g` is differentiable
and `f` does not vanish, the logarithmic derivative splits into a sum of simple fractions and
the logarithmic derivative of `g`. This combines `logDeriv_fun_mul`, `logDeriv_fun_prod`, and
`logDeriv_fun_pow`. -/
theorem logDeriv_remove_zeros {g : ℂ → ℂ} {n : ℂ → ℕ} {s : ℂ}
    (he : ∀ z, f z = (∏ a ∈ Z, (z - a) ^ n a) * g z)
    (hg : DifferentiableAt ℂ g s) (hs : f s ≠ 0) :
    logDeriv f s = (∑ a ∈ Z, (n a : ℂ) / (s - a)) + logDeriv g s := by
  rw [he s] at hs
  obtain ⟨hp, hgs⟩ := mul_ne_zero_iff.mp hs
  rw [show f = _ from funext he,
    logDeriv_fun_mul (f := fun z => ∏ a ∈ Z, (z - a) ^ n a) s hp hgs _ hg]
  · rw [logDeriv_fun_prod (f := fun a z => (z - a) ^ n a) (x := s)
      (Finset.prod_ne_zero_iff.mp hp)]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [logDeriv_fun_pow (f := fun z => z - a) (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    · intros
      fun_prop
  · fun_prop

end MathlibExt.NumberTheory.ShiftedZetaMoments
