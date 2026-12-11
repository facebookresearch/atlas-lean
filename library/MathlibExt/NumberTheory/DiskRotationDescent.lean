/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-!
# Holomorphic descent through a cyclic rotation of the disk

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Example 2.19.
-/

open Filter Metric Set FormalMultilinearSeries
open scoped Topology
namespace Complex

private noncomputable abbrev D := ball (0:ℂ) 1
private noncomputable def coeffs (f : ℂ → ℂ) (n : ℕ) := (n.factorial:ℂ)⁻¹*iteratedDeriv n f 0
private lemma taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n => coeffs f n * z ^ n) (f z) := by
  simpa only [coeffs,sub_zero,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using
    hasSum_taylorSeries_on_ball hf hz

private lemma same {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z))
    (k : ∀ z ∈ D, HasSum (fun n => b n * z ^ n) (f z)) : a=b := by
  have aux (u : ℕ → ℂ) (hu : ∀ z ∈ D, HasSum (fun n => u n * z ^ n) (f z)) :
      HasFPowerSeriesAt f (ofScalars ℂ u) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    simpa [mul_comm] using hu z hz
  exact (ofScalars_series_eq_iff ℂ a b).mp ((aux a h).eq_formalMultilinearSeries (aux b k))

private lemma holSum {a : ℕ → ℂ} (hs : ∀ z ∈ D, Summable (fun n => a n * z ^ n)) :
    DifferentiableOn ℂ (fun z => ∑' n, a n * z ^ n) D := by
  intro z hz; have hz' : ‖z‖<1 := by simpa [D] using hz
  obtain ⟨r,hr,h1⟩ := exists_between hz'
  have hr0 := (norm_nonneg z).trans_lt hr
  have H := (hs (r:ℂ) (by simpa [D,Real.norm_of_nonneg hr0.le] using h1)).norm
  have H' : Summable (fun n => ‖a n‖*r^n) := by
    simpa [norm_mul,norm_pow,Real.norm_of_nonneg hr0.le] using H
  have d := differentiableOn_tsum_of_summable_norm (F := fun n w => a n * w ^ n) H'
    (U := ball (0:ℂ) r) (fun n => by fun_prop) isOpen_ball (by
      intro n w hw; rw [norm_mul,norm_pow]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg w) (by simpa using (mem_ball_zero_iff.mp hw).le) _)
  exact (d.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hr))).differentiableWithinAt

/-- **Holomorphic descent under finite rotations of the unit disk.**
Invariance under a primitive rotation is equivalent to factoring through the power map, with
a holomorphic factor unique on the entire disk. At the branch point only Taylor indices divisible
by the rotation order occur; these coefficients are precisely the Taylor coefficients downstairs.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Example 2.19, p. 35. The Taylor support and coefficient formulas are derived here. -/
public theorem cyclic_disk_rotation_holomorphic_descent {m : ℕ} (hm : 2 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    let D := ball (0:ℂ) 1
    let c := fun (h : ℂ → ℂ) (n : ℕ) => (n.factorial:ℂ)⁻¹*iteratedDeriv n h 0
    (∀ z ∈ D, f (ζ*z)=f z) ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      (∀ z ∈ D, f z=g (z^m)) ∧ (∀ h : ℂ → ℂ, (∀ z ∈ D, f z=h (z^m)) → EqOn h g D) ∧
      (∀ n, ¬m∣n → c f n=0) ∧ ∀ j, c g j=c f (m*j) := by
  intro U c; have mp : 0<m := by omega
  have zn := hζ.norm'_eq_one mp.ne'
  have rot {z : ℂ} (hz : z ∈ D) : ζ*z ∈ D := by simpa [D,norm_mul,zn] using hz
  have root (w : ℂ) (hw : w∈D) : ∃ z ∈ D, z^m=w := by
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w mp
    refine ⟨z,?_,rfl⟩; rw [mem_ball_zero_iff,norm_pow] at hw
    exact mem_ball_zero_iff.mpr (lt_of_not_ge fun h => (not_le_of_gt hw) (one_le_pow₀ h))
  constructor
  · intro inv
    have E : (fun n => coeffs f n*ζ^n)=coeffs f := by
      apply same (f := f) _ (fun z => taylor hf)
      intro z hz; simpa only [mul_pow,←mul_assoc,inv z hz] using taylor hf (rot hz)
    have support (n : ℕ) (hn : ¬m∣n) : coeffs f n=0 := by
      have e := congrFun E n; change coeffs f n*ζ^n=coeffs f n at e
      exact (mul_eq_zero.mp (show coeffs f n*(ζ^n-1)=0 by linear_combination e)).resolve_right
        (sub_ne_zero.mpr fun h => hn (hζ.dvd_of_pow_eq_one n h))
    let a := fun j => coeffs f (m*j)
    have inj : Function.Injective (fun i : ℕ => m*i) := fun _ _ h => Nat.eq_of_mul_eq_mul_left mp h
    have part (z : ℂ) (hz : z ∈ D) : HasSum (fun j => a j*(z^m)^j) (f z) := by
      have H := (inj.hasSum_iff (f := fun n => coeffs f n * z ^ n) (by
        intro n hn; rw [support n (fun ⟨j,hj⟩ => hn ⟨j,hj.symm⟩),zero_mul])).mpr (taylor hf hz)
      simpa [a,Function.comp_def,pow_mul] using H
    let g := fun z => ∑' n, a n * z ^ n
    have hs (w : ℂ) (hw : w∈D) : Summable (fun n => a n * w ^ n) := by
      obtain ⟨z,hz,rfl⟩ := root w hw; exact (part z hz).summable
    have hg := holSum hs
    refine ⟨g,hg,fun z hz => (part z hz).tsum_eq.symm,?_,support,?_⟩
    · intro h hh w hw; obtain ⟨z,hz,rfl⟩ := root w hw
      exact (hh z hz).symm.trans (part z hz).tsum_eq.symm
    · exact congrFun (same (f := g) (fun z => taylor hg) (fun z hz => (hs z hz).hasSum))
  · rintro ⟨g,_,e,_⟩ z hz; rw [e _ (rot hz),e _ hz,mul_pow,hζ.pow_eq_one,one_mul]

end Complex
