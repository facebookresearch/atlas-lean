/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

namespace InformationTheory

open MeasureTheory Set

private lemma half_masses (f : ℝ → ℝ) (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (h : a ≤ b) : IntervalIntegrable f volume a b ∧
      0 ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ b-a := by
  have int : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)
  refine ⟨int,intervalIntegral.integral_nonneg h (fun x _ => (hf x).1),?_⟩
  have bound := intervalIntegral.integral_mono h int (intervalIntegrable_const (b := b))
    (fun x => (hf x).2)
  simpa using bound

private lemma two_cells (l r z : ℝ) :
    let f := fun x : ℝ => if x = 1 then z else if x ≤ 1/2 then l else r
    Measurable f ∧ (∫ x in (0:ℝ)..(1/2), f x) = l/2 ∧ (∫ x in (1/2:ℝ)..1, f x) = r/2 := by
  intro f
  have L : (∫ x in (0:ℝ)..(1/2), f x) = ∫ _x in (0:ℝ)..(1/2), l := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have ne : x ≠ 1 := by linarith [hx.2]
    dsimp only [f];rw [ite_eq_right ne,ite_eq_left hx.2]
  have R : (∫ x in (1/2:ℝ)..1,f x) = ∫ _x in (1/2:ℝ)..1,r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with x ne
    intro hx;rw [uIoc_of_le (by norm_num)] at hx
    dsimp only [f];rw [ite_eq_right ne,ite_eq_right (not_le.mpr hx.1)]
  refine ⟨Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const),?_,?_⟩
  · rw [L,intervalIntegral.integral_const];simp;ring
  · rw [R,intervalIntegral.integral_const];simp;ring

-- The proof realizes the region by tests constant on each half-interval, with a separately
-- chosen value at the atom; changing a test at the single point `1` does not change `P`.
/-- **Uniform law against a half-interval and point-mass mixture: a hexagonal testing region.**
Take a uniform null law on $[0,1]$. The alternative puts half of its mass at $1$ and spreads
the remainder uniformly over the left half of the interval. The attainable pairs of
acceptance probabilities
$(a,b)$ for measurable randomized tests are precisely the points in the unit square with
$|a-b|\le1/2$. At required null acceptance $a$, the least alternative acceptance over tests
accepting with null probability at least $a$ is attained and equals $\max(0,a-1/2)$, for every
$a\in[0,1]$, endpoints included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.4(a), p. 330, asks for the testing region of this
mixed experiment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem atom_mixture_testing_region :
    let ok := fun f : ℝ → ℝ => Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1
    let P := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1, f x
    let Q := fun f : ℝ → ℝ => (∫ x in (0:ℝ)..(1/2), f x) + f 1 / 2
    (∀ a b : ℝ, (∃ f, ok f ∧ P f = a ∧ Q f = b) ↔
      a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ |a-b| ≤ 1/2) ∧
      ∀ a ∈ Icc (0:ℝ) 1, IsLeast {b | ∃ f, ok f ∧ a ≤ P f ∧ Q f = b} (max 0 (a-1/2)) := by
  intro ok P Q
  have reg (a b : ℝ) : (∃ f, ok f ∧ P f = a ∧ Q f = b) ↔
      a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ |a-b| ≤ 1/2 := by
    constructor
    · rintro ⟨f,h,rfl,rfl⟩
      obtain ⟨il,hl,ul⟩ := half_masses f h.1 h.2 (by norm_num : (0:ℝ) ≤ 1/2)
      obtain ⟨ir,hr,ur⟩ := half_masses f h.1 h.2 (by norm_num : (1/2:ℝ) ≤ 1)
      have add := intervalIntegral.integral_add_adjacent_intervals il ir
      dsimp only [P,Q];rw [← add];have z := h.2 1
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [z.1],by linarith [z.2]⟩,
        abs_le.mpr ⟨by linarith [z.2],by linarith [z.1]⟩⟩
    · rintro ⟨ha,hb,hd⟩
      let t := max 0 (max (a-1/2) (b-1/2))
      have d := abs_le.mp hd
      have t0 : 0 ≤ t := le_max_left ..
      have tu : t ≤ 1/2 := max_le (by norm_num) (max_le (by linarith [ha.2]) (by linarith [hb.2]))
      have ta : t ≤ a := max_le ha.1 (max_le (by linarith) (by linarith [d.1]))
      have tb : t ≤ b := max_le hb.1 (max_le (by linarith [d.2]) (by linarith))
      have at' : a-1/2 ≤ t := (le_max_left ..).trans (le_max_right ..)
      have bt : b-1/2 ≤ t := (le_max_right ..).trans (le_max_right ..)
      let f := fun x : ℝ => if x=1 then 2*(b-t) else if x≤1/2 then 2*t else 2*(a-t)
      have m := two_cells (2*t) (2*(a-t)) (2*(b-t))
      have hf x : f x ∈ Icc (0:ℝ) 1 := by dsimp only [f];split_ifs <;> constructor <;> linarith
      have il := (half_masses f m.1 hf (by norm_num : (0:ℝ)≤1/2)).1
      have ir := (half_masses f m.1 hf (by norm_num : (1/2:ℝ)≤1)).1
      refine ⟨f,⟨m.1,hf⟩,?_,?_⟩
      · change (∫ x in (0:ℝ)..1,f x) = a
        rw [← intervalIntegral.integral_add_adjacent_intervals il ir, m.2.1, m.2.2];ring
      · dsimp only [Q];rw [m.2.1];simp [f]
  refine ⟨reg,?_⟩
  intro a ha
  let b := max 0 (a-1/2)
  have b0 : 0≤b := le_max_left ..
  have ba : b≤a := max_le ha.1 (by linarith)
  have ab : a-1/2 ≤ b := le_max_right ..
  obtain ⟨f,h,p,q⟩ := (reg a b).mpr ⟨ha,⟨b0,ba.trans ha.2⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨⟨f,h,p.ge,q⟩,?_⟩
  rintro _ ⟨g,hg,hp,rfl⟩
  obtain ⟨_,uq,dist⟩ := (reg (P g) (Q g)).mp ⟨g,hg,rfl,rfl⟩
  exact max_le uq.1 (by linarith [(abs_le.mp dist).2])

end InformationTheory
