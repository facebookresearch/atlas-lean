/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.RotatingFiber
public import MathlibExt.Geometry.OctahedralWinding.PeriodThree
import Mathlib.Tactic

/-!
# Divisibility forced by a cyclic frame homotopy

Multiply the complex residual by a clockwise turn of period three. This
makes the initial crossing problem periodic of period one. Choose a
constant factor to move the starting values at the other end of the
homotopy off the real axis. The turn then crosses once over each point
of its finite regular fiber. The box identity compares the signed counts.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {n : ℕ} {a b : Coord n}

/-- The parameter box for the contraction, the three periods and the
remaining variables in `[a,b]`. -/
@[expose] public def cylinder (a b : Coord n) : Set (Coord (n + 2)) :=
  Icc (put 0 (put 0 a)) (put 1 (put 3 b))

/-- In the parameter box, the first coordinate belongs to `[0,1]`, the
second to `[0,3]`, and the remaining coordinates to `[a,b]`. -/
public lemma mem_cylinder {z : Coord (n + 2)} :
    z ∈ cylinder a b ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ rest z 0 ∈ Icc (0 : ℝ) 3 ∧
      rest (rest z) ∈ Icc a b := by
  rw [cylinder, split_mem, split_mem]

private lemma end_count (hab : a ≤ b) {F : Coord (n + 2) → Coord (n + 1)}
    {G : Coord (n + 2) → ℝ}
    (hf : ∀ z ∈ cylinder a b, ContDiffAt ℝ ∞ F z)
    (hg : ∀ z ∈ cylinder a b, ContinuousAt G z)
    (hp : ∀ h x, F (put h (put 3 x)) = F (put h (put 0 x)) ∧
      G (put h (put 3 x)) = G (put h (put 0 x)))
    (hi : ∀ s x, F (put 0 (put (s + 1) x)) = F (put 0 (put s x)) ∧
      G (put 0 (put (s + 1) x)) = G (put 0 (put s x)))
    (h : ∀ z ∈ cylinder a b, G z = 0 ∨ EndCoord a b (rest (rest z)) → F z ≠ 0) :
    ∃ k : ℤ, ∀ᶠ ρ in localized (0 : Coord (n + 1)),
      mass (put 0 a) (put 3 b) ρ (fun x => F (put 1 x)) (fun x => G (put 1 x)) = 3 * (k : ℝ) := by
  have h0 (x) (hx : x ∈ Icc (put 0 a) (put 3 b)) : put 0 x ∈ cylinder a b :=
    put_mem.mpr ⟨by simp, hx⟩
  obtain ⟨k, hk⟩ := multiple_three hab (f := fun x => F (put 0 x)) (g := fun x => G (put 0 x))
    (fun x hx => (hf _ (h0 x hx)).comp x (smooth_put contDiffAt_const contDiffAt_id))
    (fun x hx => (hg _ (h0 x hx)).comp
      (smooth_put (k := 1) contDiffAt_const contDiffAt_id).continuousAt)
    hi (fun x hx he => h _ (h0 x hx) (by simpa only [Fin.tail_vecCons] using he))
  refine ⟨k, ?_⟩
  filter_upwards [hk, sweep hab (by norm_num : (0 : ℝ) ≤ 3) hf hg h] with ρ H hs
  simp only [fun h x => (hp h x).1, fun h x => (hp h x).2, sub_self, sub_eq_zero] at hs
  exact hs.trans H

/-- Let `B,Z` be smooth at each point of the parameter box, with real vector
and complex values respectively. Assume they agree at the ends of the
three-period interval for all other parameters. At time zero a unit shift
fixes `B` and multiplication by `turn 1` undoes the shift of `Z`. At time one
both values are independent of the period parameter, given by `f,w`.
For `a ≤ b`, suppose `B` avoids zero in the parameter box wherever `Z`
vanishes or a remaining coordinate reaches an endpoint. Every neighborhood
of zero then contains a target whose fiber under `f` in `[a,b]` is finite,
interior and regular there, with signed count divisible by three. -/
public theorem cyclic_divisibility (hab : a ≤ b)
    {B : Coord (n + 2) → Coord n} {Z : Coord (n + 2) → ℂ}
    (hB : ∀ z ∈ cylinder a b, ContDiffAt ℝ ∞ B z)
    (hZ : ∀ z ∈ cylinder a b, ContDiffAt ℝ ∞ Z z)
    (hp : ∀ h x, B (put h (put 3 x)) = B (put h (put 0 x)) ∧
      Z (put h (put 3 x)) = Z (put h (put 0 x)))
    (hi : ∀ s x, B (put 0 (put (s + 1) x)) = B (put 0 (put s x)) ∧
      turn 1 * Z (put 0 (put (s + 1) x)) = Z (put 0 (put s x)))
    {f : Coord n → Coord n} {w : Coord n → ℂ}
    (he : ∀ s x, B (put 1 (put s x)) = f x ∧ Z (put 1 (put s x)) = w x)
    (h : ∀ z ∈ cylinder a b, Z z = 0 ∨ EndCoord a b (rest (rest z)) → B z ≠ 0)
    {U : Set (Coord n)} (hU : U ∈ 𝓝 0) :
    ∃ y ∈ U, ∃ t : Finset (Coord n), (∀ x, x ∈ t ↔ x ∈ Icc a b ∧ f x = y) ∧
      (∀ x ∈ t, Icc a b ∈ 𝓝 x ∧ (fderiv ℝ f x).det ≠ 0) ∧ 3 ∣ ∑ x ∈ t, jacSign f x := by
  have h0 (x) (hx : x ∈ Icc a b) : put 1 (put 0 x) ∈ cylinder a b :=
    put_mem.mpr ⟨by simp, put_mem.mpr ⟨by simp, hx⟩⟩
  have hc (x) : ContDiffAt ℝ ∞ (fun u : Coord n => put 1 (put 0 u)) x :=
    smooth_put contDiffAt_const (smooth_put contDiffAt_const contDiffAt_id)
  have hf (x) (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ f x := by
    rw [← show (fun u => B (put 1 (put 0 u))) = f from funext fun u => (he 0 u).1]
    exact (hB _ (h0 x hx)).comp x (hc x)
  have hw (x) (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ w x := by
    rw [← show (fun u => Z (put 1 (put 0 u))) = w from funext fun u => (he 0 u).2]
    exact (hZ _ (h0 x hx)).comp x (hc x)
  let K := cylinder a b ∩ {z | Z z = 0 ∨ EndCoord a b (rest (rest z))}
  have hK : IsCompact K := by
    have hz : ContinuousOn Z (cylinder a b) := fun z hx =>
      (hZ z hx).continuousAt.continuousWithinAt
    have hd : Continuous (fun z : Coord (n + 2) => rest (rest z)) := continuous_pi
      fun _ => continuous_apply _
    unfold K
    rw [show {z | Z z = 0 ∨ EndCoord a b (rest (rest z))} =
      Z ⁻¹' {0} ∪ (fun z => rest (rest z)) ⁻¹' {x | EndCoord a b x} from rfl,
      inter_union_distrib_left]
    exact (isCompact_Icc.of_isClosed_subset (hz.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left).union
        (isCompact_Icc.inter_right ((closed_end a b).preimage hd))
  have hclosed := (hK.image_of_continuousOn (f := B)
    (fun z hz => (hB z hz.1).continuousAt.continuousWithinAt)).isClosed
  have hmiss : 0 ∉ B '' K := by rintro ⟨z, hz, e⟩; exact h z hz.1 hz.2 e
  obtain ⟨y, ⟨hu, hy⟩, hd⟩ := nearby_regular hf
    (inter_mem hU (hclosed.isOpen_compl.mem_nhds hmiss))
  obtain ⟨t, ht, -⟩ := regular_mass (y := y) (g := fun _ => 1) hf
    (fun _ _ => continuousAt_const) (fun x hx _ e =>
      ⟨(hd x hx e).1, zero_lt_one, (hd x hx e).2⟩)
  have ht' (x) : x ∈ t ↔ x ∈ Icc a b ∧ f x = y := by simpa using ht x
  have hr (x) (hx : x ∈ t) := hd x ((ht' x).mp hx).1 ((ht' x).mp hx).2
  refine ⟨y, hu, t, ht', hr, ?_⟩
  obtain ⟨c, hcn, hcw⟩ := choose_factor t w (by
    intro x hx hx0
    obtain ⟨hk, hy'⟩ := (ht' x).mp hx
    exact hy ⟨_, ⟨h0 x hk, .inl ((he 0 x).2.trans hx0)⟩, (he 0 x).1.trans hy'⟩)
  let W := fun z => turn (rest z 0) * (c * Z z)
  let F := fun z => put (W z).im (B z - y)
  let G := fun z => (W z).re
  have hW (z) (hz : z ∈ cylinder a b) : ContDiffAt ℝ ∞ W z :=
    (smooth_turn (by unfold rest; fun_prop)).mul (contDiffAt_const.mul (hZ z hz))
  have hF (z) (hz : z ∈ cylinder a b) : ContDiffAt ℝ ∞ F z :=
    smooth_put (Complex.imCLM.contDiff.contDiffAt.comp z (hW z hz))
      ((hB z hz).sub contDiffAt_const)
  have hG (z) (hz : z ∈ cylinder a b) : ContinuousAt G z :=
    Complex.reCLM.continuous.continuousAt.comp (hW z hz).continuousAt
  obtain ⟨k, hk⟩ := end_count hab hF hG (by
    intro u x
    simp only [F, G, W, Fin.tail_vecCons, Matrix.cons_val_zero, turn_zero, turn_three,
      (hp u x).1, (hp u x).2, and_self]) (by
    intro s x
    have H : W (put 0 (put (s + 1) x)) = W (put 0 (put s x)) := by
      simp only [W, Fin.tail_vecCons, Matrix.cons_val_zero, turn_add]
      rw [← (hi s x).2]
      ring
    simp only [F, G, H, (hi s x).1, and_self]) (by
    intro z hz hg h0'
    obtain ⟨h1, h2⟩ := Matrix.cons_eq_zero_iff.mp h0'
    refine hy ⟨z, ⟨hz, hg.imp_left fun he' => ?_⟩, sub_eq_zero.mp h2⟩
    have heq : W z = 0 := Complex.ext he' h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (turn_ne _))).resolve_left hcn)
  have hm := rotating_mass (f := fun x => f x - y) (Z := fun x => c * w x)
    (fun x hx => (hf x hx).sub contDiffAt_const)
    (fun x hx => contDiffAt_const.mul (hw x hx)) t
    (fun x => by rw [ht', sub_eq_zero]) (fun x hx =>
      ⟨(hr x hx).1, by rw [fderiv_sub_const]; exact (hr x hx).2, hcw x hx⟩)
  have he' (x : Coord (n + 1)) : B (put 1 x) = f (rest x) ∧ Z (put 1 x) = w (rest x) := by
    simpa only [put, Fin.cons_self_tail] using he (x 0) (rest x)
  obtain ⟨ρ, hρ, hρ'⟩ := (hk.and hm).exists
  simp only [F, W, G, Fin.tail_vecCons, fun x => (he' x).1, fun x => (he' x).2] at hρ
  simp only [jacSign, fderiv_sub_const] at hρ'
  refine ⟨-k, ?_⟩
  have eq : 3 * (k : ℝ) = -↑(∑ x ∈ t, jacSign f x) := hρ.symm.trans hρ'
  exact_mod_cast (show (↑(∑ x ∈ t, jacSign f x) : ℝ) = 3 * -(k : ℝ) by linarith)

end MathlibExt.Geometry.OctahedralWinding
