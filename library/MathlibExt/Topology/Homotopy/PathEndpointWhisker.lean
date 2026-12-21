/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # Moving the two ends of a compact-open path

The variable-length attachment uses the endpoint-lifting parametrization of ATLAS #34014,
`Topology/Homotopy/MappingPathFibration.lean`, here one end at a time.
-/
noncomputable section
open Set Function ContinuousMap Topology
open scoped unitInterval

namespace PathEndpoints
variable {W B : Type*} [TopologicalSpace W] [TopologicalSpace B]

private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one

private def reverse (p : C(I, B)) : C(I, B) :=
  p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private def join (p q : C(I, B)) (h : p 1 = q 0) (s : I) : C(I, B) := by
  let z (t : I) : ℝ := (1 + (s : ℝ)) * (t : ℝ)
  let mid (t : I) := p (clip (z t)); let tail (t : I) := q (clip (z t - 1))
  have hz : Continuous z := by unfold z; fun_prop
  have hclip : Continuous clip := continuous_projIcc (h := zero_le_one)
  exact ⟨fun t ↦ if z t ≤ 1 then mid t else tail t,
    (p.continuous.comp (hclip.comp hz)).if_le (q.continuous.comp (hclip.comp
      (hz.sub continuous_const))) hz continuous_const
      (fun t h1 ↦ by simp [tail, h1, clip, projIcc_left, projIcc_right, h])⟩

private lemma join_zero (p q : C(I, B)) (h) (s : I) : join p q h s 0 = p 0 := by
  simp [join, clip, projIcc_left]

private lemma join_one (p q : C(I, B)) (h) (s : I) : join p q h s 1 = q s := by
  change (if (1 + (s : ℝ)) * 1 ≤ 1 then p (clip _) else q (clip _)) = _; rw [mul_one]
  split_ifs with hs
  · obtain rfl : s = 0 :=
    Subtype.ext (by change (s : ℝ) = 0; linarith [s.2.1]); simpa [clip] using h
  · simp [clip, projIcc_val]

private lemma join_initial (p q : C(I, B)) (h) : join p q h 0 = p := by
  ext t; change (if (1 + (0 : ℝ)) * (t : ℝ) ≤ 1 then p (clip _) else q (clip _)) = _
  simp [clip, t.2.2, projIcc_val]

private lemma join_full {x y z : B} (p : Path x y) (q : Path y z) (h) :
    join p.toContinuousMap q.toContinuousMap h 1 = (p.trans q).toContinuousMap := by
  ext t; change (if (1 + (1 : ℝ)) * (t : ℝ) ≤ 1 then p (clip _) else q (clip _)) = p.trans q t
  rw [Path.trans_apply]; rw [show (1 : ℝ) + 1 = 2 by norm_num]; split_ifs with a b b
  · apply congrArg p; apply Subtype.ext
    have hn : 0 ≤ 2 * (t : ℝ) := mul_nonneg (by norm_num) t.2.1
    norm_num [clip, coe_projIcc, max_eq_right hn, min_eq_right a, t.2.1]
  · linarith
  · linarith
  · apply congrArg q; apply Subtype.ext
    have hn : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    have hu : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
    norm_num [clip, coe_projIcc, min_eq_right hu, max_eq_right hn]

private lemma cjoin (a b : W → C(I, B)) (s : W → I) (h : ∀ w, a w 1 = b w 0)
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
    Continuous (fun w ↦ join (a w) (b w) (h w) (s w)) := by
  apply continuous_of_continuous_uncurry
  let z (p : W × I) := (1 + (s p.1 : ℝ)) * (p.2 : ℝ)
  have hz : Continuous z := by unfold z; fun_prop
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  have cl : Continuous (fun p : W × I ↦ a p.1 (clip (z p))) :=
    continuous_eval.comp ((ha.comp continuous_fst).prodMk (hc.comp hz))
  have cr : Continuous (fun p : W × I ↦ b p.1 (clip (z p - 1))) :=
    continuous_eval.comp ((hb.comp continuous_fst).prodMk (hc.comp (hz.sub continuous_const)))
  apply cl.if_le cr hz continuous_const; intro p hp
  change z p = 1 at hp
  simp [hp, clip, h]

private lemma crev (a : W → C(I, B)) (ha : Continuous a) : Continuous (fun w ↦ reverse (a w)) :=
  (continuous_precomp (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I))).comp ha

/-- **Moving a stored path with its two endpoints.**
For a path and tracks starting at its two ends, attach an initial segment of each track,
backwards on the left and forwards on the right. At time zero the original parametrized
path is unchanged. At time one the result is the usual left-associated concatenation.

Source: Derived here from the path-space construction in A. Hatcher, *Algebraic Topology*, Cambridge
University Press (2002), online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)) (not read; unverified); the online edition's
date could not be verified. -/
public def move (p l r : C(I, B)) (h₀ : p 0 = l 0) (h₁ : p 1 = r 0) (s : I) : C(I, B) :=
  let a := join (reverse p) l (by simpa [reverse] using h₀) s
  join (reverse a) r (by simpa [a, reverse, join_zero] using h₁) s

public theorem move_left (p l r : C(I, B)) (h₀ h₁) (s : I) : move p l r h₀ h₁ s 0 = l s := by
  simp [move, reverse, join_zero, join_one]

public theorem move_right (p l r : C(I, B)) (h₀ h₁) (s : I) : move p l r h₀ h₁ s 1 = r s := by
  unfold move; apply join_one

public theorem move_initial (p l r : C(I, B)) (h₀ h₁) : move p l r h₀ h₁ 0 = p := by
  ext t; simp [move, join_initial, reverse]

public theorem continuous_move (a l r : W → C(I, B)) (s : W → I) (h₀ : ∀ w, a w 0 = l w 0)
    (h₁ : ∀ w, a w 1 = r w 0) (ha : Continuous a) (hl : Continuous l) (hr : Continuous r)
    (hs : Continuous s) : Continuous (fun w ↦ move (a w) (l w) (r w) (h₀ w) (h₁ w) (s w)) := by
  let g (w : W) := reverse (a w)
  have h (w : W) : g w 1 = l w 0 := by simpa [g, reverse] using h₀ w
  let m (w : W) := join (g w) (l w) (h w) (s w)
  have cm : Continuous m := cjoin g l s h (crev a ha) hl hs
  have e (w : W) : reverse (m w) 1 = r w 0 := by simpa [m, g, reverse, join_zero] using h₁ w
  exact cjoin (fun w ↦ reverse (m w)) r s e (crev m cm) hr hs

public theorem move_full {a b c d : B} (p : Path a b) (l : Path a c) (r : Path b d) :
    move p.toContinuousMap l.toContinuousMap r.toContinuousMap (p.source.trans l.source.symm)
      (p.target.trans r.source.symm) 1 = ((l.symm.trans p).trans r).toContinuousMap := by
  unfold move
  have hrev {v w : B} (f : Path v w) : reverse f.toContinuousMap = f.symm.toContinuousMap := rfl
  simp only [hrev, join_full, Path.trans_symm, Path.symm_symm]

private def back (c : C(I, B)) (s : I) : C(I, B) := c.comp
  ⟨fun t ↦ clip ((s : ℝ) - (t : ℝ)), by
    apply (continuous_projIcc (h := zero_le_one)).comp; fun_prop⟩

private lemma back_start (c : C(I, B)) (s : I) : back c s 0 = c s := by
  simp [back, clip, projIcc_val]

private lemma back_stop (c : C(I, B)) (s : I) : back c s s = c 0 := by simp [back, clip]

private lemma back_one (c : C(I, B)) : back c 1 = reverse c := by
  ext t; apply congrArg c; apply Subtype.ext
  change ((projIcc 0 1 zero_le_one (1 - (t : ℝ)) : I) : ℝ) = 1 - (t : ℝ)
  rw [projIcc_of_mem zero_le_one (show 1 - (t : ℝ) ∈ Icc 0 1 from ⟨by linarith
    [t.2.2], by linarith [t.2.1]⟩)]

private lemma cback (a : W → C(I, B)) (s : W → I) (ha : Continuous a) (hs : Continuous s) :
    Continuous (fun w ↦ back (a w) (s w)) := by
  apply continuous_of_continuous_uncurry
  exact continuous_eval.comp ((ha.comp continuous_fst).prodMk ((continuous_projIcc
    (h := zero_le_one)).comp
    ((continuous_subtype_val.comp (hs.comp continuous_fst)).sub
      (continuous_subtype_val.comp continuous_snd))))

-- At s the two endpoint tracks have been traversed out to s and then back, not out to 1.

/-- **Canceling endpoint tracks while keeping both ends fixed.**
A path deforms to the result of transporting it along two endpoint tracks and back along
their reverses. The two endpoints stay fixed throughout the deformation.

Source: Derived here from the path-space construction in A. Hatcher, *Algebraic Topology*, Cambridge
University Press (2002), online edition, §4.3, pp. 406–407, in connection with Exercise 12 on p. 420
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)) (not read; unverified); the online edition's
date could not be verified. -/
public def roundTrip (p l r : C(I, B)) (h₀ : p 0 = l 0) (h₁ : p 1 = r 0) (s : I) : C(I, B) :=
  move (move p l r h₀ h₁ s) (back l s) (back r s)
    ((move_left ..).trans (back_start l s).symm) ((move_right ..).trans (back_start r s).symm) s

public theorem trip_left (p l r : C(I, B)) (h₀ h₁) (s : I) : roundTrip p l r h₀ h₁ s 0 = p 0 := by
  rw [roundTrip, move_left, back_stop, h₀]

public theorem trip_right (p l r : C(I, B)) (h₀ h₁) (s : I) : roundTrip p l r h₀ h₁ s 1 = p 1 := by
  rw [roundTrip, move_right, back_stop, h₁]

public theorem trip_initial (p l r : C(I, B)) (h₀ h₁) : roundTrip p l r h₀ h₁ 0 = p := by
  simp [roundTrip, move_initial]

public theorem trip_final (p l r : C(I, B)) (h₀ h₁) : roundTrip p l r h₀ h₁ 1 =
    move (move p l r h₀ h₁ 1)
      (l.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (r.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (by simpa using move_left p l r h₀ h₁ 1) (by simpa using move_right p l r h₀ h₁ 1) 1 := by
  unfold roundTrip; simp only [back_one, reverse]

public theorem continuous_trip (a l r : W → C(I, B)) (s : W → I) (h₀ : ∀ w, a w 0 = l w 0)
    (h₁ : ∀ w, a w 1 = r w 0) (ha : Continuous a) (hl : Continuous l) (hr : Continuous r)
    (hs : Continuous s) : Continuous (fun w ↦ roundTrip (a w) (l w) (r w) (h₀ w) (h₁ w) (s w)) := by
  exact continuous_move _ _ _ _ (fun w ↦ (move_left ..).trans (back_start (l w) (s w)).symm)
    (fun w ↦ (move_right ..).trans (back_start (r w) (s w)).symm)
    (continuous_move a l r s h₀ h₁ ha hl hr hs) (cback l s hl hs) (cback r s hr hs) hs

end PathEndpoints
end
