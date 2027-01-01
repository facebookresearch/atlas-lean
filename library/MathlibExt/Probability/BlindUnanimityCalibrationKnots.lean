/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Four paired calibrations for an unknown unanimity batch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The four-setting inverse
for an uncalibrated singleton and all-success detector is local.
-/

@[expose] public section

namespace MathlibExt.Probability.BlindUnanimityCalibrationKnots
open Set Real

/-- **Four paired readings fix an unknown unanimity arity and both detector floors.**
At each setting, a single-trial detector reports $x=a+up$ for success probability $p$
and positive gain $u$. A second detector reports a floor plus a positive gain times the
chance of all successes in an independent batch of fixed unknown size at least two.
Thus its response in the first detector's units is $c+g(x-a)^n$: $g$ absorbs the first
gain to the power $-n$. Four distinct ordered first readings strictly above both
proposed floors identify the batch size, both floors and the combined gain. They do
not determine the two raw gains separately. No spacing of the four settings is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repetitions for reducing error.
Identifying an unknown repetition size with two uncalibrated instruments is local. -/
theorem identify (a b c d g h x y z w : ℝ) (k l : ℕ) (gpos : 0 < g) (hpos : 0 < h)
    (ax : a < x) (bx : b < x) (xy : x < y) (yz : y < z) (zw : z < w)
    (read : ∀ t ∈ ({x, y, z, w} : Finset ℝ), c + g * (t - a) ^ (k + 2) = d + h * (t - b) ^ (l +
        2)) :
    k=l ∧ a=b ∧ c=d ∧ g=h := by
  let G := g*((k:ℝ)+2); let H := h*((l:ℝ)+2)
  have gp : 0<G := mul_pos gpos (by positivity)
  have hp : 0<H := mul_pos hpos (by positivity)
  let F := fun t : ℝ ↦ (c+g*(t-a)^(k+2))-(d+h*(t-b)^(l+2))
  have slope (t : ℝ) : HasDerivAt F (G*(t-a)^(k+1)-H*(t-b)^(l+1)) t := by
    have u := (((hasDerivAt_id t).sub_const a).pow (k+2)).const_mul g
    have v := (((hasDerivAt_id t).sub_const b).pow (l+2)).const_mul h
    convert (u.const_add c).sub (v.const_add d) using 1
    · rfl
    · simp [G,H]; ring
  have continuous : Continuous F := continuous_iff_continuousAt.mpr (fun t ↦ (slope t).continuousAt)
  have val (t) (ht : t∈({x,y,z,w} : Finset ℝ)) : F t=0 := sub_eq_zero.mpr (read t ht)
  let L := fun t : ℝ ↦ (log G+((k:ℝ)+1)*log (t-a))-(log H+((l:ℝ)+1)*log (t-b))
  have next {u v : ℝ} (lt : u<v) (lower : x≤u) (p : F u=0) (q : F v=0) :
      ∃ t∈Ioo u v,L t=0 ∧ G*(t-a)^(k+1)=H*(t-b)^(l+1) := by
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_zero lt continuous.continuousOn (p.trans q.symm)
        (fun t _ ↦ slope t)
    have pa : 0<t-a := by linarith [ht.1]
    have pb : 0<t-b := by linarith [ht.1]
    have eq := sub_eq_zero.mp e; have logs := congrArg log eq
    rw [log_mul gp.ne' (pow_ne_zero _ pa.ne'),log_mul hp.ne' (pow_ne_zero _
        pb.ne'),log_pow,log_pow] at logs
    push_cast at logs; exact ⟨t,ht,sub_eq_zero.mpr logs,eq⟩
  obtain ⟨p,pin,pz,pg⟩ := next xy le_rfl (val x (by simp)) (val y (by simp))
  obtain ⟨q,qin,qz,_⟩ := next yz xy.le (val y (by simp)) (val z (by simp))
  obtain ⟨r,rin,rz,_⟩ := next zw (xy.trans yz).le (val z (by simp)) (val w (by simp))
  have ds (t : ℝ) (ht : x<t) : HasDerivAt L ((((k:ℝ)+1)/(t-a))-(((l:ℝ)+1)/(t-b))) t := by
    have u := (((hasDerivAt_id t).sub_const a).log (by dsimp; linarith)).const_mul ((k:ℝ)+1)
    have v := (((hasDerivAt_id t).sub_const b).log (by dsimp; linarith)).const_mul ((l:ℝ)+1)
    convert (u.const_add (log G)).sub (v.const_add (log H)) using 1
    · rfl
    · simp [div_eq_mul_inv]
  have cross {u v : ℝ} (xu : x<u) (uv : u<v) (lu : L u=0) (lv : L v=0) :
      ∃ t∈Ioo u v, ((k:ℝ)+1)*(t-b)=((l:ℝ)+1)*(t-a) := by
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_zero uv
      (fun t m ↦ (ds t (xu.trans_le m.1)).continuousAt.continuousWithinAt) (lu.trans lv.symm)
      (fun t m ↦ ds t (xu.trans m.1))
    exact ⟨t,ht,(div_eq_div_iff (by linarith [ht.1]) (by linarith [ht.1])).mp (sub_eq_zero.mp e)⟩
  obtain ⟨s,si,one⟩ := cross pin.1 (pin.2.trans qin.1) pz qz
  obtain ⟨t,ti,two⟩ := cross (xy.trans qin.1) (qin.2.trans rin.1) qz rz
  have st := si.2.trans ti.1
  have prod : ((k:ℝ)-(l:ℝ))*(s-t)=0 := by linear_combination one-two
  have kl : k=l := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr st.ne))
  subst l
  have ab : a=b := by
    have e := mul_left_cancel₀ (show (k:ℝ)+1≠0 by positivity) one
    linarith
  subst b; have gh := mul_right_cancel₀ (pow_ne_zero (k+1) (show p-a≠0 by linarith [pin.1])) pg
  change g*((k:ℝ)+2)=h*((k:ℝ)+2) at gh
  have equal := mul_right_cancel₀ (show (k:ℝ)+2≠0 by positivity) gh
  subst h; exact ⟨rfl,rfl,add_right_cancel (read x (by simp)),rfl⟩

end MathlibExt.Probability.BlindUnanimityCalibrationKnots
