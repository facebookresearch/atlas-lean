/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Noisy window tests of a circular error location

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word discrepancies, pp. 132–134. Vadhan compares transmitted and received words by
coordinate. The two-width location audit and unknown detector calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.NeighboringWidthNoisyRingAudit
open Finset

/-- **Positive response probability for a window on a circular word.** Exactly one
site has an error, with location masses $p$. The detector has false-positive level $f$ and
gain $g$ over that level on a hit. For a genuine window the width does not exceed the ring size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word discrepancies, pp. 132–134. Vadhan models errors by indexed disagreements. The
noisy circular location test is defined here. -/
noncomputable def readout {n : ℕ} (p : ZMod n → ℝ) (f g : ℝ) (w : ℕ) (i : ZMod n) :=
  f+g*∑ t ∈ range w,p (i+(t:ZMod n))

/-- **Two adjacent window widths calibrate unknown response levels and error locations.**
Use every start on a nonempty ring, a width strictly below the ring size, and the next
width. The location law has total one and the response gain is positive. Summing paired
reading differences gives the gain without knowing the location probabilities. Shifting
those differences back recovers every mass, and the lower-width average gives the false
positive level. One width need not distinguish two valid detectors, even at a uniform law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed word discrepancies, pp. 132–134. Vadhan describes corrupted coordinates. The
two-width location and detector reconstruction is proved here. -/
theorem identify {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (norm : (∑ i, p i) = 1) (f g : ℝ)
    (gain : 0 < g) (w : ℕ) (width : w < n) :
    let A := readout p f g w; let B := readout p f g (w+1)
    let G := ∑ i,(B i-A i); let q := fun i ↦ (B (i-w)-A (i-w))/G
    let F := ((∑ i,A i)-G*w)/n
    G=g ∧ q=p ∧ F=f ∧
      (∀ r : ZMod n → ℝ,(∑ i,r i)=1 → ∀ a b : ℝ,0 < b →
        readout r a b w=A → readout r a b (w+1)=B → r=p ∧ a=f ∧ b=g) ∧
      ((w : ℝ) > 0 → ∀ i : ZMod n,
        readout (fun _ ↦ (n:ℝ)⁻¹) 0 (1/2) w i=
          readout (fun _ ↦ (n:ℝ)⁻¹) ((w:ℝ)/(4*n)) (1/4) w i) := by
  classical
  intro A B G q F
  have form (p : ZMod n → ℝ) (norm : (∑ i,p i)=1) (f g : ℝ) :
      (∀ i,readout p f g (w+1) i-readout p f g w i=g*p (i+w)) ∧
      (∑ i,readout p f g w i)=(n:ℝ)*f+g*w := by
    constructor
    · intro i; dsimp [readout]; rw [sum_range_succ]; ring
    · dsimp only [readout]; rw [sum_add_distrib,← mul_sum,sum_comm]
      have shift t : (∑ i : ZMod n,p (i+(t:ZMod n)))=1 :=
        (Equiv.sum_comp (Equiv.addRight _) p).trans norm
      simp [shift,ZMod.card]
  obtain ⟨delta,pooled⟩ := form p norm f g
  have nn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  have sumD (p : ZMod n → ℝ) (norm : (∑ i,p i)=1) (f g : ℝ) :
      (∑ i,(readout p f g (w+1) i-readout p f g w i))=g := by
    simp_rw [(form p norm f g).1,← mul_sum]
    have shift : (∑ i : ZMod n,p (i+w))=1 := (Equiv.sum_comp (Equiv.addRight _) p).trans norm
    rw [shift,mul_one]
  have Gg : G=g := sumD p norm f g
  have qp : q=p := by
    funext i; dsimp only [q]; change (readout p f g (w+1) _-readout p f g w _)/G=_
    rw [Gg,delta,sub_add_cancel,mul_div_cancel_left₀ _ gain.ne']
  have Ff : F=f := by dsimp only [F,A]; rw [pooled,Gg]; field_simp [nn]; ring
  refine ⟨Gg,qp,Ff,?_,?_⟩
  · intro r norm' a b pos same next; have bg := sumD r norm' a b; rw [same,next] at bg
    have bg' := bg.symm.trans Gg; have ds := (form r norm' a b).1
    rw [same,next,bg'] at ds; have rp : r=p := by
      funext i; rw [← qp]; dsimp only [q]; rw [Gg,ds,sub_add_cancel,mul_div_cancel_left₀ _ gain.ne']
    have H := (form r norm' a b).2; rw [same,bg'] at H
    refine ⟨rp,?_,bg'⟩; apply mul_left_cancel₀ nn; linear_combination pooled-H
  · intro _ i; dsimp [readout]; simp [nsmul_eq_mul]; field_simp [nn]; ring

end MathlibExt.InformationTheory.NeighboringWidthNoisyRingAudit
