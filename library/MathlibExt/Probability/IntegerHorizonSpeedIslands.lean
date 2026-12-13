/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Disconnected speed fits for integer horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan iterates a walk over a sequence of steps. The scalar survival model here
hides the integer number of steps from both clocks.
-/

@[expose] public section
namespace MathlibExt.Probability.IntegerHorizonSpeedIslands
open Finset

/-- **Two survival moments of a bounded unknown age distribution.**
A finite list of nonnegative masses sums to one on ages from zero through $K-1$. The value
$e^{-hr}$ at age $h$ has mean $m$ and variance $v$, so its second moment is $m^2+v$.
For the survival interpretation require $r≥0$: conditional on the sampled age $h$, the two
survival indicators are independent, each with probability $e^{-hr}$. Their joint survival
probability is the second moment. The age weights may vary between competing fits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan studies repeated transitions of a walk. In this scalar observation model
the number of transitions is bounded but not reported. -/
noncomputable def fits (K : ℕ) (r m v : ℝ) : Prop := ∃ l : List (Fin K × ℝ),
  (∀ z∈l,0≤z.2) ∧ (l.map Prod.snd).sum=1 ∧
    (l.map (fun z ↦ z.2*Real.exp (-(z.1.val:ℝ)*r))).sum=m ∧
    (l.map (fun z ↦ z.2*(Real.exp (-(z.1.val:ℝ)*r)-m)^2)).sum=v

private theorem positiveFloor {I : Type*} [Finite I] [Nonempty I] (f : I → ℝ) (p : ∀ i, 0 < f i) :
    ∃ g>0,∀ i,g≤f i := by
  let _ := Fintype.ofFinite I
  obtain ⟨i,_,h⟩ := exists_min_image univ f univ_nonempty; exact ⟨f i,p i,fun j ↦ h j (mem_univ _)⟩

/-- **Positive variance need not connect any of the neighboring speed fits.**
For any $n$ use the same integer age menu zero through $n+2$ and the fixed
mean $e^{-1}$. There is a single strictly positive survival variance that is
compatible at every reciprocal-integer rate $1/(i+1)$ for $0\le i\le n$.
No age law at any intermediate reciprocal-half-integer rate $2/(2i+3)$ in
the displayed list has those two moments. The last forbidden rate is below
the last fitted one. All allowed fits are actual distributions, not signed
solutions, and neither the mean nor the variance is retuned between rates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan follows a walk for a specified number of steps. The disconnections here
arise from uncertainty in that integer horizon with two survival moments fixed. -/
theorem islands (n : ℕ) : ∃ v>0,∀ i : Fin (n+1),
    fits (n+3) (1/((i.val:ℝ)+1)) (Real.exp (-1)) v ∧
      ¬fits (n+3) (2/(2*(i.val:ℝ)+3)) (Real.exp (-1)) v := by
  let m := Real.exp (-1); have lm : m<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let r := fun i : Fin (n+1) ↦ 1/((i.val:ℝ)+1)
  let s := fun i : Fin (n+1) ↦ 2/(2*(i.val:ℝ)+3)
  let x := fun i ↦ Real.exp (-((n:ℝ)+2)*r i)
  have low (i : Fin (n+1)) : x i<m := by
    apply Real.exp_lt_exp.mpr; dsimp only [r]; have d : 0<(i.val:ℝ)+1 := by positivity
    have gap : (i.val:ℝ)≤n := by exact_mod_cast (show i.val≤n by omega)
    rw [mul_one_div]; apply (div_lt_iff₀ d).mpr; linarith only [gap]
  obtain ⟨g,pg,hg⟩ := positiveFloor (fun i ↦ (1-m)*(m-x i)) (fun i ↦ mul_pos (sub_pos.mpr lm)
      (sub_pos.mpr (low i)))
  let dist := fun z : Fin (n+1) × Fin (n+3) ↦ (Real.exp (-(z.2.val:ℝ)*s z.1)-m)^2
  have nz (z : Fin (n+1) × Fin (n+3)) : 0<dist z := by
    apply sq_pos_of_ne_zero; intro eq; have e := Real.exp_injective (sub_eq_zero.mp eq)
    dsimp only [s] at e; have dn : 2*(z.1.val:ℝ)+3≠0 := by positivity
    field_simp [dn] at e; have h : (2:ℝ)*z.2.val=2*z.1.val+3 := by linarith only [e]
    have k : 2*z.2.val=2*z.1.val+3 := by exact_mod_cast h
    omega
  obtain ⟨f,pf,hf⟩ := positiveFloor dist nz
  let v := min f g/2; have pv : 0<v := div_pos (lt_min pf pg) (by norm_num)
  have vf : v<f := by dsimp [v]; linarith only [min_le_left f g,pf]
  have vg : v≤g := by dsimp [v]; linarith only [min_le_right f g,pg]
  refine ⟨v,pv,fun i ↦ ⟨?_,?_⟩⟩
  · let lo : Fin (n+3) := ⟨n+2,by omega⟩; let mid : Fin (n+3) := ⟨i.val+1,by omega⟩
    let hi : Fin (n+3) := 0
    have hmid : Real.exp (-(mid.val:ℝ)*r i)=m := by
      congr 1; dsimp [mid,r]; push_cast; field_simp
    have hlo : Real.exp (-(lo.val:ℝ)*r i)=x i := by dsimp [lo,x]; push_cast; rfl
    let t := v/((1-m)*(m-x i)); let a := (1-m)/(1-x i); let b := (m-x i)/(1-x i)
    have den := sub_pos.mpr ((low i).trans lm)
    have cube := mul_pos (sub_pos.mpr lm) (sub_pos.mpr (low i))
    have pt : 0<t := div_pos pv cube; have t1 : t≤1 := (div_le_one cube).mpr (vg.trans (hg i))
    have pa : 0<a := div_pos (sub_pos.mpr lm) den
    have pb : 0<b := div_pos (sub_pos.mpr (low i)) den
    have ab : a+b=1 := by dsimp [a,b]; field_simp [den.ne']; ring
    have avg : a*x i+b=m := by dsimp [a,b]; field_simp [den.ne']; ring
    have var : a*(x i-m)^2+b*(1-m)^2=(1-m)*(m-x i) := by dsimp [a,b]; field_simp [den.ne']; ring
    have tv : t*((1-m)*(m-x i))=v := div_mul_cancel₀ _ cube.ne'
    refine ⟨[(lo,t*a),(hi,t*b),(mid,1-t)],?_,?_,?_,?_⟩
    · intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact (mul_pos pt pa).le
      · exact (mul_pos pt pb).le
      · exact sub_nonneg.mpr t1
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linear_combination t*ab
    · change t*a*Real.exp (-(lo.val:ℝ)*r i) +
        (t*b*Real.exp (-(hi.val:ℝ)*r i)+((1-t)*Real.exp (-(mid.val:ℝ)*r i)+0))=m
      rw [hlo,hmid]
      simp only [hi,Fin.val_zero,Nat.cast_zero,neg_zero,zero_mul,Real.exp_zero,mul_one]
      linear_combination t*avg
    · change t*a*(Real.exp (-(lo.val:ℝ)*r i)-m)^2 +
        (t*b*(Real.exp (-(hi.val:ℝ)*r i)-m)^2+((1-t)*(Real.exp (-(mid.val:ℝ)*r i)-m)^2+0))=v
      rw [hlo,hmid]
      simp only [hi,Fin.val_zero,Nat.cast_zero,neg_zero,zero_mul,Real.exp_zero]
      linear_combination t*var+tv
  · rintro ⟨l,pos,sum,_,moment⟩
    have bound (l : List (Fin (n+3) × ℝ)) (ok : ∀ z∈l,0≤z.2) :
        f*(l.map Prod.snd).sum≤(l.map (fun z ↦ z.2*dist (i,z.1))).sum := by
      induction l with
      | nil => simp
      | cons z l ih =>
        have g := mul_le_mul_of_nonneg_left (hf (i,z.1)) (ok z (by simp))
        have h := ih (fun v hv ↦ ok v (List.mem_cons_of_mem _ hv))
        simp only [List.map_cons,List.sum_cons]
        linarith only [g,h,mul_add f z.2 (l.map Prod.snd).sum,mul_comm f z.2]
    have h := bound l pos; rw [sum,mul_one] at h; exact vf.not_ge (h.trans_eq moment)

end MathlibExt.Probability.IntegerHorizonSpeedIslands
