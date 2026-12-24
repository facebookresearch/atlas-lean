/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Directional error of pooling before collision conditioning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares event probabilities of finite laws.
The extremal displacement caused by reordering two sampling operations is local.
-/

@[expose] public section

namespace MathlibExt.Probability.CollisionPoolingDisplacement
open Finset

/-- **Collision mass before or after names are pooled.**
A row is a coarse name, and the $n$ columns are its fine labels. For two independent
draws, fine agreement in that row has mass given by its squared cell masses. If names
are first pooled, two draws need only land in the same row, and its whole mass is squared
instead. Sum over the supplied rows. Unnormalized input weights give unnormalized
collision masses; their common scale cancels in conditional event probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan discusses independent samples and
comparisons of events. These two collision surveys are defined here. -/
def collision {I : Type*} [Fintype I] {n : ℕ} (pooled : Bool) (p : I → Fin n → ℝ) :=
  if pooled then ∑ i,(∑ j,p i j)^2 else ∑ i,∑ j,(p i j)^2

private theorem squeeze {I : Type*} [Fintype I] {n : ℕ} (p : I → Fin n → ℝ) (pos : ∀ i j, 0 ≤ p
    i j) :
    0≤collision false p ∧ collision false p≤collision true p ∧
      collision true p≤(n:ℝ)*collision false p := by
  simp only [collision,Bool.false_eq_true,ite_false,ite_true]; rw [mul_sum]
  exact ⟨sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ sq_nonneg _)),
    sum_le_sum (fun i _ ↦ sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ pos i j)),
    sum_le_sum (fun i _ ↦ by simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := p i)))⟩

private theorem price {a b x y s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (lim : x ≤ s ^ 2 * a) (alive : 0 < a + b) (hs : 1 < s) :
    x/(x+y)-a/(a+b)≤(s-1)/(s+1) := by
  have pxy : 0<x+y := by linarith
  have ps : 0<s+1 := by linarith
  have xb : x*b≤s^2*a*b := mul_le_mul_of_nonneg_right lim hb
  have ay : a*b≤a*y := mul_le_mul_of_nonneg_left hy ha
  have root : (s-1)*(s^2*a+b)*(a+b)-(s+1)*(s^2*a*b-a*b) = (s-1)*(s*a-b)^2 := by ring
  have corner : (s^2*a*b-a*b)*(s+1)≤(s-1)*((s^2*a+b)*(a+b)) := by
    nlinarith only [root,mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (s*a-b))]
  by_cases z : a=0
  · subst a
    have ex : x=0 := le_antisymm (by simpa using lim) hx
    rw [ex,zero_div,zero_div,sub_zero]; exact div_nonneg (by linarith) ps.le
  have den : 0<s^2*a+b := by
    nlinarith only [pxy,lim,hy,alive,ha,hb,mul_pos (sq_pos_of_pos (show 0<s by linarith))
        (lt_of_le_of_ne ha (Ne.symm z))]
  have step : x/(x+y)≤(s^2*a)/(s^2*a+b) := (div_le_div_iff₀ pxy den).2 (by
    nlinarith only [xb,mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg s) ha)])
  apply le_trans (sub_le_sub_right step _)
  rw [div_sub_div _ _ den.ne' alive.ne',div_le_div_iff₀ (mul_pos den alive) ps]
  linarith only [corner]

/-- **Pooling names before a collision test has a sharp directional error fixed by one side.**
Fix a nonempty set of marked rows and a nonempty set of unmarked rows. Each marked row
contains $n≥2$ fine labels; each unmarked row has $m≥1$, possibly far more. Compare
the chance of a marked row among accepted pairs when a collision is tested after pooling
rather than before. Over all nonnegative input weights of positive collision mass the
greatest increase is $(\sqrt n-1)/(\sqrt n+1)$ and is attained. In particular the
number of unmarked fine labels does not enter this *directional* price. Zero cell
weights are allowed, and one common input law must underlie both surveys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference using event
probabilities. The price of exchanging a pooling operation with collision conditioning is derived
here. -/
theorem worst {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) :
    let ok := fun (p : I → Fin n → ℝ) (q : J → Fin m → ℝ) ↦
      (∀ i j,0≤p i j) ∧ (∀ i j,0≤q i j) ∧ 0<collision false p+collision false q
    let gain := fun (p : I → Fin n → ℝ) (q : J → Fin m → ℝ) ↦
      collision true p/(collision true p+collision true q) -
        collision false p/(collision false p+collision false q)
    let s := Real.sqrt n
    (∀ p q,ok p q → gain p q≤(s-1)/(s+1)) ∧ ∃ p q,ok p q ∧ gain p q=(s-1)/(s+1) := by
  classical
  intro ok gain s
  have sn : s^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have big : 1<s := by
    have b : (2:ℝ)≤n := by exact_mod_cast hn
    have sp : 0≤s := Real.sqrt_nonneg _
    nlinarith only [b,sn,sp,sq_nonneg (s-1)]
  constructor
  · rintro p q ⟨np,nq,total⟩; obtain ⟨a,x,y⟩ := squeeze p np; obtain ⟨b,z,_⟩ := squeeze q nq
    exact price a b x z (sn ▸ y) total big
  · let i : I := Classical.choice inferInstance; let j : J := Classical.choice inferInstance
    let v : Fin m := ⟨0,hm⟩; let a := (n:ℝ); let t := Real.sqrt (a*s)
    have ap : 0<a := by dsimp [a]; exact_mod_cast (show 0<n by omega)
    have tt : t^2=a*s := Real.sq_sqrt (mul_nonneg ap.le (by linarith))
    let p := fun (u : I) (_ : Fin n) ↦ if u=i then (1:ℝ) else 0
    let q := fun (l : J) (k : Fin m) ↦ if l=j ∧ k=v then t else 0
    have pu : collision true p=a^2 := by simp [collision,p,a,ite_pow]
    have pf : collision false p=a := by simp [collision,p,a,ite_pow]
    have each (l : J) : ∑ k,q l k=if l=j then t else 0 := by by_cases h : l=j <;> simp [q,h]
    have each2 (l : J) : ∑ k,(q l k)^2=if l=j then t^2 else 0 := by
      by_cases h : l=j <;> simp [q,h,ite_pow]
    have qu : collision true q=a*s := by simp [collision,each,ite_pow,tt]
    have qf : collision false q=a*s := by simp [collision,each2,tt]
    refine ⟨p,q,⟨fun u k ↦ by dsimp [p]; split_ifs <;> norm_num,
      fun l k ↦ by dsimp [q]; split_ifs <;> positivity,?_⟩,?_⟩
    · rw [pf,qf]; positivity
    · dsimp only [gain]; rw [pu,pf,qu,qf]; change s^2=a at sn; rw [←sn]; field_simp; ring

end MathlibExt.Probability.CollisionPoolingDisplacement
