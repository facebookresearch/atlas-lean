/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A hidden interval of switching persistences

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan follows a walk through powers of a transition kernel. This model runs the
sign multipliers under a second, stationary switching process.
-/

@[expose] public section
namespace MathlibExt.Probability.SwitchingIncrementLagPencil

/-- **Endpoint sign product and its centered regime companion at consecutive lags.**
For the probability model take $a,b>0$, $0<h<1$ and $m+a,m-b\in[-1,1]$. The offset
from the stationary mean $m$ is a stationary Markov chain on $a,-b$ with probabilities
$b/(a+b),a/(a+b)$. Given its current offset, the mean next offset is $h$ times that
offset. Conditional on the entire regime path, the signs are independent and each sign
has conditional mean $m$ plus the offset at its tick. The second register weights the
product so far by the next offset. Only the first register is observed in the endpoint
experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan analyzes a walk through repeated transitions. Here a second chain governs
the mean of each multiplicative sign increment. -/
noncomputable def lag (m a b h : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let z := lag m a b h n
           (m*z.1+z.2,h*(a*b*z.1+(m+a-b)*z.2))

private theorem recTwo (m a b h : ℝ) (n : ℕ) : (lag m a b h (n+2)).1=
    (m+h*(m+a-b))*(lag m a b h (n+1)).1-h*(m+a)*(m-b)*(lag m a b h n).1 := by
  simp only [lag]; ring

/-- **Consecutive sign products confine the hidden persistence to a sharp interval.**
Both fits have positive offset magnitudes and switching persistence strictly
between zero and one. Endpoint lags one, two and three decide all horizons.
Given a reference stationary mean strictly between minus and plus one and any
proposed interior persistence, some rival with conditional means in $[-1,1]$
matches every endpoint lag exactly when the two displayed lower bounds hold.
At that persistence the oriented positive offsets of a matching rival are
unique. The first statement also applies algebraically outside the sign range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan studies walk endpoints. This inverse describes all physically admissible
persistence changes without observing nonconsecutive increments. -/
theorem identify (m a b h M A B H : ℝ) (live : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B)
    (rates : h ∈ Set.Ioo (0 : ℝ) 1 ∧ H ∈ Set.Ioo (0 : ℝ) 1) :
    let eq := fun n ↦ (lag m a b h n).1=(lag M A B H n).1
    ((∀ n,eq n) ↔ eq 1 ∧ eq 2 ∧ eq 3) ∧
      (m∈Set.Ioo (-1:ℝ) 1 → ∃ u w : ℝ,0<u ∧ 0<w ∧
        (∀ n,(lag m a b h n).1=(lag m u w H n).1) ∧
        (∀ A B : ℝ,0<A → 0<B → (∀ n,(lag m a b h n).1=(lag m A B H n).1) → A=u ∧ B=w) ∧
        ((u≤1-m ∧ w≤1+m) ↔ h*((1-m)*(m+a-b)+a*b)≤H*(1-m) ∧ h*(a*b-(1+m)*(m+a-b))≤H*(1+m))) := by
  intro eq
  have invariants (M A B H : ℝ) (e1 : (lag m a b h 1).1=(lag M A B H 1).1)
      (e2 : (lag m a b h 2).1=(lag M A B H 2).1)
      (e3 : (lag m a b h 3).1=(lag M A B H 3).1) :
      m=M ∧ h*a*b=H*A*B ∧ m+h*(m+a-b)=M+H*(M+A-B) ∧ h*(m+a)*(m-b)=H*(M+A)*(M-B) := by
    have em : m=M := by simpa [eq,lag] using e1
    subst M; have s := e2; dsimp [lag] at s
    have v : h*a*b=H*A*B := by linear_combination s
    let f := lag m a b h; let F := lag m A B H
    let u := m+h*(m+a-b); let U := m+H*(m+A-B)
    let d := h*(m+a)*(m-b); let D := H*(m+A)*(m-B)
    have rm : d-D=(u-U)*m := by dsimp [d,D,u,U]; linear_combination -v
    have c := recTwo m a b h 1; have C := recTwo m A B H 1
    change (f 3).1=u*(f 2).1-d*(f 1).1 at c
    change (F 3).1=U*(F 2).1-D*(F 1).1 at C
    change (f 3).1=(F 3).1 at e3; change (f 2).1=(F 2).1 at e2
    have l : (f 1).1=m := by simp [f,lag]
    have L : (F 1).1=m := by simp [F,lag]
    have n : (f 2).1-m^2=h*a*b := by dsimp [f,lag]; ring
    have ueq : u=U := by
      apply mul_right_cancel₀ (mul_pos (mul_pos rates.1.1 live.1) live.2.1).ne'
      rw [l] at c; rw [L,←e2,←e3] at C
      linear_combination C-c+m*rm-(u-U)*n
    exact ⟨rfl,v,ueq,by rw [ueq,sub_self,zero_mul] at rm; exact sub_eq_zero.mp rm⟩
  have criterion (M A B H : ℝ) (pa : 0<A) (pb : 0<B) (ph : 0<H) :
      (∀ n,(lag m a b h n).1=(lag M A B H n).1) ↔
      m=M ∧ h*a*b=H*A*B ∧ h*(m+a-b)=H*(M+A-B) := by
    constructor
    · intro all; obtain ⟨hm,v,u,_⟩ := invariants M A B H (all 1) (all 2) (all 3)
      exact ⟨hm,v,by linarith only [hm,u]⟩
    · rintro ⟨rfl,v,u⟩
      have det : h*(m+a)*(m-b)=H*(m+A)*(m-B) := by linear_combination m*u-v
      have pair n : (lag m a b h n).1=(lag m A B H n).1 ∧ (lag m a b h (n+1)).1=(lag m A B H
          (n+1)).1 := by
        induction n with
        | zero => simp [lag]
        | succ n ih => refine ⟨ih.2,?_⟩; rw [recTwo,recTwo m A,u,det,ih.1,ih.2]
      exact fun n ↦ (pair n).1
  constructor
  · refine ⟨fun all ↦ ⟨all _,all _,all _⟩,?_⟩; rintro ⟨l,s,c⟩
    obtain ⟨e,v,u,_⟩ := invariants M A B H l s c
    exact (criterion M A B H live.2.2.1 live.2.2.2 rates.2.1).mpr ⟨e,v,by linarith only [e,u]⟩
  · intro bounds; let d := h*(m+a-b)/H-m; let v := h*a*b/H
    have vd : 0<v := div_pos (mul_pos (mul_pos rates.1.1 live.1) live.2.1) rates.2.1
    have hd : H*(m+d)=h*(m+a-b) := by dsimp [d]; field_simp [rates.2.1.ne']; ring
    have hv : H*v=h*a*b := by dsimp [v]; field_simp [rates.2.1.ne']
    let z := Real.sqrt (d^2+4*v); have pz : 0<z := Real.sqrt_pos.mpr (by positivity)
    have zz : z^2=d^2+4*v := Real.sq_sqrt (by positivity)
    let u := (z+d)/2; let w := (z-d)/2
    have pu : 0<u := by dsimp [u]; nlinarith only [zz,vd,pz,sq_nonneg (z+d)]
    have pw : 0<w := by dsimp [w]; nlinarith only [zz,vd,pz,sq_nonneg (z-d)]
    have uv : u*w=v := by dsimp [u,w]; linear_combination zz/4
    have du : u-w=d := by dsimp [u,w]; ring
    have all := (criterion m u w H pu pw rates.2.1).mpr
      ⟨rfl,by linear_combination -hv-H*uv,by linear_combination -hd-H*du⟩
    have uniq (A B : ℝ) (pA : 0<A) (pB : 0<B) (fit : ∀ n,(lag m a b h n).1=(lag m A B H n).1) :
        A=u ∧ B=w := by
      obtain ⟨_,p,q⟩ := (criterion m A B H pA pB rates.2.1).mp fit
      have pr : A*B=v := by apply mul_left_cancel₀ rates.2.1.ne'; linear_combination -p-hv
      have dif : A-B=d := by apply mul_left_cancel₀ rates.2.1.ne'; linear_combination -q-hd
      have same : A=u := by
        apply mul_right_cancel₀ (add_pos pA pw).ne'
        linear_combination pr-uv+A*(dif-du)
      exact ⟨same,by linarith only [same,dif,du]⟩
    refine ⟨u,w,pu,pw,all,uniq,?_⟩
    have f : H*((1-m)-u)*((1-m)+w)=H*(1-m)-h*((1-m)*(m+a-b)+a*b) := by
      linear_combination -(1-m)*(hd+H*du)-hv-H*uv
    have g : H*((1+m)-w)*((1+m)+u)=H*(1+m)-h*(a*b-(1+m)*(m+a-b)) := by
      linear_combination (1+m)*(hd+H*du)-hv-H*uv
    have posf : 0<H*((1-m)+w) := mul_pos rates.2.1 (by linarith [bounds.2])
    have posg : 0<H*((1+m)+u) := mul_pos rates.2.1 (by linarith [bounds.1])
    constructor
    · rintro ⟨up,low⟩; constructor
      · nlinarith only [f,mul_nonneg (sub_nonneg.mpr up) posf.le]
      · nlinarith only [g,mul_nonneg (sub_nonneg.mpr low) posg.le]
    · rintro ⟨up,low⟩; constructor
      · by_contra! bad; nlinarith only [f,up,mul_pos (sub_pos.mpr bad) posf]
      · by_contra! bad; nlinarith only [g,low,mul_pos (sub_pos.mpr bad) posg]

end MathlibExt.Probability.SwitchingIncrementLagPencil
