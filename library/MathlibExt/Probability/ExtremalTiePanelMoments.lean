/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Sharp tie mass with two count moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, voting and repetition, pp. 22–23. Vadhan discusses independent repetitions and majority
decisions. The fixed-moment extremum for possibly dependent votes is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ExtremalTiePanelMoments
open Finset

/-- **Mass and first two moments of the centered yes count.** In a panel of $2N$
votes the yes count minus $N$ is an integer in $[-N,N]$. We impose no independence:
any law on this grid can be lifted by choosing a count first and then a vote pattern
of that count. The second parameter is a raw second moment, not a variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, voting and repetition, pp. 22–23. Vadhan discusses voting over repeated trials. The
finitely supported vote-margin moment class is defined here. -/
def law (N : ℤ) (m v : ℝ) (p : ℤ → ℝ) :=
  let S := Icc (-N) N
  (∀ x∈S,0≤p x) ∧ (∑ x∈S,p x)=1 ∧ (∑ x∈S,p x*x)=m ∧ (∑ x∈S,p x*(x:ℝ)^2)=v

/-- **The largest tie probability has an endpoint and a consecutive-count regime.**
A feasible count law on the symmetric integer grid has positive mean $m$ and second
moment $v$. When $Nm\le v$, the two nonzero support sites of an extremizer can be
chosen as $-N,N$. Otherwise use $j=\lfloor v/m\rfloor$ and $j+1$. In both regimes
the displayed barycentric masses are nonnegative and the residual at zero is the
maximum among all feasible laws. Zero-mass support sites are permitted at a boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, voting and repetition, pp. 22–23. Vadhan studies majority amplification. The sharp
fixed-moment tie extremum for arbitrary count laws and its change of support are derived here. -/
theorem maximum (N : ℤ) (m v : ℝ) (size : 0 < N) (pm : 0 < m) (possible : ∃ p, law N m v p) :
    let j := ⌊v/m⌋; let wide := (N:ℝ)*m≤v
    let u : ℤ := if wide then -N else j; let w : ℤ := if wide then N else j+1
    let A := ((w:ℝ)*m-v)/((u:ℝ)*(w-u)); let B := (v-u*m)/((w:ℝ)*(w-u))
    0≤A ∧ 0≤B ∧ IsGreatest {z | ∃ p,law N m v p ∧ p 0=z} (1-A-B) := by
  intro j wide u w A B; let S := Icc (-N) N; have pN : (0:ℝ)<N := by exact_mod_cast size
  have zero : (0:ℤ)∈S := mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨p0,h0⟩ := possible; obtain ⟨nn,total0,M,V⟩ := h0
  have vm : m≤v := by
    rw [←M,←V]; apply sum_le_sum; intro x hx; apply mul_le_mul_of_nonneg_left _ (nn x hx)
    have q : 0≤x*(x-1) := by
      by_cases l : 0<x
      · exact mul_nonneg l.le (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact_mod_cast (show x≤x^2 by nlinarith only [q])
  have fl := Int.floor_le (v/m); have fu := Int.lt_floor_add_one (v/m)
  have floor1 : (1:ℤ)≤j := Int.le_floor.mpr (by rw [le_div_iff₀ pm]; simpa using vm)
  have order : u∈S ∧ w∈S ∧ u≠0 ∧ w≠0 ∧ u<w := by
    by_cases h : wide
    · simp only [u,w,ite_eq_left h,S,mem_Icc]; omega
    · have lt : j<N := Int.floor_lt.mpr ((div_lt_iff₀ pm).mpr (lt_of_not_ge h))
      simp only [u,w,ite_eq_right h,S,mem_Icc]; omega
  obtain ⟨us,ws,nu,nw,uw⟩ := order; have pu : (u:ℝ)≠0 := by exact_mod_cast nu
  have pw : (w:ℝ)≠0 := by exact_mod_cast nw
  have dw : (0:ℝ)<w-u := by exact_mod_cast sub_pos.mpr uw
  have means : A*u+B*w=m ∧ A*(u:ℝ)^2+B*(w:ℝ)^2=v := by
    dsimp only [A,B]; constructor <;> field_simp [dw.ne'] <;> ring
  have ab : 0≤A ∧ 0≤B := by
    by_cases h : wide
    · change (N:ℝ)*m≤v at h; dsimp only [A,B,u,w]
      rw [ite_eq_left (show wide from h),ite_eq_left (show wide from h)]; push_cast
      exact ⟨div_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
        div_nonneg (by nlinarith only [vm,pm,mul_pos pN pm]) (mul_nonneg pN.le (by linarith))⟩
    · have U : u=j := ite_eq_right h; have W : w=j+1 := ite_eq_right h
      have lo : (j:ℝ)*m≤v := (le_div_iff₀ pm).mp fl
      have hi : v<((j:ℝ)+1)*m := (div_lt_iff₀ pm).mp fu
      have pj : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
      dsimp only [A,B]; rw [U,W]; push_cast; constructor <;> apply div_nonneg <;> nlinarith
  have upper p (ok : law N m v p) : p 0≤1-A-B := by
    obtain ⟨pos,mass,m1,m2⟩ := ok
    change (∑ x∈S,p x)=1 at mass; change (∑ x∈S,p x*x)=m at m1
    change (∑ x∈S,p x*(x:ℝ)^2)=v at m2
    let H := fun x : ℤ ↦ ((x:ℝ)-u)*(x-w)
    have test x (hx : x∈S) : (if x=0 then (1:ℝ) else 0)≤H x/(u*w) := by
      by_cases z : x=0
      · subst x; dsimp [H]; simp [pu,pw]
      · rw [ite_eq_right z]; by_cases h : wide
        · have U : u= -N := ite_eq_left h; have W : w=N := ite_eq_left h
          obtain ⟨a,b⟩ := mem_Icc.mp hx; dsimp [H]; rw [U,W]; push_cast
          apply div_nonneg_of_nonpos
          · apply mul_nonpos_of_nonneg_of_nonpos <;> exact_mod_cast (by omega : _)
          · nlinarith only [sq_nonneg (N:ℝ)]
        · have U : u=j := ite_eq_right h; have W : w=j+1 := ite_eq_right h
          dsimp only [H]; rw [U,W]; push_cast; apply div_nonneg
          · by_cases l : x≤j
            · apply mul_nonneg_of_nonpos_of_nonpos <;> exact_mod_cast (by omega : _)
            · apply mul_nonneg <;> exact_mod_cast (by omega : _)
          · exact_mod_cast (show 0≤j*(j+1) by positivity)
    have s := sum_le_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (test x hx) (pos x hx))
    have l : (∑ x∈S,p x*(if x=0 then (1:ℝ) else 0))=p 0 := by simp [mul_ite,zero]
    have r : (∑ x∈S,p x*(H x/(u*w)))=(v-((u:ℝ)+w)*m+u*w)/(u*w) := by
      have ex x : p x*(H x/(u*w))=(p x*(x:ℝ)^2-((u:ℝ)+w)*(p x*x)+(u*w)*p x)/(u*w) := by
        dsimp [H]; ring
      simp only [ex,←sum_div,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,m1,m2,mul_one]
    have r2 : (v-((u:ℝ)+w)*m+u*w)/(u*w)=1-A-B := by
      apply (div_eq_iff (mul_ne_zero pu pw)).mpr; linear_combination -means.2+((u:ℝ)+w)*means.1
    rw [l,r,r2] at s; exact s
  have nonneg := (nn 0 zero).trans (upper p0 ⟨nn,total0,M,V⟩)
  let atom := fun (i : ℤ) (z : ℝ) x ↦ if x=i then z else 0
  let P := fun x ↦ atom 0 (1-A-B) x+atom u A x+atom w B x
  have formula (f : ℤ → ℝ) : (∑ x∈S,P x*f x)=(1-A-B)*f 0+A*f u+B*f w := by
    simp [P,atom,add_mul,ite_mul,sum_add_distrib,zero,us,ws]
  refine ⟨ab.1,ab.2,⟨P,?_,?_⟩,fun z ⟨p,h,eq⟩ ↦ eq ▸ upper p h⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro x _; dsimp only [P,atom]; split_ifs <;> linarith
    · have eq := formula (fun _ ↦ 1); simp only [mul_one] at eq
      change (∑ x∈S,P x)=1; linarith only [eq]
    · simpa using (formula (fun x ↦ (x:ℝ))).trans (by simpa using means.1)
    · simpa using (formula (fun x ↦ (x:ℝ)^2)).trans (by simpa using means.2)
  · simp [P,atom,Ne.symm nu,Ne.symm nw]

end MathlibExt.Probability.ExtremalTiePanelMoments
