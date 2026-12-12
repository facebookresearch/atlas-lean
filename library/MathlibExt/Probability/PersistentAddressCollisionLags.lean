/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two-key collisions after independent address refreshes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions, pp. 66–67; §3.5.4, variance, pp. 68–69. Vadhan uses collision probabilities
and expands second moments. The persistent address process and its finite-lag inverse are
developed here.
-/

@[expose] public section
namespace MathlibExt.Probability.PersistentAddressCollisionLags
open Finset

/-- **Two-time collision mass under independent retention of each address.** Let $s$
be the one-time collision chance and $t$ the chance of a triple match of independent draws.
At a specified lag let $x$ be a key's retention probability. Both keys retained gives joint
mass $s$; just one retained gives $t$; two fresh independent addresses give $s^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions, pp. 66–67; §3.5.4, variance, pp. 68–69. Vadhan counts bucket collisions. This
two-time readout for independently refreshed addresses is defined here. -/
def joint (s t x : ℝ) := x^2*s+2*x*(1-x)*t+(1-x)^2*s^2

/-- **Three positive lags separate address persistence from the third occupancy moment.**
Start two independent keys in the same categorical law. At each step, independently across keys
and time and of prior addresses, retain each address with common probability $r\in(0,1)$ and
otherwise redraw independently from the original law. Assume both
coefficients $2(t-s^2)$ and $s-2t+s^2$ are nonzero. With the one-time collision rate known,
joint two-time measurements at lags zero through three identify the persistence and $t$.
A determinant ratio gives the cube of the persistence; one linear contrast then gives $t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions, pp. 66–67; §3.5.4, variance, pp. 68–69. Vadhan relates second moments to
collision behavior. The independent-refresh lag decomposition and parameter recovery are proved
here. -/
theorem identify {I : Type*} [Fintype I] (p : I → ℝ)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let s := ∑ i,(p i)^2; let t := ∑ i,(p i)^3
    let A := 2*(t-s^2); let B := s-2*t+s^2
    let H := fun k : ℕ ↦ joint s t (r^k)-s^2
    (∀ x : ℝ,(∑ i,(p i)^2*(x^2+2*x*(1-x)*p i+(1-x)^2*s))=joint s t x) ∧
      (∀ k,H k=A*r^k+B*(r^k)^2) ∧ (A≠0 → B≠0 →
        (H 1*H 3-(H 2)^2)/(H 0*H 2-(H 1)^2)=r^3 ∧
        (H 1-r^2*H 0)/(r-r^2)=A ∧
        ∀ u z : ℝ,u∈Set.Ioo (0:ℝ) 1 →
          (∀ k,k ≤ 3 → joint s z (u^k)-s^2=H k) → u=r ∧ z=t) := by
  intro s t A B H
  have expand (x : ℝ) : joint s t x-s^2=A*x+B*x^2 := by dsimp [joint,A,B]; ring
  have det (a b u : ℝ) : let h := fun k : ℕ ↦ a*u^k+b*(u^k)^2
      h 0*h 2-(h 1)^2=a*b*u^2*(1-u)^2 ∧ h 1*h 3-(h 2)^2=u^3*(h 0*h 2-(h 1)^2) := by
    intro h; constructor <;> dsimp [h] <;> ring
  refine ⟨?_,fun k ↦ expand _,?_⟩
  · intro x; have term i : (p i)^2*(x^2+2*x*(1-x)*p i+(1-x)^2*s)=
        x^2*(p i)^2+(2*x*(1-x))*(p i)^3+((1-x)^2*s)*(p i)^2 := by ring
    simp_rw [term,sum_add_distrib,← mul_sum]; change x^2*s+2*x*(1-x)*t+(1-x)^2*s*s=joint s t x
    dsimp [joint]; ring
  · intro ha hb; have h k : H k=A*r^k+B*(r^k)^2 := expand _
    have d := det A B r; dsimp only at d; simp_rw [← h] at d
    have nz : H 0*H 2-(H 1)^2≠0 := by
      rw [d.1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hr.1.ne'))
        (pow_ne_zero _ (sub_pos.mpr hr.2).ne')
    have rr : r-r^2≠0 := by have p := mul_pos hr.1 (sub_pos.mpr hr.2); nlinarith
    refine ⟨(div_eq_iff nz).mpr d.2,(div_eq_iff rr).mpr (by rw [h,h]; ring),?_⟩
    intro u z hu eq; let a := 2*(z-s^2); let b := s-2*z+s^2
    have val k (bound : k ≤ 3) : a*u^k+b*(u^k)^2=H k := by
      rw [← eq _ bound]; dsimp [joint,a,b]; ring
    have other := (det a b u).2; dsimp only at other
    rw [val 0 (by decide),val 1 (by decide),val 2 (by decide),val 3 (by decide)] at other
    have eqr := (pow_left_inj₀ hu.1.le hr.1.le (by decide : 3≠0)).mp
      (mul_right_cancel₀ nz (other.symm.trans d.2))
    subst u; have v := eq 1 (by decide); change joint s z (r^1)-s^2=joint s t (r^1)-s^2 at v
    have pr : (2*r*(1-r))*(z-t)=0 := by dsimp [joint] at v; linear_combination v
    exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp pr).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hr.1.ne') (sub_pos.mpr hr.2).ne'))⟩

end MathlibExt.Probability.PersistentAddressCollisionLags
