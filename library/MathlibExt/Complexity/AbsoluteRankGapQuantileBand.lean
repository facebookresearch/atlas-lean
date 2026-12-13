/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem twoRates (a b A B w W : ℝ) (ab : a < b) (AB : A < B)
    (pw : w ∈ Ioo (0 : ℝ) 1) :
    let m := fun a b w (k : ℕ) => w*a^k+(1-w)*b^k
    (∀ k∈[1,2,3],m a b w k=m A B W k) → a=A ∧ b=B ∧ w=W := by
  intro m h; have u := h 1 (by simp); have v := h 2 (by simp); have t := h 3 (by simp)
  let M := m a b w 1; let V := m a b w 2-M^2
  have var : V=w*(1-w)*(a-b)^2 := by dsimp only [V,M,m]; ring
  have nz : V≠0 := var ▸ mul_ne_zero (mul_ne_zero pw.1.ne' (sub_pos.mpr pw.2).ne')
    (pow_ne_zero _ (sub_ne_zero.mpr ab.ne))
  have recur x y z : m x y z 3-m x y z 1*m x y z 2=
      (x+y)*(m x y z 2-(m x y z 1)^2) := by dsimp only [m]; ring
  have e := recur A B W; rw [←u,←v,←t] at e
  have sum := mul_right_cancel₀ nz ((recur a b w).symm.trans e)
  have prod x y z : x*y=(x+y)*m x y z 1-m x y z 2 := by dsimp only [m]; ring
  have xy : a*b=A*B := by rw [prod a b w,prod A B W,sum,u,v]
  have root : (a-A)*(a-B)=0 := by linear_combination a*sum-xy
  rcases mul_eq_zero.mp root with l|r
  · have l := sub_eq_zero.mp l; have b' : b=B := by linarith only [l,sum]
    rw [←l,←b'] at u; dsimp only [m] at u
    exact ⟨l,b',mul_right_cancel₀ (sub_ne_zero.mpr ab.ne) (by linear_combination u)⟩
  · exfalso; linarith only [r,ab,AB,sum]

/-- **Absolute rank gaps reveal panel heterogeneity but leave a sharp interval of quantiles.**
Two interior quantiles are ordered, with difference $0<d<1$. A panel uses one of two hidden
modes, with lower-mode weight strictly between zero and one. At each slot the references are
independent with a mode-specific probability in $[0,1]$, otherwise the same uniform is used.
Slots are independent conditional on the mode. Write $a<b$ for the conditional probabilities
that the lower quantile alone exceeds its reference, allowing $a=0$. Read the one- and
two-slot mean squared rank gaps, and the probabilities of the largest possible absolute gap
at sizes one through three. They fix $d,a,b$ and the mode weight. Even then the original lower
quantile fills a closed interval: for $4b\le(1-d)^2$, its endpoints are
$(1-d\pm\sqrt{(1-d)^2-4b})/2$. For each feasible lower quantile $x$, the unique compatible
independence probabilities are $a/[x(1-d-x)]$ and $b/[x(1-d-x)]$, which can vary with $x$.
At the endpoints the higher mode uses independent references with probability one. No fit
exists if $4b>(1-d)^2$. The comparison for the moments only requires a positive competing
gap and two strictly ordered competing rates; it does not assume a quantile fit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The rank-gap
summaries and hidden quantile band are derived here. -/
theorem absolute_rank_gap_quantile_band (d a b w : ℝ) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (ab : a < b) (hw : w ∈ Ioo (0 : ℝ) 1) :
    let tail := fun d a b w (k : ℕ) => w*(a^k+(a+d)^k)+(1-w)*(b^k+(b+d)^k)
    let two := fun d a b w => 2*tail d a b w 1+2*d^2
    let fit := fun x r s : ℝ => 0<x ∧ x+d<1 ∧ r∈Icc (0:ℝ) 1 ∧ s∈Icc (0:ℝ) 1 ∧
      r*(x*(1-d-x))=a ∧ s*(x*(1-d-x))=b
    let L := (1-d-Real.sqrt ((1-d)^2-4*b))/2; let U := (1-d+Real.sqrt ((1-d)^2-4*b))/2
    (∀ D A B W : ℝ,0<D → A<B →
      two d a b w=two D A B W → (∀ k∈[1,2,3],tail d a b w k=tail D A B W k) →
        d=D ∧ a=A ∧ b=B ∧ w=W) ∧
      (∀ x : ℝ,(∃ r s, fit x r s) ↔ 4*b≤(1-d)^2 ∧ x∈Icc L U) ∧
        ∀ x r s,fit x r s → (s=1 ↔ x=L ∨ x=U) := by
  intro tail two fit L U
  have pb := ha.trans_lt ab
  have capacity x : b≤x*(1-d-x) ↔ 4*b≤(1-d)^2 ∧ x∈Icc L U := by
    let z := Real.sqrt ((1-d)^2-4*b); have zp : 0≤z := Real.sqrt_nonneg _
    constructor
    · intro h; have e : 4*b≤(1-d)^2 := by nlinarith only [h,sq_nonneg (2*x-(1-d))]
      have zz : z^2=(1-d)^2-4*b := Real.sq_sqrt (sub_nonneg.mpr e)
      refine ⟨e,?_,?_⟩
      · change (1-d-z)/2≤x; by_contra! low; have m : z<1-d-2*x := by linarith only [low]
        nlinarith only [h,zz,mul_self_lt_mul_self zp m]
      · change x≤(1-d+z)/2; by_contra! high; have m : z<2*x-(1-d) := by linarith only [high]
        nlinarith only [h,zz,mul_self_lt_mul_self zp m]
    · rintro ⟨e,l,u⟩; have zz : z^2=(1-d)^2-4*b := Real.sq_sqrt (sub_nonneg.mpr e)
      change (1-d-z)/2≤x at l; change x≤(1-d+z)/2 at u
      nlinarith only [zz,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  have cap x r s (f : fit x r s) : b≤x*(1-d-x) := by
    obtain ⟨px,xd,_,ss,_,eq⟩ := f; rw [←eq]
    exact mul_le_of_le_one_left (mul_nonneg px.le (by linarith only [xd])) ss.2
  refine ⟨?_,?_,?_⟩
  · intro D A B W hD hAB z h
    have one := h 1 (by simp); have e2 := h 2 (by simp); have e3 := h 3 (by simp)
    dsimp only [two] at z; rw [one] at z
    have de : d=D := by nlinarith only [z,hD,hd.1]
    subst D; refine ⟨rfl,twoRates a b A B w W ab hAB hw ?_⟩
    dsimp only [tail] at one e2 e3; intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · linear_combination one/2
    · linear_combination e2/2-d*one/2
    · linear_combination e3/2-3*d*e2/4
  · intro x; constructor
    · rintro ⟨r,s,f⟩; exact (capacity x).mp (cap _ _ _ f)
    · intro e; have h := (capacity x).mpr e; have pos := pb.trans_le h
      obtain ⟨px,py⟩ : 0<x ∧ 0<1-d-x := by
        rcases mul_pos_iff.mp pos with v|v
        · exact v
        · exfalso; linarith only [v.1,v.2,hd.2]
      exact ⟨a/_,b/_,px,by linarith only [py],⟨div_nonneg ha pos.le,(div_le_one pos).mpr
        (ab.le.trans h)⟩,⟨div_nonneg pb.le pos.le,(div_le_one pos).mpr h⟩,
        div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne'⟩
  · intro x r s f; have h := (capacity x).mp (cap _ _ _ f); obtain ⟨px,xd,_,_,_,eq⟩ := f
    let z := Real.sqrt ((1-d)^2-4*b)
    have zz : z^2=(1-d)^2-4*b := Real.sq_sqrt (sub_nonneg.mpr h.1)
    have pos : 0<x*(1-d-x) := mul_pos px (by linarith only [xd])
    constructor
    · intro se; rw [se,one_mul] at eq
      have poly : (x-L)*(x-U)=0 := by
        change (x-(1-d-z)/2)*(x-(1-d+z)/2)=0; linear_combination -eq-zz/4
      exact (mul_eq_zero.mp poly).imp sub_eq_zero.mp sub_eq_zero.mp
    · intro endpt; apply mul_right_cancel₀ pos.ne'; rw [eq,one_mul]
      have poly : (x-L)*(x-U)=0 := by rcases endpt with e|e <;> simp [e]
      change (x-(1-d-z)/2)*(x-(1-d+z)/2)=0 at poly; linear_combination poly+zz/4

end MathlibExt.Probability
