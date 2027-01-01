/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three short no-change windows calibrate persistent sign conventions without a sign tag.**
The iid source signs have a common mean with unknown square $0<A<1$. They are independent of
the entire stationary convention process. Each reported sign is the source sign multiplied by
the current convention sign. Use iid keep decisions with probability $0<s<1$ and independent
fresh convention signs on refresh, independent also of the decisions and initial convention.
Write $x$ for $A$ times the squared convention mean, with
$0\le x<A$ (a fair convention is allowed). Only the probabilities of seeing no change in
windows of lengths two, three and four are recorded. The first two determine the one- and
two-step correlations $u,v$. For any $0<u<1$ and $u^2<v<u$, the exact persistence range at
those two readings is the interval open at $(u-v)/(1-u)$ and closed at $1-(u-v)/u$.
The four-sign reading is strictly decreasing and affine in persistence along that range;
it identifies $s,A,x$ but does not assign either hidden mean a sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The hidden-convention no-change test is derived here. -/
theorem sign_convention_no_change_band (u v : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : u ^ 2 < v ∧ v < u) :
    let C := fun A x s (k : ℕ) => x+(A-x)*s^k
    let short := fun A x s : ℝ => ((1+C A x s 1)/2,(1+2*C A x s 1+C A x s 2)/4)
    let fourth := fun A x s : ℝ => (1+3*C A x s 1+2*C A x s 2+C A x s 3+
      A*s*C A x s 1+A*x*s*(1-s)+x*(1-s)^2*C A x s 1)/8
    let ok := fun A x s : ℝ => A∈Ioo (0:ℝ) 1 ∧ 0≤x ∧ x<A ∧ s∈Ioo (0:ℝ) 1
    let fit := fun A x s => ok A x s ∧ short A x s=((1+u)/2,(1+2*u+v)/4)
    let d := u-v; let lo := d/(1-u); let hi := 1-d/u
    lo<hi ∧ (∀ s : ℝ,(∃ A x,fit A x s) ↔ s∈Ioc lo hi) ∧
      ∀ A x s,fit A x s → A=u+d/s ∧ x=u-d/(1-s) ∧
        8*fourth A x s=1+3*u+3*v+u^2-d^2+d*u-d*(1+u)*s ∧
        ∀ B y t,fit B y t → (fourth A x s=fourth B y t ↔ A=B ∧ x=y ∧ s=t) := by
  intro C short fourth ok fit d lo hi
  have pd : 0<d := sub_pos.mpr hv.2; have pu := sub_pos.mpr hu.2
  have bounds : lo<hi := by
    have rhs : hi=v/u := by dsimp only [hi,d]; field_simp [hu.1.ne']; ring
    rw [rhs]; apply (div_lt_div_iff₀ pu hu.1).mpr; dsimp only [d]; nlinarith only [hv.1]
  have info A x s (h : fit A x s) : A=u+d/s ∧ x=u-d/(1-s) ∧
      8*fourth A x s=1+3*u+3*v+u^2-d^2+d*u-d*(1+u)*s := by
    obtain ⟨⟨_,_,_,ps⟩,raw⟩ := h
    obtain ⟨l,m⟩ := Prod.mk.inj raw
    have a : C A x s 1=u := by linarith only [l]
    have b : C A x s 2=v := by linarith only [m,a]
    rw [←a,←b]; dsimp only [d]; rw [←a,←b]; dsimp only [C,fourth]
    refine ⟨?_,?_,by ring⟩
    · field_simp [ps.1.ne']; ring
    · field_simp [(sub_pos.mpr ps.2).ne']; ring
  refine ⟨bounds,?_,?_⟩
  · intro s; constructor
    · rintro ⟨A,x,h⟩; obtain ⟨pa,px,_,ps⟩ := h.1; obtain ⟨a,b,_⟩ := info _ _ _ h
      have ea : (A-u)*s=d := by rw [a]; field_simp [ps.1.ne']; ring
      have eb : (u-x)*(1-s)=d := by rw [b]; field_simp [(sub_pos.mpr ps.2).ne']; ring
      refine ⟨(div_lt_iff₀ pu).mpr ?_,?_⟩
      · nlinarith only [ea,mul_pos (sub_pos.mpr pa.2) ps.1]
      · have z : d/u≤1-s := (div_le_iff₀ hu.1).mpr (by
          nlinarith only [eb,mul_nonneg px (sub_pos.mpr ps.2).le])
        dsimp only [hi]; linarith only [z]
    · rintro ⟨ls,sh⟩
      have ps : 0<s := (div_pos pd pu).trans ls
      have s1 : s<1 := lt_of_le_of_lt sh (sub_lt_self _ (div_pos pd hu.1))
      let A := u+d/s; let x := u-d/(1-s)
      have a : A<1 := by
        dsimp only [A]; rw [←lt_sub_iff_add_lt',div_lt_iff₀ ps]
        nlinarith only [(div_lt_iff₀ pu).mp ls]
      have b : 0≤x := by
        dsimp only [x]; apply sub_nonneg.mpr; apply (div_le_iff₀ (sub_pos.mpr s1)).mpr
        have h : d/u≤1-s := by dsimp only [hi] at sh; linarith only [sh]
        nlinarith only [(div_le_iff₀ hu.1).mp h]
      have ua : u<A := lt_add_of_pos_right u (div_pos pd ps)
      refine ⟨A,x,⟨⟨hu.1.trans ua,a⟩,b,(sub_lt_self _ (div_pos pd (sub_pos.mpr s1))).trans ua,
        ps,s1⟩,?_⟩
      dsimp only [short,C,A,x,d]; congr 1 <;> field_simp [ps.ne',(sub_pos.mpr s1).ne'] <;> ring
  · intro A x s h; obtain ⟨a,b,e⟩ := info _ _ _ h
    refine ⟨a,b,e,?_⟩; intro B y t H; obtain ⟨a',b',e'⟩ := info _ _ _ H
    constructor
    · intro z; have st : s=t := by
        apply mul_left_cancel₀ (mul_ne_zero pd.ne' (by linarith only [hu.1] : 1+u≠0))
        linear_combination e-e'-8*z
      exact ⟨by rw [a,a',st],by rw [b,b',st],st⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
