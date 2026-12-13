/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **Two unoriented calibrated confidence reports can rule out a fair class prior.**
A report has magnitude $1/2<r<1$ on each of finitely many positive-mass levels, with
posterior $r$ in its positive orientation and $1-r$ otherwise. Only the magnitudes
of two independent draws from the same report law conditional on one binary label
are retained. Given the marginal masses and a signed rank-one factor $z$ of the
centered pair table, the full compatible set of square-root prior odds is one
(possibly empty) interval and its reciprocal. The sign choice for the nonzero
centered factor $z$ must be common to all levels. In particular the data can exclude
the whole middle between two feasible prior bands.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies conditional product sampling. The
prevalence bands for two unlabelled calibrated confidence reports are proved here. -/
theorem unoriented_confidence_prior_bands {I : Type*} [Fintype I] (m r z : I → ℝ)
    (mass : ∀ i, 0 < m i) (unit : ∑ i, m i = 1) (level : ∀ i, r i ∈ Ioo (1 / 2 : ℝ) 1)
    (center : ∑ i, m i * z i = 0) (o : I) (signal : z o ≠ 0) (t : ℝ) (pt : 0 < t) :
    let p := t^2/(1+t^2); let A := fun i => sqrt ((z i)^2+4*r i*(1-r i))-z i
    let band := fun u => ∀ i,A i/(2*r i)≤u ∧ u≤A i/(2*(1-r i))
    let a := fun (q : I → ℝ) i => 1-r i+(2*r i-1)*q i
    let J := fun q i j => m i*m j*(a q i*a q j/p+(1-a q i)*(1-a q j)/(1-p))
    (∃ q : I → ℝ,(∀ i,q i∈Icc (0:ℝ) 1) ∧ (∑ i,m i*a q i)=p ∧
      ∀ i j,J q i j=m i*m j*(1+z i*z j)) ↔ band t ∨ band (1/t) := by
  intro p A band a J
  let v := t/(1+t^2); have hden : 0<1+t^2 := by positivity
  have pp : 0<p := div_pos (sq_pos_of_pos pt) hden; have pv : 0<v := div_pos pt hden
  have stay : 1-p=1/(1+t^2) := by dsimp only [p]; field_simp; ring
  have qp : 0<1-p := stay ▸ one_div_pos.mpr hden
  have var : v^2=p*(1-p) := by rw [stay]; dsimp only [p,v]; ring
  have bounds i (u : ℝ) (up : 0<u) :
      (1-r i≤(u^2+u*z i)/(1+u^2) ∧ (u^2+u*z i)/(1+u^2)≤r i) ↔
        A i/(2*r i)≤u ∧ u≤A i/(2*(1-r i)) := by
    let R := sqrt ((z i)^2+4*r i*(1-r i)); have ri : 0<r i := by linarith only [(level i).1]
    have rr := sub_pos.mpr (level i).2
    have sq : R^2=(z i)^2+4*r i*(1-r i) := sq_sqrt (by positivity)
    have big : |z i|<R := by
      have nR : 0≤R := sqrt_nonneg _
      nlinarith only [sq,sq_abs (z i),nR,abs_nonneg (z i),mul_pos ri rr]
    have plus : 0<R+z i := by linarith only [neg_le_abs (z i),big]
    have root (b c : ℝ) (b0 : 0<b) (bc : b*c=r i*(1-r i)) :
        0≤b*u^2+z i*u-c ↔ R-z i≤2*b*u := by
      have id : (2*b*u+z i-R)*(2*b*u+z i+R)=4*b*(b*u^2+z i*u-c) := by
        linear_combination -sq+4*bc
      have pos : 0<2*b*u+z i+R := by nlinarith only [plus,mul_pos b0 up]
      constructor
      · intro h; have h' := mul_nonneg (show (0:ℝ)≤4*b by positivity) h
        rw [←id] at h'; have h'' := nonneg_of_mul_nonneg_left h' pos; linarith only [h'']
      · intro h; have h' := mul_nonneg (show 0≤2*b*u+z i-R by linarith only [h]) pos.le
        rw [id] at h'; exact nonneg_of_mul_nonneg_right h' (by positivity)
    have upper : (1-r i)*u^2+z i*u-r i≤0 ↔ 2*(1-r i)*u≤R-z i := by
      have id : (2*(1-r i)*u+z i-R)*(2*(1-r i)*u+z i+R)=
          4*(1-r i)*((1-r i)*u^2+z i*u-r i) := by linear_combination -sq
      have pos : 0<2*(1-r i)*u+z i+R := by nlinarith only [plus,mul_pos rr up]
      constructor
      · intro h; have v := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤4*(1-r i) by positivity) h
        rw [←id] at v; by_contra! bad
        exact (mul_pos (show 0<2*(1-r i)*u+z i-R by linarith only [bad]) pos).not_ge v
      · intro h; have v := mul_nonpos_of_nonpos_of_nonneg
          (show 2*(1-r i)*u+z i-R≤0 by linarith only [h]) pos.le
        rw [id] at v; by_contra! bad
        exact (mul_pos (show 0<4*(1-r i) by positivity) bad).not_ge v
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    change _ ↔ R-z i≤_ ∧ _≤R-z i
    rw [mul_comm u (2*r i),mul_comm u (2*(1-r i)),←root _ _ ri rfl,←upper]
    constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith only [l,h]
  have classify (c : I → ℝ) (prod : ∀ i j,c i*c j=z i*z j) : c=z ∨ c=fun i => -z i := by
    have e : (c o-z o)*(c o+z o)=0 := by linear_combination prod o o
    rcases mul_eq_zero.mp e with eq|eq
    · left; funext i; apply mul_right_cancel₀ signal; have h := prod i o
      rwa [sub_eq_zero.mp eq] at h
    · right; funext i; apply mul_right_cancel₀ signal; have h := prod i o
      rw [show c o= -z o by linarith only [eq]] at h; linarith only [h]
  have fact q i j : (J q i j/(m i*m j)-1)=(a q i-p)/v*((a q j-p)/v) := by
    dsimp only [J]; rw [mul_div_cancel_left₀ _ (mul_pos (mass i) (mass j)).ne']
    field_simp [pv.ne',pp.ne',qp.ne']
    linear_combination (a q i*a q j-p*a q i-p*a q j+p^2)*var
  have eq1 i : (t^2+t*z i)/(1+t^2)=p+v*z i := by dsimp only [p,v]; ring
  have eq2 i : ((1/t)^2+(1/t)*z i)/(1+(1/t)^2)=1-(p-v*z i) := by dsimp only [p,v]; field_simp; ring
  have box i q (h : q i∈Icc (0:ℝ) 1) : a q i∈Icc (1-r i) (r i) := by
    have pos : 0≤2*r i-1 := by linarith only [(level i).1]
    dsimp only [a]; constructor <;> nlinarith only [mul_nonneg pos h.1,
      mul_nonneg pos (sub_nonneg.mpr h.2)]
  constructor
  · rintro ⟨q,hq,_,matchJ⟩; have prod i j := fact q i j; simp_rw [matchJ] at prod
    have eq := classify (fun i => (a q i-p)/v) (fun i j => by
      rw [←prod,mul_div_cancel_left₀ _ (mul_pos (mass i) (mass j)).ne']; ring)
    rcases eq with eq|eq
    · left; intro i; apply (bounds i _ pt).mp; rw [eq1]
      have e := (div_eq_iff pv.ne').mp (congrFun eq i)
      have h := box i q (hq i); constructor <;> linarith only [e,h.1,h.2]
    · right; intro i; apply (bounds i _ (one_div_pos.mpr pt)).mp; rw [eq2]
      have e := (div_eq_iff pv.ne').mp (congrFun eq i)
      have h := box i q (hq i); constructor <;> linarith only [e,h.1,h.2]
  · intro e; have lift (d : I → ℝ) (zz : ∑ i,m i*d i=0) (squares : ∀ i j,d i*d j=z i*z j)
        (h : ∀ i,p+v*d i∈Icc (1-r i) (r i)) :
        ∃ q : I → ℝ,(∀ i,q i∈Icc (0:ℝ) 1) ∧ (∑ i,m i*a q i)=p ∧
          ∀ i j,J q i j=m i*m j*(1+z i*z j) := by
      let q := fun i => (p+v*d i-(1-r i))/(2*r i-1)
      have pos i : 0<2*r i-1 := by linarith only [(level i).1]
      have get i : a q i=p+v*d i := by dsimp only [a,q]; rw [mul_div_cancel₀ _ (pos i).ne']; ring
      refine ⟨q,fun i => ⟨div_nonneg (sub_nonneg.mpr (h i).1) (pos i).le,
        (div_le_one (pos i)).mpr (by linarith only [(h i).2])⟩,?_,?_⟩
      · simp_rw [get,mul_add,show ∀ i,m i*(v*d i)=v*(m i*d i) from fun i => by ring,
          sum_add_distrib,←sum_mul,←mul_sum,unit,zz]; ring
      · intro i j; have e := fact q i j
        simp only [get,add_sub_cancel_left,mul_div_cancel_left₀ _ pv.ne',squares] at e
        rw [mul_comm (m i*m j)]; apply (div_eq_iff (mul_pos (mass i) (mass j)).ne').mp
        linarith only [e]
    rcases e with left|right
    · exact lift z center (fun _ _ => rfl) fun i => by
        simpa only [←eq1,Set.mem_Icc] using (bounds i t pt).mpr (left i)
    · apply lift (fun i => -z i) (by simp [mul_neg,sum_neg_distrib,center]) (fun i j => by ring)
      intro i; have h := (bounds i _ (one_div_pos.mpr pt)).mpr (right i); rw [eq2] at h
      constructor <;> linarith only [h.1,h.2]

end MathlibExt.Probability
