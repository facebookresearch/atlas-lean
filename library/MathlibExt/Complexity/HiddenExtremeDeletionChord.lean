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

/-- **Deleting a hidden extreme gives at most two fits, with opposite deletion biases.**
Three independent bits have the same unknown interior positive probability. Independently of
the bits, delete a smallest bit with a fixed unknown probability in $[0,1]$ and otherwise a
largest bit. Observe only the counts of positives among the two survivors. For two prescribed
interior probabilities $p<q$, the two
explicit deletion probabilities below are the only possible matching pair; if either is out of
range there is no match. If a match exists, the deletion chance in the lower-prevalence fit is
strictly above $q$, while that in the higher-prevalence fit is strictly below $p$. No third
interior prevalence or alternative deletion chance can yield this histogram. The algebraic
classification even allows arbitrary real deletion coefficients before imposing $[0,1]$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the independent finite product model. The
two-fit deletion criterion is derived here. -/
theorem hidden_extreme_deletion_chord (p q r R : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (pq : p < q) :
    let A := fun p r : ℝ => p^3+3*r*p^2*(1-p)
    let B := fun p r : ℝ => (1-p)^3+3*(1-r)*p*(1-p)^2
    let W := fun p q : ℝ => 4*p+2*q-3*p^2-2*p*q-q^2
    let tilt := fun p q => p+(q-p)*W p q/(3*p*(1-p))
    let same := fun x y => A p r=A x y ∧ B p r=B x y
    (same q R ↔ r=tilt p q ∧ R=tilt q p) ∧ (same q R → R<p ∧ q<r ∧
      ∀ s∈Ioo (0:ℝ) 1,∀ t : ℝ,same s t →
        (s=p ∧ t=r) ∨ (s=q ∧ t=R)) ∧ ((∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,A p a=A q b ∧ B p a=B q b) ↔
      tilt p q∈Icc (0:ℝ) 1 ∧ tilt q p∈Icc (0:ℝ) 1) := by
  intro A B W tilt same
  let T := fun x : ℝ => x^4-2*x^3+x
  let L := fun x y : ℝ => x^3+x^2*y+x*y^2+y^3-2*(x^2+x*y+y^2)+1
  have line x y : T x=A x y+(B x y-A x y)*x := by dsimp only [T,A,B]; ring
  have sec a b x y (xy : x≠y) (l : T x=a+b*x) (m : T y=a+b*y) : L x y=b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr xy); dsimp only [L,T] at *
    linear_combination l-m
  have weights x y a b (dx : x∈Ioo (0:ℝ) 1) (xy : x≠y) (eq : A x a=A y b ∧ B x a=B y b) :
      a=tilt x y := by
    have z := line y b; rw [←eq.1,←eq.2] at z
    have slope := sec _ _ _ _ xy (line x a) z
    dsimp only [tilt]; rw [←sub_eq_iff_eq_add']
    rw [eq_div_iff (mul_ne_zero (by positivity [dx.1]) (sub_pos.mpr dx.2).ne')]
    dsimp only [W,A,B,L] at *; linear_combination slope
  have posden x (h : x∈Ioo (0:ℝ) 1) : 0<3*x*(1-x) :=
    mul_pos (by linarith only [h.1]) (sub_pos.mpr h.2)
  have higher x y (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) : 3*x*(1-x)<W x y := by
    dsimp only [W]; nlinarith only [mul_pos hx.1 (sub_pos.mpr hy.2),
      mul_pos hy.1 (sub_pos.mpr hx.2),mul_pos hy.1 (sub_pos.mpr hy.2)]
  have raw (r R : ℝ) : (A p r=A q R ∧ B p r=B q R) ↔ r=tilt p q ∧ R=tilt q p := by
    constructor
    · intro h; exact ⟨weights p q r R hp pq.ne h,weights q p R r hq pq.ne' ⟨h.1.symm,h.2.symm⟩⟩
    · rintro ⟨e,f⟩; rw [e,f]; dsimp only [tilt,A,B,W]
      constructor <;>
        field_simp [hp.1.ne',hq.1.ne',(sub_pos.mpr hp.2).ne',(sub_pos.mpr hq.2).ne'] <;> ring
  have pair : same q R ↔ r=tilt p q ∧ R=tilt q p := raw r R
  have bounds (eq : same q R) : R<p ∧ q<r := by
    obtain ⟨a,b⟩ := pair.mp eq; rw [a,b]; dsimp only [tilt]; constructor
    · rw [←lt_sub_iff_add_lt']
      apply (div_lt_iff₀ (posden q hq)).mpr
      nlinarith only [mul_pos (sub_pos.mpr pq) (sub_pos.mpr (higher q p hq hp))]
    · rw [←sub_lt_iff_lt_add']
      apply (lt_div_iff₀ (posden p hp)).mpr
      nlinarith only [mul_pos (sub_pos.mpr pq) (sub_pos.mpr (higher p q hp hq))]
  refine ⟨pair,?_,?_⟩
  · intro eq; obtain ⟨l,u⟩ := bounds eq
    refine ⟨l,u,?_⟩
    intro s hs t fit
    have single x a b (hx : x∈Ioo (0:ℝ) 1) (e : A x a=A x b) : a=b := by
      apply mul_right_cancel₀ (mul_ne_zero (by positivity [hx.1] : 3*x^2≠0) (sub_pos.mpr hx.2).ne')
      dsimp only [A] at e; linear_combination e
    by_cases sp : s=p
    · subst s; exact Or.inl ⟨rfl,(single _ _ _ hp fit.1).symm⟩
    by_cases sq : s=q
    · subst s; exact Or.inr ⟨rfl,single _ _ _ hq (fit.1.symm.trans eq.1)⟩
    have hq' := line q R; rw [←eq.1,←eq.2] at hq'
    have hs' := line s t; rw [←fit.1,←fit.2] at hs'
    have e := (sec _ _ _ _ pq.ne (line p r) hq').trans (sec _ _ _ _ (Ne.symm sq) hq' hs').symm
    have bad : p^2+q^2+s^2+p*q+q*s+p*s=2*(p+q+s) := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm sp)); dsimp only [L] at e
      linear_combination e
    exfalso; nlinarith only [bad,mul_pos hp.1 (sub_pos.mpr hp.2),mul_pos hq.1 (sub_pos.mpr hq.2),
      mul_pos hs.1 (sub_pos.mpr hs.2),mul_pos hp.1 (sub_pos.mpr hq.2),
      mul_pos hq.1 (sub_pos.mpr hs.2),mul_pos hs.1 (sub_pos.mpr hp.2)]
  · constructor
    · rintro ⟨a,ha,b,hb,e⟩; obtain ⟨rfl,rfl⟩ := (raw a b).mp e; exact ⟨ha,hb⟩
    · rintro ⟨ha,hb⟩; exact ⟨_,ha,_,hb,(raw _ _).mpr ⟨rfl,rfl⟩⟩

end MathlibExt.Probability
