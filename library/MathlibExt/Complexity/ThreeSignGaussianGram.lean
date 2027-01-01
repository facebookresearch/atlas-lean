/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Matrix
open scoped BigOperators

/-- **Volume of the Gaussian threshold normals for a three-sign law.**
Group sign triples into four antipodal classes: all equal, then each possible unique
minority. Let their masses be $d,a,b,c$. The three disagreement probabilities are
$a+b,a+c,b+c$. Taking the cosine of $\pi$ times each gives the required correlations
of Gaussian threshold normals. Their unit Gram determinant is exactly four times the
product of the sines of $\pi$ times the four masses. It is positive precisely in the
interior. There, three explicit unit directions realize all three angles simultaneously.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Sheppard’s Formula, p. 120, gives the bivariate standard Gaussian
lower-quadrant probability in terms of the correlation angle. The three-direction Gram
determinant and simultaneous realization are proved here. -/
theorem three_sign_gaussian_gram (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (mass : a + b + c + d = 1) :
    let A := π*(a+b); let B := π*(a+c); let C := π*(b+c)
    let u := cos A; let v := cos B; let z := cos C
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![1,u,v;u,1,z;v,z,1]
    G.det=4*sin (π*a)*sin (π*b)*sin (π*c)*sin (π*d) ∧ 0≤G.det ∧
      (0<G.det ↔ 0<a ∧ 0<b ∧ 0<c ∧ 0<d) ∧ (0<G.det →
        ∃ X : Fin 3 → Fin 3 → ℝ,(∀ i j, (∑ k,X i k*X j k)=G i j) ∧
          arccos (G 0 1)/π=a+b ∧ arccos (G 0 2)/π=a+c ∧ arccos (G 1 2)/π=b+c) := by
  intro A B C u v z G
  have det : G.det=1+2*u*v*z-u^2-v^2-z^2 := by simp [G,Matrix.det_fin_three]; ring
  have f : G.det=(cos (A-B)-z)*(z-cos (A+B)) := by
    rw [det,cos_sub,cos_add]; dsimp only [u,v]
    have x := sin_sq_add_cos_sq A; have y := sin_sq_add_cos_sq B
    nlinarith only [x,y,congrArg (cos B^2*·) x,congrArg (sin A^2*·) y]
  have ab : cos (A-B)-z=2*sin (π*b)*sin (π*c) := by
    dsimp only [z]; rw [cos_sub_cos]; dsimp only [A,B,C]
    rw [show (π*(a+b)-π*(a+c)+π*(b+c))/2=π*b by ring,
      show (π*(a+b)-π*(a+c)-π*(b+c))/2= -(π*c) by ring,sin_neg]; ring
  have cd : z-cos (A+B)=2*sin (π*d)*sin (π*a) := by
    dsimp only [z]; rw [cos_sub_cos]; dsimp only [A,B,C]
    rw [show (π*(b+c)+(π*(a+b)+π*(a+c)))/2=π-π*d by linear_combination π*mass,
      show (π*(b+c)-(π*(a+b)+π*(a+c)))/2= -(π*a) by ring,sin_pi_sub,sin_neg]; ring
  have id : G.det=4*sin (π*a)*sin (π*b)*sin (π*c)*sin (π*d) := by rw [f,ab,cd]; ring
  have nn t (l : 0≤t) (h : t≤1) : 0≤sin (π*t) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le l) (by nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le])
  have pp t (l : 0<t) (h : t<1) : 0<sin (π*t) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos l)
    (by nlinarith only [mul_lt_mul_of_pos_left h pi_pos])
  have na := nn a ha (by linarith); have nb := nn b hb (by linarith)
  have nc := nn c hc (by linarith); have nd := nn d hd (by linarith)
  have iff' : 0<G.det ↔ 0<a ∧ 0<b ∧ 0<c ∧ 0<d := by
    constructor
    · intro gt; rw [id] at gt
      refine ⟨ha.lt_of_ne (fun e => ?_),hb.lt_of_ne (fun e => ?_),
        hc.lt_of_ne (fun e => ?_),hd.lt_of_ne (fun e => ?_)⟩ <;> simp [←e] at gt
    · rintro ⟨pa,pb,pc,pd⟩; rw [id]
      have x := pp a pa (by linarith); have y := pp b pb (by linarith)
      have z := pp c pc (by linarith); have u := pp d pd (by linarith); positivity
  refine ⟨id,id ▸ by positivity,iff',?_⟩
  intro gt; obtain ⟨pa,pb,pc,pd⟩ := iff'.mp gt
  have sp : 0<sin A := pp _ (add_pos pa pb) (by linarith)
  let w := (z-u*v)/sin A; let h := sqrt G.det/sin A
  have dot : u*v+sin A*w=z := by dsimp only [w]; field_simp; ring
  have unit : v^2+w^2+h^2=1 := by
    dsimp only [w,h]; field_simp [sp.ne']; rw [sq_sqrt gt.le,det]; dsimp only [u];
    linear_combination (v^2-1)*sin_sq_add_cos_sq A
  refine ⟨![![(1:ℝ),0,0],![u,sin A,0],![v,w,h]],?_,?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [G,Fin.sum_univ_three] <;>
      linarith only [unit,dot,sin_sq_add_cos_sq A,show u=cos A from rfl]
  · change arccos (cos (π*(a+b)))/π=a+b
    have bound : a+b≤1 := by linarith
    have angle : π*(a+b)≤π := (mul_le_mul_of_nonneg_left bound pi_pos.le).trans_eq (mul_one _)
    rw [arccos_cos (by positivity) angle]; field_simp
  · change arccos (cos (π*(a+c)))/π=a+c
    have bound : a+c≤1 := by linarith
    have angle : π*(a+c)≤π := (mul_le_mul_of_nonneg_left bound pi_pos.le).trans_eq (mul_one _)
    rw [arccos_cos (by positivity) angle]; field_simp
  · change arccos (cos (π*(b+c)))/π=b+c
    have bound : b+c≤1 := by linarith
    have angle : π*(b+c)≤π := (mul_le_mul_of_nonneg_left bound pi_pos.le).trans_eq (mul_one _)
    rw [arccos_cos (by positivity) angle]; field_simp

end MathlibExt.Probability
