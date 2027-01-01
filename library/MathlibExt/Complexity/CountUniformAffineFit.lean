/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Two possibly identical secants certify the least uniform error of an affine count score.**
At least two consecutive counts have prescribed real scores. For each ordered pair $i<j$
write $s_{ij}$ for its secant slope and $u_{ij}=2/(j-i)$. The least maximum absolute error
of an affine fit is the largest $(s_{ij}-s_{kl})/(u_{ij}+u_{kl})$ over two ordered pairs.
The largest allowable lower slope meets the smallest allowable upper slope at that error;
the intercept is also unique. A maximizing pair of secants certifies the optimum, even
when the data are exactly affine and the error is zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses count layers of bit strings. The optimal
affine approximation and secant certificate are proved here. -/
theorem count_uniform_affine_fit (n : ℕ) (f : Fin (n + 2) → ℝ) :
    let P := {p : Fin (n + 2) × Fin (n + 2) // p.1<p.2}
    let x := fun i : Fin (n + 2) => (i.val:ℝ)
    let s := fun p : P => (f p.1.2-f p.1.1)/(x p.1.2-x p.1.1)
    let u := fun p : P => 2/(x p.1.2-x p.1.1)
    let ok := fun (a b e : ℝ) => ∀ i,|f i-(a+b*x i)|≤e
    ∃ p q : P,let e := (s p-s q)/(u p+u q); let b := s p-u p*e
      b=s q+u q*e ∧ (∃! a,ok a b e) ∧
        (∀ a c t,ok a c t → e≤t ∧ (t=e → c=b)) ∧
        ∀ p' q' : P,(s p'-s q')/(u p'+u q')≤e := by
  classical
  intro P x s u ok
  let first : P := ⟨(0,⟨1,by omega⟩),by change (0:ℕ)<1; decide⟩
  let v := fun pair : P × P => (s pair.1-s pair.2)/(u pair.1+u pair.2)
  obtain ⟨⟨p,q⟩,_,mx⟩ := exists_max_image univ v ⟨(first,first),mem_univ _⟩
  refine ⟨p,q,?_⟩; intro e b
  have best (a d : P) : (s a-s d)/(u a+u d)≤e := mx (a,d) (mem_univ _)
  have dx (a : P) : 0<x a.1.2-x a.1.1 := sub_pos.mpr (by dsimp [x]; exact_mod_cast a.2)
  have pos (a : P) : 0<u a := div_pos two_pos (dx a)
  have rule (a d : P) : s a-u a*e≤s d+u d*e := by
    have h := (div_le_iff₀ (add_pos (pos a) (pos d))).mp (best a d); linarith only [h]
  have lock : b=s q+u q*e := by
    have h := div_mul_cancel₀ (s p-s q) (add_pos (pos p) (pos q)).ne'
    change e*(u p+u q)=s p-s q at h; dsimp only [b]; linarith only [h]
  have sl (a : P) : s a-u a*e≤b ∧ b≤s a+u a*e := ⟨(rule a q).trans_eq lock.symm,rule p a⟩
  have nn : 0≤e := by simpa using best p p
  have sep i j (lt : i<j) : |(f j-b*x j)-(f i-b*x i)|≤2*e := by
    let a : P := ⟨(i,j),lt⟩; have h := sl a
    have h1 := mul_le_mul_of_nonneg_right h.1 (dx a).le
    have h2 := mul_le_mul_of_nonneg_right h.2 (dx a).le
    have h3 : s a*(x j-x i)=f j-f i := div_mul_cancel₀ _ (dx a).ne'
    have h4 : u a*(x j-x i)=2 := div_mul_cancel₀ _ (dx a).ne'
    change (s a-u a*e)*(x j-x i)≤b*(x j-x i) at h1
    change b*(x j-x i)≤(s a+u a*e)*(x j-x i) at h2
    apply abs_le.mpr; constructor <;> linarith only [h1,h2,h3,congrArg (·*e) h4]
  obtain ⟨j,_,large⟩ := exists_max_image univ (fun i => f i-b*x i) univ_nonempty
  let a := f j-b*x j-e
  have fit : ok a b e := by
    intro i; apply abs_le.mpr; dsimp only [a]; constructor
    · rcases lt_trichotomy i j with h|rfl|h
      · linarith only [(abs_le.mp (sep i j h)).2]
      · linarith only [nn]
      · linarith only [(abs_le.mp (sep j i h)).1]
    · linarith only [large i (mem_univ _)]
  have any a c t (fit : ok a c t) (j : P) : s j-u j*t≤c ∧ c≤s j+u j*t := by
    have l := abs_le.mp (fit j.1.1); have r := abs_le.mp (fit j.1.2)
    have h3 : s j*(x j.1.2-x j.1.1)=f j.1.2-f j.1.1 := div_mul_cancel₀ _ (dx j).ne'
    have h4 : u j*(x j.1.2-x j.1.1)=2 := div_mul_cancel₀ _ (dx j).ne'
    constructor <;> apply le_of_mul_le_mul_right (a := x j.1.2-x j.1.1) _ (dx j) <;>
      linarith only [h3,congrArg (·*t) h4,l.1,l.2,r.1,r.2]
  have fixed (a' : ℝ) (h : ok a' b e) : a'=f p.1.1-b*x p.1.1+e := by
    have l := abs_le.mp (h p.1.1); have r := abs_le.mp (h p.1.2)
    have h3 := div_mul_cancel₀ (f p.1.2-f p.1.1) (dx p).ne'; change s p*(x p.1.2-x p.1.1)=_ at h3
    have h4 := div_mul_cancel₀ (2:ℝ) (dx p).ne'; change u p*(x p.1.2-x p.1.1)=_ at h4
    dsimp only [b] at *; linarith only [l.1,r.2,h3,congrArg (·*e) h4]
  refine ⟨lock,⟨a,fit,fun z h => (fixed z h).trans (fixed a fit).symm⟩,?_,best⟩
  intro z c t h; have l := (any z c t h p).1; have r := (any z c t h q).2
  refine ⟨(div_le_iff₀ (add_pos (pos p) (pos q))).mpr (by linarith only [l,r]),?_⟩
  rintro rfl; exact le_antisymm (r.trans_eq lock.symm) l

end MathlibExt.Probability
