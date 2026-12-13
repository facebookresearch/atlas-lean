/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Two uncalibrated readers of a priority scan -/

@[expose] public section
namespace ScanMix

/-- **A reader mixes the probabilities of the first and last hits lying in a prefix.**
Write $u$ for the probability that the prefix has no success, and $q$ for the
probability the entire bank fails. Assume independent trials and $u>0$; the suffix
fails with probability $q/u$. The prefix first-hit mass is $1-u$, while the
last-hit mass additionally requires that the suffix fails. Independently of trial outcomes,
each reader chooses last-hit mode with its fixed probability $s$; complete failures are
not renormalized.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
paired endpoint readout is local. Defined here. -/
def report (q s u : ℚ) := (1-s)*(1-u)+s*(q/u-q)

/-- **Three interior cuts calibrate two different unknown first-or-last readers.**
The complete failure probability is positive and known. At each ordered prefix,
report two mixtures of first and last hits without reporting which mode fired.
With three distinct strictly interior prefix failure products, equality of both
panels forces the two last-hit probabilities separately and every observed
prefix product. Two cuts with distinct failure products strictly between $q$ and $1$
suffice if the products have the same strict order in both models. A pure endpoint
reader is not required. Between successive prefix lengths $i-1$ and $i$, division
gives trial $i$’s failure factor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent random
choices. The blind calibration theorem is local. Proved here. -/
theorem calibrate {I : Type*} (q s t S T : ℚ) (qp : 0 < q) (st : s ≠ t) (u v : I → ℚ)
    (up : ∀ i, 0 < u i) (vp : ∀ i, 0 < v i) (a b c : I)
    (interA : q < u a ∧ u a < 1) (interB : q < u b ∧ u b < 1) (ab : u a ≠ u b)
    (horizon : (q < u c ∧ u c < 1 ∧ u b ≠ u c ∧ u a ≠ u c) ∨ (u a < u b ∧ v a < v b))
    (one : ∀ i, report q s (u i) = report q S (v i))
    (two : ∀ i, report q t (u i) = report q T (v i)) : s = S ∧ t = T ∧ u = v := by
  let F := fun z : ℚ => 1-z
  let L := fun z : ℚ => q/z-q
  let d := fun z => F z-L z
  have curve z (p : 0<z) : z*L z=q*F z := by dsimp [L,F]; field_simp
  have gap z (h : q<z ∧ z<1) : 0<d z := by
    have p := qp.trans h.1; have g := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)
    apply pos_of_mul_pos_right (a:=z) _ p.le; dsimp [d,F,L]; field_simp; nlinarith
  have lines i : F (u i)-s*d (u i)=F (v i)-S*d (v i) ∧
      F (u i)-t*d (u i)=F (v i)-T*d (v i) := by
    have h:=one i; have g:=two i; dsimp [report] at h g; dsimp [d,L,F]; constructor <;> linarith
  have scale i : (T-S)*d (v i)=(t-s)*d (u i) := by have h:=lines i; linarith only [h.1,h.2]
  have sep : T-S≠0 := by
    intro e; have h:=scale a; rw [e,zero_mul,eq_comm,mul_eq_zero] at h
    exact h.elim (sub_ne_zero.mpr st.symm) (gap _ interA).ne'
  let k:=(t-s)/(T-S); let x:=S*k-s; let y:=x+1-k
  have line i : F (v i)=F (u i)+x*d (u i) ∧ L (v i)=L (u i)+y*d (u i) := by
    have ratio : d (v i)=k*d (u i) := by
      dsimp [k]; rw [div_mul_eq_mul_div]; exact (eq_div_iff sep).2 (by linarith only [scale i])
    have p:=(lines i).1; rw [ratio] at p; dsimp [x,y]; constructor
    · linarith only [p]
    · change F (v i)-L (v i)=k*d (u i) at ratio; dsimp [d] at *; linarith only [p,ratio]
  have poly i (inter : q<u i ∧ u i<1) : (y+x*y)*(u i)^2-x*y*(1+q)*u i+q*(x*y-x)=0 := by
    let z:=u i; let h:=d z; have e:=line i
    have uv : v i=z-x*h := by dsimp [F] at e; linarith only [e.1]
    have orig:=curve z (up i); have alt:=curve (v i) (vp i); rw [e.2,e.1,uv] at alt
    have cancel : h*(y*z-x*L z-x*y*h-q*x)=0 := by linear_combination alt-orig
    have rel := (mul_eq_zero.mp cancel).resolve_left (gap _ inter).ne'
    have dh : z*h=(1-z)*(z-q) := by dsimp [h,d,F]; dsimp [F] at orig; nlinarith only [orig]
    change (y+x*y)*z^2-x*y*(1+q)*z+q*(x*y-x)=0
    linear_combination z*rel+x*orig+x*y*dh
  have root3 (A B C z w v : ℚ) (zw : z≠w) (wv : w≠v) (zv : z≠v)
      (f : A*z^2+B*z+C=0) (g : A*w^2+B*w+C=0) (h : A*v^2+B*v+C=0) : A=0 ∧ B=0 ∧ C=0 := by
    have a : (z-w)*(A*(z+w)+B)=0 := by linear_combination f-g
    have b : (w-v)*(A*(w+v)+B)=0 := by linear_combination g-h
    have m := (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr zw)
    have n := (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr wv)
    have ab : A*(z-v)=0 := by linear_combination m-n
    have az := (mul_eq_zero.mp ab).resolve_right (sub_ne_zero.mpr zv); simp_all
  have applyPoly i (p : q<u i ∧ u i<1) : (y+x*y)*(u i)^2+(-(x*y*(1+q)))*u i+q*(x*y-x)=0 := by
    linear_combination poly i p
  have yz : y=0 := by
    rcases horizon with ⟨cl,ch,bc,ac⟩|⟨ord,vord⟩
    · have co:=root3 _ _ _ _ _ _ ab bc ac (applyPoly a interA) (applyPoly b interB)
        (applyPoly c ⟨cl,ch⟩)
      have mult : x*y*(1+q)=0 := by linarith only [co.2.1]
      have prod := (mul_eq_zero.mp mult).resolve_right (by linarith : 1+q≠0)
      linarith only [co.1,prod]
    · have pp i : u i*v i=(1+x)*(u i)^2-x*(1+q)*u i+x*q := by
        have e:=(line i).1; dsimp only [F,d,L] at e; field_simp [(up i).ne'] at e
        linarith only [e]
      have id : (u a-u b)*(y*((1+x)*(u a+u b)-x*(1+q)))=0 := by
        linear_combination poly a interA-poly b interB
      have pr := (mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr ab)
      rcases mul_eq_zero.mp pr with z|z; · exact z
      have equal : u a*v a=u b*v b := by rw [pp,pp]; linear_combination (u a-u b)*z
      have strict := mul_lt_mul_of_pos_right ord (vp a)
      have also := mul_lt_mul_of_pos_left vord (up b); linarith
  have xz : x=0 := by
    have eq := poly a interA; rw [yz] at eq; ring_nf at eq
    exact (mul_eq_zero.mp (show q*x=0 by linarith only [eq])).resolve_left qp.ne'
  have kz : k=1 := by dsimp [y] at yz; linarith
  have ss : s=S := by dsimp [x] at xz; rw [kz] at xz; linarith
  have tt : t=T := by have h:=(div_eq_one_iff_eq sep).1 kz; linarith
  refine ⟨ss,tt,?_⟩; funext i; have eq := (line i).1; dsimp [F] at eq
  rw [xz,zero_mul] at eq; linarith

/-- **One interior cut can hide different success rates and two different pairs of readers.**
Both experiments have the same nonzero failure probability and use strictly
mixed endpoint choices. The prefix product is different but both recorded
masses agree. The two-cut ordered calibration cannot be replaced by one cut.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
one-cut ambiguity is local. Proved here. -/
theorem single : report (1/8) (1/3) (1/2)=report (1/8) (3/38) (3/5) ∧
    report (1/8) (2/3) (1/2)=report (1/8) (9/19) (3/5) := by norm_num [report]

end ScanMix
