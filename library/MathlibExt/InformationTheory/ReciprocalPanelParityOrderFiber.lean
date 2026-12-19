/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Parity readings of two reciprocal odds pairs

Interpretation (not proved here): four independent votes have success odds proportional to
$u,1/u,v,1/v$ under a common positive tilt $t$. With $a=u+1/u$, $b=v+1/v$ and the tilt
coordinate $x=t+1/t\ge2$, the left side of the identity in
`reciprocal_panel_parity_order_fiber` is the chance that the number of positive votes is odd,
by the parity formula for independent votes. The theorem then says that this chance peaks at
$k=\sqrt{ab}$, that its order over tilts determines exactly $ab$, and that, given the peak
coordinate $k$, three readings at $k,2k,3k$ with an unknown common affine calibration of
strictly positive gain recover the unordered pair $a,b$, while two may not.
-/

namespace InformationTheory

private noncomputable def oddFour (a b x : ℝ) := (a+b)*x/((x+a)*(x+b))

private theorem odd_compare {a b x y : ℝ} (pa : 0 < a) (pb : 0 < b) (px : 0 < x) (py : 0 < y) :
    oddFour a b x≤oddFour a b y ↔ 0≤(y-x)*(a*b-x*y) := by
  dsimp [oddFour]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (a+b)*y*((x+a)*(x+b))-(a+b)*x*((y+a)*(y+b))=(a+b)*((y-x)*(a*b-x*y)) := by ring
  rw [← sub_nonneg,e,mul_nonneg_iff_of_pos_left (add_pos pa pb)]

/-- **Ordinal parity readings of two reciprocal odds pairs lose one shape parameter.**
Let $R(A,B,x)=\frac{(A+B)\,x}{(x+A)(x+B)}$. For all $u,v,t>0$,

$$\frac12\left(1-\frac{1-tu}{1+tu}\cdot\frac{1-t/u}{1+t/u}\cdot\frac{1-tv}{1+tv}
\cdot\frac{1-t/v}{1+t/v}\right)
=R\left(u+\frac1u,\,v+\frac1v,\,t+\frac1t\right).$$

Let $a,b,c,d\ge2$ and $k=\sqrt{ab}$. Then $k\ge2$, and $R(a,b,x)<R(a,b,k)$ for every $x\ge2$
with $x\ne k$. The functions $R(a,b,\cdot)$ and $R(c,d,\cdot)$ order $[2,\infty)$ alike (for all
$x,y\ge2$, $R(a,b,x)\le R(a,b,y)$ exactly when $R(c,d,x)\le R(c,d,y)$) if and only if $ab=cd$.
If $ab=cd$, there are reals $z,Z$ and $g,G>0$ with $z+g\,R(a,b,x)=Z+G\,R(c,d,x)$ for
$x=k,2k,3k$ if and only if $\{a,b\}=\{c,d\}$. Moreover, there are $z$ and $g>0$ with
$z+g\,R(2,8,x)=R(4,4,x)$ for $x=4$ and $x=8$ but not for $x=12$ (here $2\cdot8=4\cdot4$, so $k=4$).

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.24, p. 179, for binary observations with a given success probability.
Proved here: the ordering, peak and calibration test for reciprocal heterogeneous odds pairs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_panel_parity_order_fiber {a b c d : ℝ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    let R := fun A B x : ℝ => (A+B)*x/((x+A)*(x+B))
    let k := Real.sqrt (a*b)
    (∀ u v t : ℝ, 0<u → 0<v → 0<t →
      (1-((1-t*u)/(1+t*u))*((1-t/u)/(1+t/u))*((1-t*v)/(1+t*v))*((1-t/v)/(1+t/v)))/2=
      R (u+1/u) (v+1/v) (t+1/t)) ∧
    (2≤k ∧ ∀ x≥2,x≠k → R a b x<R a b k) ∧
    ((∀ x≥2,∀ y≥2,(R a b x≤R a b y ↔ R c d x≤R c d y)) ↔ a*b=c*d) ∧
    (a*b=c*d → ((∃ z g Z G : ℝ, 0<g ∧ 0<G ∧ ∀ x∈({k,2*k,3*k} : Set ℝ),
      z+g*R a b x=Z+G*R c d x) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c))) ∧
    (∃ z g : ℝ, 0<g ∧ (∀ x∈({4,8} : Set ℝ),z+g*R 2 8 x=R 4 4 x) ∧
      z+g*R 2 8 12≠R 4 4 12) := by
  let k := Real.sqrt (a*b); let l := Real.sqrt (c*d)
  have helper {A B : ℝ} (p : 2≤A) (q : 2≤B) :
      let s := Real.sqrt (A*B); 2≤s ∧ ∀ x≥2,x≠s → oddFour A B x<oddFour A B s := by
    let s := Real.sqrt (A*B); have pA : 0<A := by linarith
    have pB : 0<B := by linarith
    have pos : 0<s := Real.sqrt_pos.mpr (mul_pos pA pB)
    have ss : s^2=A*B := Real.sq_sqrt (mul_pos pA pB).le
    have lo : 2≤s := by
      apply (Real.le_sqrt (by norm_num) (mul_pos pA pB).le).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)]
    refine ⟨lo,?_⟩; intro x xp ne; apply lt_of_not_ge; rw [odd_compare pA pB pos (by linarith)]
    rw [← ss]; nlinarith only [mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  have opt := helper ha hb; have opt' := helper hc hd
  have kp : 0<k := by linarith [opt.1]
  have ks : k^2=a*b := Real.sq_sqrt (by positivity)
  have ls : l^2=c*d := Real.sq_sqrt (by positivity)
  refine ⟨?_,opt,⟨?_,?_⟩,?_,?_⟩
  · intro u v t pu pv pt; dsimp only; field_simp; ring
  · intro eqn; by_cases kl : k=l
    · linarith only [ks,ls,congrArg (fun x : ℝ => x^2) kl]
    · have e := (eqn l opt'.1 k opt.1).mp (opt.2 l opt'.1 (Ne.symm kl)).le
      exact False.elim ((not_le.mpr (opt'.2 k opt.1 kl)) e)
  · intro prod x hx y hy; change oddFour a b x≤oddFour a b y ↔ oddFour c d x≤oddFour c d y
    rw [odd_compare (by linarith) (by linarith) (by linarith) (by linarith),
      odd_compare (by linarith) (by linarith) (by linarith) (by linarith),prod]
  · intro prod; constructor
    · rintro ⟨z,g,Z,G,pg,pG,eqn⟩
      have transform (A B S : ℝ) (pos : 0<S) (AB : k^2=A*B) (sum : S=(A+B)/k)
          (posA : 0<A) (posB : 0<B) (j : ℝ) (jp : 0<j) :
          oddFour A B (j*k)=S/(S+(j+1/j)) := by
        dsimp [oddFour]; have s := (div_eq_iff kp.ne').mp sum.symm
        rw [show (j*k+A)*(j*k+B)=(j*k)^2+j*k*(A+B)+A*B by ring, s,← AB]
        field_simp; ring
      let U := (a+b)/k; let V := (c+d)/k
      have u : 0<U := div_pos (by linarith) kp; have v : 0<V := div_pos (by linarith) kp
      have ev (j : ℝ) (pj : 0<j) (mem : j*k∈({k,2*k,3*k} : Set ℝ)) :
          z+g*(U/(U+(j+1/j)))=Z+G*(V/(V+(j+1/j))) := by
        have h := eqn _ mem; change z+g*oddFour a b (j*k)=Z+G*oddFour c d (j*k) at h
        rwa [transform a b U u ks rfl (by linarith) (by linarith) j pj,
          transform c d V v (ks.trans prod) rfl (by linarith) (by linarith) j pj] at h
      have e1 := ev 1 (by norm_num) (by simp); have e2 := ev 2 (by norm_num) (by simp)
      have e3 := ev 3 (by norm_num) (by simp); norm_num at e1 e2 e3
      let l := z-Z; let m := (z-Z)*(U+V)+g*U-G*V; let n := (z-Z+g-G)*U*V
      have poly (x : ℝ) (px : 0<x) (h : z+g*(U/(U+x))=Z+G*(V/(V+x))) :
          l*x^2+m*x+n=0 := by
        dsimp [l,m,n]; field_simp at h; linear_combination h
      have r1 := poly 2 (by norm_num) e1; have r2 := poly (5/2) (by norm_num) e2
      have r3 := poly (10/3) (by norm_num) e3
      have zero : l=0 := by linarith only [r1,r2,r3]
      have zm : m=0 := by linarith only [r1,r2,zero]
      have zn : n=0 := by linarith only [r1,zero,zm]
      have zz := sub_eq_zero.mp zero; dsimp [n] at zn; rw [zz] at zn
      have gg : g=G := by
        have t := (mul_eq_zero.mp ((mul_eq_zero.mp zn).resolve_right v.ne')).resolve_right u.ne'
        linarith only [t]
      have eqUV : U=V := by
        dsimp [m] at zm; rw [zz,gg] at zm
        apply mul_left_cancel₀ pG.ne'; linarith only [zm]
      have sum : a+b=c+d := (div_left_inj₀ kp.ne').mp eqUV
      have e : (a-c)*(a-d)=0 := by linear_combination a*sum-prod
      rcases mul_eq_zero.mp e with h|h
      · exact Or.inl ⟨sub_eq_zero.mp h,by linarith⟩
      · exact Or.inr ⟨sub_eq_zero.mp h,by linarith⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨0,1,0,1,by norm_num,by norm_num,fun _ _ => rfl⟩
      · refine ⟨0,1,0,1,by norm_num,by norm_num,fun x _ => ?_⟩; dsimp only; ring
  · let o := fun x : ℝ => oddFour 2 8 x; let r := fun x : ℝ => oddFour 4 4 x
    let g := (r 4-r 8)/(o 4-o 8); let z := r 4-g*o 4
    refine ⟨z,g,by norm_num [g,o,r,oddFour],?_,by norm_num [z,g,o,r,oddFour]⟩
    intro x h; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl <;> norm_num [z,g,o,r,oddFour]

end InformationTheory
