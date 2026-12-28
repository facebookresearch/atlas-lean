/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Three cutoffs and the closed form of a champion's drift

Reading (not formalized here). A champion starts at the bottom grade. Each tick a new iid
score challenges it; it is replaced by a higher score with probability $a$ and by a lower one
with probability $b$, where $0<b<a<1$. At a cutoff where the challenger CDF is $x$, the
incumbent CDF updates by $H\mapsto rH+bx$ with $r=1-a+(a-b)x$, so after $m$ unobserved ticks
its drop is $a(1-x)r^m$, which equals $V(a,b,m,r)$ in `three_cutoff_champion_age`. In that
reading, $r$ is read off from the ratio of consecutive drops and each fit implies its own
challenger CDF $x = (r - 1 + a)/(a - b)$ at a cutoff: part (1) says three cutoffs determine
both rates and the warm-up, and part (2) gives two rate pairs, with warm-ups one tick apart,
whose drops agree at two shared relaxation factors $r \in \{2/3, 3/4\}$. This module proves only
the statement about $V$.

## References

* [R. O'Donnell, *Analysis of Boolean Functions* (Definition 8.1, p. 207)][odonnell2021boolean]
  (finite probability space with full support and its product law, the setting of the reading)
-/

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem bent (v x y z : ℝ) (px : 0 < x) (xy : x < y) (yz : y < z) (zv : z < v) (n : ℕ) :
    let f := fun k (t : ℝ) => (v-t)/t^k
    let D := fun k a b => (f k a-f k b)/(b-a)
    0<D n y z ∧ D n y z≤D n x y ∧ (0<n → D n y z<D n x y) := by
  intro f D; have py := px.trans xy; have pz := py.trans yz
  have pos k t (pt : 0<t) (tv : t<v) : 0<f k t := div_pos (sub_pos.mpr tv) (pow_pos pt _)
  have step k a b (pa : 0<a) (ab : a<b) : D (k+1) a b=(D k a b+f k b/b)/a := by
    dsimp only [D,f]; rw [pow_succ,pow_succ]; field_simp [pa.ne',(pa.trans ab).ne',
      (sub_pos.mpr ab).ne']; ring
  induction n with
  | zero =>
    have one a b (lt : a<b) : D 0 a b=1 := by dsimp [D,f]; field_simp [(sub_pos.mpr lt).ne']; ring
    simp [one _ _ xy,one _ _ yz]
  | succ n ih =>
    have dpos : 0<(f n y-f n z)/(z-y) := ih.1
    have fall : f n z<f n y := by have h := (lt_div_iff₀ (sub_pos.mpr yz)).mp dpos; linarith
    have ratio : f n z/z<f n y/y := by
      apply (div_lt_div_iff₀ pz py).mpr
      exact (mul_lt_mul_of_pos_right fall py).trans
        (mul_lt_mul_of_pos_left yz (pos n y py (yz.trans zv)))
    rw [step _ _ _ py yz,step _ _ _ px xy]
    have a := add_pos ih.1 (div_pos (pos n z pz zv) pz)
    have lt := add_lt_add_of_le_of_lt ih.2.1 ratio
    have g := (div_lt_div_of_pos_right lt py).trans
      ((div_lt_div_iff_of_pos_left (a.trans lt) py px).mpr xy)
    exact ⟨div_pos a py,g.le,fun _ => g⟩

/-- **Three points identify the parameters of $\frac{a}{a-b}(1-b-r)\,r^m$; two need not.**
Let $V(a,b,m,r)=\frac{a}{a-b}(1-b-r)\,r^m$ for real $a,b,r$ and $m\in\mathbb N$.
(1) Let $a,b,A,B,r,s,t$ be real with $0<r<s<t$, $0<b<a$, $0<B<A$, $t<1-b$ and $t<1-B$, and let
$m,n\in\mathbb N$. If $V(a,b,m,j)=V(A,B,n,j)$ for $j=r,s,t$, then $a=A$, $b=B$ and $m=n$.
(2) The pairs $(a,b)=(3/5,1/5)$ and $(5/14,5/24)$ both satisfy $0<b<a<1$, $1-a<2/3$ and
$3/4<1-b$. For all $m,k\in\mathbb N$ and $r\in\{2/3,3/4\}$,
$V(3/5,1/5,m+k,r)=V(5/14,5/24,m+1+k,r)$.

Both parts of the theorem are proved here.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (Definition 8.1,
p. 207)][odonnell2021boolean]. -/
theorem three_cutoff_champion_age :
    let V := fun (a b : ℝ) (m : ℕ) (r : ℝ) => (a/(a-b))*(1-b-r)*r^m
    let legal := fun (a b r s : ℝ) => 0<b ∧ b<a ∧ a<1 ∧ 1-a<r ∧ s<1-b
    (∀ a b A B r s t : ℝ,∀ m n : ℕ,0<r → r<s → s<t → 0<b → b<a → t<1-b →
      0<B → B<A → t<1-B →
      V a b m r=V A B n r → V a b m s=V A B n s → V a b m t=V A B n t →
      a=A ∧ b=B ∧ m=n) ∧
      ∀ m : ℕ, legal (3/5) (1/5) (2/3) (3/4) ∧ legal (5/14) (5/24) (2/3) (3/4) ∧
        ∀ k : ℕ,∀ r∈({2/3,3/4}:Set ℝ),V (3/5) (1/5) (m+k) r=V (5/14) (5/24) (m+1+k) r := by
  intro V legal; constructor
  · intro a b A B r s t m n pr rs st pb ba tb pB BA tB x y z
    let H := a/(a-b); let G := A/(A-B); let v := 1-b; let w := 1-B
    have hp : 0<H := div_pos (pb.trans ba) (sub_pos.mpr ba)
    have gp : 0<G := div_pos (pB.trans BA) (sub_pos.mpr BA)
    have ps := pr.trans rs; have pt := ps.trans st
    have no (m n : ℕ) (H G v w : ℝ) (ph : 0<H) (tv : t<v) (lt : m<n)
        (eq : ∀ j∈({r,s,t}:Set ℝ),H*(v-j)*j^m=G*(w-j)*j^n) : False := by
      let d := n-m; have pos : 0<d := Nat.sub_pos_of_lt lt
      have line j (hj : j∈({r,s,t}:Set ℝ)) (pj : 0<j) : H*((v-j)/j^d)=G*(w-j) := by
        have q := eq j hj; rw [show n=d+m by dsimp [d]; omega,pow_add] at q
        have e : H*(v-j)=G*(w-j)*j^d := mul_right_cancel₀ (pow_pos pj m).ne' (by linarith only [q])
        rw [←mul_div_assoc]; exact (div_eq_iff (pow_pos pj d).ne').mpr e
      let f := fun j => (v-j)/j^d
      have p1 : H*f r=G*(w-r) := line r (by simp) pr
      have p2 : H*f s=G*(w-s) := line s (by simp) ps
      have p3 : H*f t=G*(w-t) := line t (by simp) pt
      have slope x y (xy : x<y) (h1 : H*f x=G*(w-x)) (h2 : H*f y=G*(w-y)) :
          (f x-f y)/(y-x)=G/H := by
        apply (div_eq_div_iff (sub_pos.mpr xy).ne' ph.ne').mpr; linarith only [h1,h2]
      have strict := (bent v r s t pr rs st tv d).2.2 pos
      change (f s-f t)/(t-s)<(f r-f s)/(s-r) at strict
      rw [slope _ _ rs p1 p2,slope _ _ st p2 p3] at strict; exact lt_irrefl _ strict
    have all j (mem : j∈({r,s,t}:Set ℝ)) : H*(v-j)*j^m=G*(w-j)*j^n := by
      rcases mem with e|e|e <;> subst j <;> assumption
    have mn : m=n := le_antisymm
      (le_of_not_gt (fun h => no n m G H w v gp tB h (fun j hj => (all j hj).symm)))
      (le_of_not_gt (fun h => no m n H G v w hp tb h all))
    subst n
    have a1 := mul_right_cancel₀ (pow_pos pr m).ne' (all r (by simp))
    have a2 := mul_right_cancel₀ (pow_pos ps m).ne' (all s (by simp))
    have hg : H=G := by apply mul_left_cancel₀ (sub_pos.mpr rs).ne'; linarith only [a1,a2]
    rw [←hg] at a1; have vw := mul_left_cancel₀ hp.ne' a1
    have bB : b=B := by dsimp only [v,w] at vw; linarith
    subst B; have eq := (div_eq_div_iff (sub_pos.mpr ba).ne' (sub_pos.mpr BA).ne').mp hg
    exact ⟨mul_right_cancel₀ pb.ne' (by linarith only [eq]),rfl,rfl⟩
  · intro m; refine ⟨by norm_num [legal],by norm_num [legal],?_⟩; intro k r hr
    rcases hr with e|e <;> subst r <;> dsimp only [V] <;>
      rw [show m+1+k=(m+k)+1 by omega,pow_succ] <;> norm_num <;> ring

end MathlibExt.Probability
