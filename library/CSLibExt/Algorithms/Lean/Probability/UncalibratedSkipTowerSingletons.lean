/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Censored singleton survivors at skip-tower levels -/

@[expose] public section
namespace SkipTower

/-- **The relative frequency of an isolated tower uses its odds of reaching the level.**
Independent geometric towers with promotion probabilities strictly between zero
and one are monitored by named detectors with positive gains. For a nonempty finite bank
at a positive level $l$, weight each singleton outcome by the surviving detector’s gain
and normalize. The shared factor cancels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives independent random
choices. The gain-weighted singleton profile is local. Defined here. -/
def score (g p : ℚ) (l : Nat) := g*p^l/(1-p^l)

/-- **A level's singleton masses differ from its odds scores by one common factor.**
Among finitely many keys and at a positive level, to report one named key, that key must survive
and every other tower must stop
below the level. Site-dependent gain is applied only to the surviving label.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent trials.
The singleton factorization is local. Proved here. -/
theorem singleton {I : Type*} [Fintype I] [DecidableEq I] (g p : I → ℚ)
    (rate : ∀ i, 0 < p i ∧ p i < 1) (l : Nat) (pos : 0 < l) :
    ∃ c>0,∀ i,g i*(p i)^l*(∏ j ∈ Finset.univ.erase i,(1-(p j)^l))=c*score (g i) (p i) l := by
  refine ⟨∏ j,(1-(p j)^l),Finset.prod_pos (fun i _ => sub_pos.mpr
    (pow_lt_one₀ (rate i).1.le (rate i).2 pos.ne')),?_⟩; intro i
  rw [←Finset.prod_erase_mul Finset.univ (fun j => 1-(p j)^l) (Finset.mem_univ i)]
  dsimp only [score]; field_simp [(sub_pos.mpr (pow_lt_one₀ (rate i).1.le (rate i).2 pos.ne')).ne']

/-- **Three distinct promotion probabilities anchor both tower and detector calibrations.**
Compare normalized singleton label frequencies at levels one, two and four;
each level may have its own normalization. Three distinct rates anywhere in the
bank force every site's promotion probability, and leave just one multiplier
shared by all detector gains. No absolute survivor frequencies are read.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent trials.
The three-level inverse is local. Proved here. -/
theorem calibrate {I : Type*} (p P g G : I → ℚ) (v : ∀ i, 0 < p i ∧ p i < 1 ∧ 0 < g i)
    (V : ∀ i, 0 < P i ∧ P i < 1 ∧ 0 < G i) (a b c : I)
    (ab : p a ≠ p b) (ac : p a ≠ p c) (bc : p b ≠ p c) :
    (∀ l ∈ [1,2,4],∃ k>0,∀ i,score (G i) (P i) l=k*score (g i) (p i) l) ↔
      p=P ∧ ∃ k>0,∀ i,G i=k*g i := by
  let x := fun p : ℚ => p/(1+p)
  let D := fun t : ℚ => 1-2*t+2*t^2
  have pos t (h : 0<t) : 0<x t := div_pos h (by linarith)
  have dp t : 0<D t := by dsimp [D]; nlinarith [sq_nonneg (2*t-1)]
  have inj t u (tp : 0<t) (up : 0<u) (e : x t=x u) : t=u := by
    have eq:=(div_eq_div_iff (by linarith : 1+t≠0) (by linarith : 1+u≠0)).1 e; nlinarith
  have step g t l (tp : 0<t) (lt : t<1) (n : 0<l) : score g t (2*l)=score g t l*x (t^l) := by
    have h:=pow_lt_one₀ tp.le lt n.ne'; have hp:=pow_pos tp l; dsimp [score,x]; rw [two_mul,pow_add]
    rw [show 1-t^l*t^l=(1-t^l)*(1+t^l) by ring]
    field_simp [(sub_pos.mpr h).ne',show 1+t^l≠0 by linarith,
      show 1-t^l*t^l≠0 by nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0<1+t^l)]]
  constructor
  · intro obs; obtain ⟨k,hk,h₁⟩:=obs 1 (by simp); obtain ⟨l,hl,h₂⟩:=obs 2 (by simp)
    obtain ⟨m,hm,h₄⟩:=obs 4 (by simp)
    have sp i j (n : 0<j) : 0<score (g i) (p i) j := div_pos (mul_pos (v i).2.2 (pow_pos (v i).1 _))
      (sub_pos.mpr (pow_lt_one₀ (v i).1.le (v i).2.1 n.ne'))
    have ratio i j (jj : 0<j) k l (kp : 0<k) (s : score (G i) (P i) j=k*score (g i) (p i) j)
        (t : score (G i) (P i) (2*j)=l*score (g i) (p i) (2*j)) :
        x ((P i)^j)=(l/k)*x ((p i)^j) := by
      rw [step _ _ _ (V i).1 (V i).2.1 jj,step _ _ _ (v i).1 (v i).2.1 jj,s] at t
      apply mul_left_cancel₀ (sp i j jj).ne'; field_simp [kp.ne']; linear_combination t
    let A:=l/k; let B:=m/l; have ap : 0<A := div_pos hl hk; have bp : 0<B := div_pos hm hl
    have xx i : x (P i)=A*x (p i) := by
      simpa only [pow_one] using ratio i 1 (by decide) k l hk (h₁ i) (h₂ i)
    have yy i := ratio i 2 (by decide) l m hl (h₂ i) (h₄ i)
    have square z (h : 0<z) : x (z^2)= (x z)^2/D (x z) := by
      apply (eq_div_iff (dp _).ne').2
      dsimp [x,D]; field_simp [show 1+z≠0 by linarith,show 1+z^2≠0 by positivity]; ring
    have polynomial i : A^2*D (x (p i))=B*D (A*x (p i)) := by
      have e:=yy i; rw [square _ (V i).1,square _ (v i).1,xx] at e
      change _=B*_ at e; field_simp [(dp _).ne'] at e
      apply mul_right_cancel₀ (pow_pos (pos _ (v i).1) 2).ne'; linear_combination e
    have root t (i : I) (e : t=x (p i)) :
        2*A^2*(1-B)*t^2+2*(A*B-A^2)*t+(A^2-B)=0 := by
      subst t; have v:=polynomial i; dsimp [D] at v; linear_combination v
    have different i j (ne : p i≠p j) : x (p i)≠x (p j) := fun e => ne (inj _ _ (v i).1 (v j).1 e)
    have quad (U V W x y z : ℚ) (xy : x≠y) (xz : x≠z) (yz : y≠z)
        (r : U*x^2+V*x+W=0) (s : U*y^2+V*y+W=0) (t : U*z^2+V*z+W=0) : U=0 ∧ W=0 := by
      have one : (x-y)*(U*(x+y)+V)=0 := by linear_combination r-s
      have two : (y-z)*(U*(y+z)+V)=0 := by linear_combination s-t
      have l:=(mul_eq_zero.mp one).resolve_left (sub_ne_zero.mpr xy)
      have h:=(mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr yz)
      have zero : U*(x-z)=0 := by linear_combination l-h
      have u:=(mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr xz)
      rw [u,zero_mul,zero_add] at l; rw [u,l] at r; simpa [u] using And.intro u r
    obtain ⟨cf,cn⟩:=quad _ _ _ _ _ _ (different _ _ ab) (different _ _ ac) (different _ _ bc)
      (root _ a rfl) (root _ b rfl) (root _ c rfl)
    have bz := (mul_eq_zero.mp cf).resolve_left (mul_pos (by norm_num) (sq_pos_of_pos ap)).ne'
    have be : B=1 := by linarith only [bz]
    have zz : (A-1)*(A+1)=0 := by nlinarith only [cn,be]
    have ae := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (by linarith : A+1≠0))
    have pp : p=P := by funext i; apply inj _ _ (v i).1 (V i).1; simp [xx,ae]
    subst P; refine ⟨rfl,k,hk,?_⟩; intro i; have e:=h₁ i; dsimp [score] at e
    field_simp [(sub_pos.mpr (v i).2.1).ne'] at e
    exact mul_right_cancel₀ (v i).1.ne' (by linarith only [e])
  · rintro ⟨rfl,k,hk,gg⟩ l _; exact ⟨k,hk,fun i => by rw [gg]; dsimp [score]; ring⟩

/-- **Two rate levels have at most one additional positive scale, with an explicit phase test.**
Use transformed rates $p/(1+p)$, which lie strictly between zero and one half.
The level-one-to-two ratios fix these coordinates up to a multiplier. On a
bank with just two distinct coordinates $r<s$, the level-four ratio allows a
different physical multiplier precisely under the two conditions below. The
first is a strict boundary from the larger rate; the second excludes a merger
of the two algebraic solutions. No detector normalization is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent
promotions. The two-rate feasibility boundary is local. Proved here. -/
theorem twoRates (r s : ℚ) (rp : 0 < r) (rs : r < s) (sh : s < 1 / 2) :
    let D := fun z : ℚ => 1-2*z+2*z^2
    let second := (1-r-s)/(r+s-2*r*s)
    let fits := fun h : ℚ => 0<h ∧ h*s<1/2 ∧ D (h*r)*D s=D (h*s)*D r
    (∀ h,fits h ↔ h=1 ∨ h=second ∧ s*(1-2*s)<r) ∧
      ((∃ h,fits h ∧ h≠1) ↔ s*(1-2*s)<r ∧ 2*(r+s-r*s)≠1) := by
  intro D second fits
  have sp:=rp.trans rs; have l : 0<r+s-2*r*s := by nlinarith [mul_pos rp (show 0<1-2*s by linarith)]
  have top : 0<1-r-s := by linarith
  have mul : second*(r+s-2*r*s)=1-r-s := div_mul_cancel₀ _ l.ne'
  have phy : second*s<1/2 ↔ s*(1-2*s)<r := by
    dsimp [second]; rw [div_mul_eq_mul_div,div_lt_iff₀ l]
    constructor <;> intro h <;> linarith only [h]
  have solve h : fits h ↔ h=1 ∨ h=second ∧ s*(1-2*s)<r := by
    constructor
    · rintro ⟨hp,cap,e⟩; by_cases one : h=1; · exact Or.inl one
      have z : (2*(s-r)*(h-1))*(h*(r+s-2*r*s)-(1-r-s))=0 := by dsimp [D] at e; linear_combination -e
      have inner := (mul_eq_zero.mp z).resolve_left (mul_ne_zero
        (mul_pos (by norm_num) (sub_pos.mpr rs)).ne'
        (sub_ne_zero.mpr one))
      have eq : h=second := (eq_div_iff l.ne').2 (sub_eq_zero.mp inner)
      exact Or.inr ⟨eq,phy.1 (eq ▸ cap)⟩
    · rintro (rfl|⟨rfl,small⟩)
      · exact ⟨by decide,by simpa only [one_mul] using sh,by simp [mul_comm]⟩
      refine ⟨div_pos top l,phy.2 small,?_⟩; dsimp [D]
      linear_combination -2*(s-r)*(second-1)*mul
  have ne : second≠1 ↔ 2*(r+s-r*s)≠1 := by
    apply not_congr; constructor
    · intro e; have p:=(div_eq_one_iff_eq l.ne').1 e; linarith only [p]
    · intro e; apply (div_eq_one_iff_eq l.ne').2; linarith only [e]
  refine ⟨solve,?_⟩; constructor
  · rintro ⟨h,ok,one⟩; obtain ⟨rfl,small⟩ := (solve h).1 ok |>.resolve_left one
    exact ⟨small,ne.1 one⟩
  · rintro ⟨small,other⟩; exact ⟨second,(solve _).2 (Or.inr ⟨rfl,small⟩),ne.2 other⟩

/-- **Two distinct rates can still hide a different bank at all three levels.**
All rates are interior and both detectors retain positive gain.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized trials.
The two-site ambiguity is local. Proved here. -/
theorem twin :
    let p := fun b : Bool => if b then (5/14 : ℚ) else 1/4
    let P := fun b : Bool => if b then (15/23 : ℚ) else 3/7
    let G := fun b : Bool => if b then (8/27 : ℚ) else 4/9
    p false≠P false ∧ ∀ l ∈ [1,2,4],∃ k>0,∀ b,score (G b) (P b) l=k*score 1 (p b) l := by
  intro p P G; constructor; · norm_num [p,P]
  intro l m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨1,by norm_num,fun b => by cases b <;> norm_num [score,p,P,G]⟩
  · exact ⟨3/2,by norm_num,fun b => by cases b <;> norm_num [score,p,P,G]⟩
  · exact ⟨459/116,by norm_num,fun b => by cases b <;> norm_num [score,p,P,G]⟩

end SkipTower
