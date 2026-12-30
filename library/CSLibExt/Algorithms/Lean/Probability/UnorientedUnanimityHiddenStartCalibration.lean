/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # An unlabelled agreement detector with unreported starting size -/

@[expose] public section
namespace BlindUnanimity

/-- **An unoriented agreement counts both monochromatic outcomes.**
At size k take independent binary draws from the same coin of bias p. Only
whether every draw agrees is reported, without its sign. The register sums
the all-success and all-failure probabilities for positive k; its algebraic
value at zero is two, not a probability for an empty panel.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent draws.
The unlabelled panel register is local. Defined here. -/
noncomputable def agree (p : ℝ) (k : ℕ) := p^k+(1-p)^k

/-- **An affine detector reports agreement at a known offset from the hidden initial size.**
The natural parameter n denotes initial size n plus one. At offset j the
reading is a fixed real floor plus a common gain times the unlabelled
agreement at size n plus one plus j. A physical detector has positive gain;
the algebraic register permits arbitrary real floor and gain.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
trials. The hidden-size detector is local. Defined here. -/
noncomputable def readout (p g f : ℝ) (n j : ℕ) := f+g*agree p (n+1+j)

private theorem delta (p g f : ℝ) (n j : ℕ) :
    readout p g f n j-readout p g f n (j+1)=g*(p*(1-p))*agree p (n+j) := by
  dsimp [readout,agree]; rw [show n+1+j=n+j+1 by omega,show n+1+(j+1)=(n+j+1)+1 by omega]
  simp only [pow_succ]; ring

private theorem rec2 (p : ℝ) (k : ℕ) : agree p (k+2)=agree p (k+1)-p*(1-p)*agree p k := by
  simp only [agree,pow_succ]; ring

private theorem ap (p : ℝ) (pos : 0 < p) (small : p < 1) (k : ℕ) : 0<agree p k := by
  dsimp [agree]; positivity

private theorem inc (p : ℝ) (pos : 0 < p) (small : p < 1) (off : p ≠ 1 - p) :
    StrictMono (fun n : ℕ => agree p (n+1)/agree p n) := by
  apply strictMono_nat_of_lt_succ; intro n
  apply (div_lt_div_iff₀ (ap p pos small n) (ap p pos small (n+1))).mpr
  have yes : 0<(p^n*(1-p)^n)*(p-(1-p))^2 := by positivity [sub_ne_zero.mpr off]
  dsimp [agree]; simp only [pow_succ]; nlinarith only [yes]

/-- **Four consecutive readings identify size, bias up to reversal, gain, and floor.**
Both candidate coins are strictly interior and the reference bias differs
from its complement. Each starts at an unknown positive integer panel size
and has its own positive gain and arbitrary constant floor. Agreement of the
four readings at offsets zero through three is equivalent to agreement of
both starting sizes and both detector constants, with the bias unchanged or
complemented. There is no bound on either starting size.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies repeated trials. The
four-reading inverse is local. Proved here. -/
theorem four (p q g h a b : ℝ) (n m : ℕ) (pp : 0 < p) (pl : p < 1)
    (qp : 0 < q) (ql : q < 1) (gp : 0 < g) (hp : 0 < h) (off : p ≠ 1 - p) :
    (∀ j ≤ 3, readout p g a n j=readout q h b m j) ↔
    n=m ∧ g=h ∧ a=b ∧ (p=q ∨ p=1-q) := by
  constructor
  · intro obs; let G:=g*(p*(1-p)); let H:=h*(q*(1-q))
    have D (i : ℕ) (hi : i≤2) : G*agree p (n+i)=H*agree q (m+i) := by
      rw [show G*agree p (n+i)=_ from (delta p g a n i).symm,
        show H*agree q (m+i)=_ from (delta q h b m i).symm,obs i (by omega),obs (i+1) (by omega)]
    have z:=D 0 (by decide); simp only [Nat.add_zero] at z
    have o:=D 1 (by decide); have t:=D 2 (by decide)
    rw [rec2,rec2] at t
    have scale : 0<G*agree p n := mul_pos (mul_pos gp (mul_pos pp (sub_pos.mpr pl))) (ap p pp pl n)
    have match' : (p*(1-p)-q*(1-q))*(G*agree p n)=0 := by
      linear_combination -t+o-q*(1-q)*z
    have same := sub_eq_zero.mp ((mul_eq_zero.mp match').resolve_right scale.ne')
    have root : (p-q)*(p-(1-q))=0 := by linear_combination -same
    have either : p=q ∨ p=1-q := (mul_eq_zero.mp root).imp sub_eq_zero.mp sub_eq_zero.mp
    have eq k : agree q k=agree p k := by
      rcases either with rfl|e
      · rfl
      · simp [agree,e,add_comm]
    rw [eq] at o z
    have dg : G≠0 := (mul_pos gp (mul_pos pp (sub_pos.mpr pl))).ne'
    have ratio : agree p (n+1)/agree p n=agree p (m+1)/agree p m := by
      rw [div_eq_div_iff (ap p pp pl n).ne' (ap p pp pl m).ne']; apply mul_left_cancel₀ dg
      linear_combination agree p m*o-agree p (m+1)*z
    have nm:=(inc p pp pl off).injective ratio; subst m
    have coeff:=mul_right_cancel₀ (ap p pp pl n).ne' z
    have gh : g=h := by
      dsimp [G,H] at coeff; rw [←same] at coeff
      exact mul_right_cancel₀ (mul_pos pp (sub_pos.mpr pl)).ne' coeff
    have f:=obs 0 (by decide); simp only [readout,eq,←gh] at f; exact ⟨rfl,gh,by linarith,either⟩
  · rintro ⟨rfl,rfl,rfl,hp⟩ j _; rcases hp with rfl|e; · rfl
    simp [readout,agree,e,add_comm]

/-- **Two fair-coin readings identify the floor and the gain multiplied by the size factor.**
At bias one half, two detectors with arbitrary real gains and floors and
possibly different starting sizes give the same first two readings exactly
when their floors agree and their gains divided by two to their respective
hidden size parameters agree. The first actual panel has size one plus its
parameter.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite coin draws.
The fair-coin ambiguity is local. Proved here. -/
theorem fair (g h a b : ℝ) (n m : ℕ) :
    (∀ j ≤ 1,readout (1/2) g a n j=readout (1/2) h b m j) ↔
      a=b ∧ g*(1/2)^n=h*(1/2)^m := by
  have f (g a : ℝ) (n j : ℕ) : readout (1/2) g a n j=a+(g*(1/2)^n)*(1/2)^j := by
    simp only [readout,agree,pow_add,pow_one]; norm_num; ring
  simp_rw [f]; constructor
  · intro obs; have x:=obs 0 (by decide); have y:=obs 1 (by decide)
    norm_num at x y; constructor <;> linarith
  · rintro ⟨rfl,scale⟩ j _; rw [scale]

/-- **Every initial size of at least two can fit the same three readings.**
Choose any three successive real readings x, y, z with x greater than y and
with the second drop divided by the first strictly between one half and one.
For each positive n there are a bias strictly between one half and one, a
positive gain, and a real floor giving exactly those three readings at sizes
n plus one, n plus two and n plus three. Thus three readings cannot even
bound the starting size over unbalanced models with an uncalibrated gain.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies repeated trials. The
simultaneous size ambiguity is local. Proved here. -/
theorem three (x y z : ℝ) (n : ℕ) (pos : 0 < n) (drop : y < x)
    (low : 1 / 2 < (y - z) / (x - y)) (high : (y - z) / (x - y) < 1) :
    ∃ p g a : ℝ, 1/2<p ∧ p<1 ∧ 0<g ∧ readout p g a n 0=x ∧
      readout p g a n 1=y ∧ readout p g a n 2=z := by
  let R:=fun p : ℝ => agree p (n+1)/agree p n
  have cont : ContinuousOn R (Set.Icc (1/2) 1) := by
    apply ContinuousOn.div
    · dsimp [agree]; fun_prop
    · dsimp [agree]; fun_prop
    intro p hp; have k : 0<p := lt_of_lt_of_le (by norm_num) hp.1
    have t : 0≤1-p := sub_nonneg.mpr hp.2
    exact (add_pos_of_pos_of_nonneg (pow_pos k n) (pow_nonneg t n)).ne'
  have bottom : R (1/2)=1/2 := by dsimp [R,agree]; norm_num [pow_succ]; field_simp
  have top : R 1=1 := by simp [R,agree,pos.ne']
  obtain ⟨p,pm,rat⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ)≤1) cont
    (show (y-z)/(x-y) ∈ Set.Icc (R (1/2)) (R 1) by rw [bottom,top]; exact ⟨low.le,high.le⟩)
  have p0 : 1/2<p := pm.1.lt_of_ne (by rintro rfl; rw [bottom] at rat; linarith)
  have p1 : p<1 := pm.2.lt_of_ne (by rintro rfl; rw [top] at rat; linarith)
  let g:=(x-y)/(p*(1-p)*agree p n); let a:=x-g*agree p (n+1)
  have pp : 0<p := by linarith
  have dn : 0<p*(1-p)*agree p n := mul_pos (mul_pos pp (sub_pos.mpr p1)) (ap p pp p1 n)
  have gp : 0<g := div_pos (sub_pos.mpr drop) dn
  have eq : g*(p*(1-p))*agree p n=x-y := by
    rw [mul_assoc]; exact div_mul_cancel₀ _ dn.ne'
  have x0 : readout p g a n 0=x := by dsimp [readout,a]; ring
  have h0:=delta p g a n 0; simp only [Nat.add_zero] at h0; rw [eq,x0] at h0
  have yy : readout p g a n 1=y := by linarith
  have h1:=delta p g a n 1; rw [yy] at h1
  change agree p (n+1)/agree p n=(y-z)/(x-y) at rat
  rw [div_eq_div_iff (ap p pp p1 n).ne' (sub_pos.mpr drop).ne',←eq] at rat
  have zz : g*(p*(1-p))*agree p (n+1)=y-z := by
    apply mul_right_cancel₀ (ap p pp p1 n).ne'; linear_combination rat
  exact ⟨p,g,a,p0,p1,gp,x0,yy,by linarith⟩

end BlindUnanimity
