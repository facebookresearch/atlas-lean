/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem noThirdCross {a b c g G : ℝ} (pa : 0 < a) (ab : a < b) (bc : b < c)
    (pg : 0 < g) (pG : 0 < G) (f F : ℝ) (n k : ℕ)
    (h : ∀ x ∈ [a, b, c], f + g * x ^ (n + 1) = F + G * x ^ (k + 1)) : n = k := by
  have order (n k : ℕ) (g G f F : ℝ) (pG : 0<G) (lt : n<k)
      (h : ∀ x ∈ [a,b,c], f+g*x^(n+1)=F+G*x^(k+1)) : False := by
    let z := fun x : ℝ => f+g*x^(n+1)-(F+G*x^(k+1))
    let dz := fun x : ℝ => g*((n+1:ℕ):ℝ)*x^n-G*((k+1:ℕ):ℝ)*x^k
    have deriv x : HasDerivAt z (dz x) x := by
      have d := (((hasDerivAt_pow (n+1) x).const_mul g).const_add f).sub
        (((hasDerivAt_pow (k+1) x).const_mul G).const_add F)
      dsimp only [z,dz]; simp only [mul_assoc]; convert d using 1; simp
    have zero x (m : x∈[a,b,c]) : z x=0 := sub_eq_zero.mpr (h x m)
    have root x y (xy : x<y) (mx : x∈[a,b,c]) (my : y∈[a,b,c]) : ∃ t∈Ioo x y,dz t=0 :=
      exists_hasDerivAt_eq_zero xy (by dsimp [z]; fun_prop) ((zero x mx).trans (zero y my).symm)
        fun t _ => deriv t
    obtain ⟨r,hr,er⟩ := root a b ab (by simp) (by simp)
    obtain ⟨s,hs,es⟩ := root b c bc (by simp) (by simp)
    have solve x (xp : 0<x) (e : dz x=0) : g*((n+1:ℕ):ℝ)=G*((k+1:ℕ):ℝ)*x^(k-n) := by
      apply mul_right_cancel₀ (pow_pos xp n).ne'
      dsimp only [dz] at e; rw [show k=(k-n)+n by omega] at e
      rw [pow_add] at e; simp only [Nat.sub_add_cancel lt.le] at e; linarith only [e]
    have eq := (solve r (pa.trans hr.1) er).symm.trans (solve s (pa.trans (ab.trans hs.1)) es)
    have rs := mul_left_cancel₀ (mul_pos pG (by positivity : 0<((k+1:ℕ):ℝ))).ne' eq
    exact (pow_lt_pow_left₀ (hr.2.trans hs.1) (pa.trans hr.1).le (by omega : k-n≠0)).ne rs
  rcases lt_trichotomy n k with l|e|l
  · exact (order n k g G f F pG l h).elim
  · exact e
  · exact (order k n G g F f pg l fun x hx => (h x hx).symm).elim

/-- **A repeated wrapped-counter reading fixes loss, but two distinct heights cannot count pulses.**
A positive integer number of independent pulses is thinned with an unknown detection rate
strictly between zero and one times a controlled setting in the unit interval. On a counter
modulo three, the squared magnitude of the first harmonic has an unknown positive gain and
an arbitrary real offset. Suppose two distinct settings have the same reading. Their sum
identifies the detection rate. Among all the measured settings, three distinct attenuation
levels then identify the pulse number, gain and offset as well. If only two levels occur,
every positive integer pulse number fits the whole experiment for some positive gain and
real offset, without changing the detection rate. The tested family of settings need not be
finite. A level here is $1-3pt+3(pt)^2$ at detection rate $p$ and setting $t$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, concerns independent coordinates of a finite
product. The affine wrapped-counter height criterion is derived here. -/
theorem wrapped_pulse_height_threshold (S : Set ℝ) (settings : S ⊆ Icc (0 : ℝ) 1)
    (p P g G f F : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hP : P ∈ Ioo (0 : ℝ) 1)
    (pg : 0 < g) (pG : 0 < G) (n k : ℕ) :
    let L := fun p t : ℝ => 1-3*p*t+3*(p*t)^2
    let R := fun p g f (n : ℕ) t => f+g*(L p t)^(n+1)
    ∀ a∈S,∀ b∈S,a<b → R p g f n a=R p g f n b →
      p*(a+b)=1 ∧
      ((∀ t∈S,R p g f n t=R P G F k t) → P=p ∧
        ((∃ x∈S,∃ y∈S,∃ z∈S,L p x<L p y ∧ L p y<L p z) → n=k ∧ g=G ∧ f=F)) ∧
      (∀ x∈S,∀ y∈S,L p x<L p y → (∀ t∈S,L p t=L p x ∨ L p t=L p y) →
        ∀ j : ℕ,∃ g'>0,∃ f' : ℝ,∀ t∈S,R p g f n t=R p g' f' j t) := by
  intro L R a ha b hb ab dup
  have pos (p t : ℝ) : 0<L p t := by dsimp only [L]; nlinarith only [sq_nonneg (p*t-1/2)]
  have axis p g f n (hp : 0<p) (pg : 0<g) (dup : R p g f n a=R p g f n b) : p*(a+b)=1 := by
    have e : (L p a)^(n+1)=(L p b)^(n+1) := mul_left_cancel₀ pg.ne' (add_left_cancel dup)
    have eq := (pow_left_inj₀ (pos _ _).le (pos _ _).le (Nat.succ_ne_zero _)).mp e
    dsimp only [L] at eq
    have z : (3*p*(a-b))*(p*(a+b)-1)=0 := by linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
      (mul_ne_zero (by positivity) (sub_ne_zero.mpr ab.ne)))
  have sum := axis p g f n hp.1 pg dup
  refine ⟨sum,?_,?_⟩
  · intro eq; have dup' := (eq a ha).symm.trans (dup.trans (eq b hb))
    have same : P=p := by
      have h := axis P G F k hP.1 pG dup'
      exact mul_right_cancel₀ (ne_of_gt (by linarith only [(settings ha).1,ab] : 0<a+b))
        (h.trans sum.symm)
    subst P; refine ⟨rfl,?_⟩; rintro ⟨x,hx,y,hy,z,hz,xy,yz⟩
    have obs t (ht : t∈S) : f+g*(L p t)^(n+1)=F+G*(L p t)^(k+1) := eq t ht
    have nk := noThirdCross (pos p x) xy yz pg pG f F n k (by
      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl <;> first | exact obs x hx | exact obs y hy | exact obs z hz)
    subst k
    have diff := pow_lt_pow_left₀ xy (pos p x).le (Nat.succ_ne_zero n)
    have gg : g=G := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr diff.ne : (L p x)^(n+1)-(L p y)^(n+1)≠0)
      linear_combination obs x hx-obs y hy
    have atx := obs x hx; rw [gg] at atx; exact ⟨rfl,gg,add_right_cancel atx⟩
  · intro x hx y hy xy only j
    have plus h := sub_pos.mpr (pow_lt_pow_left₀ xy (pos p x).le (Nat.succ_ne_zero h))
    let G' := g*((L p y)^(n+1)-(L p x)^(n+1))/((L p y)^(j+1)-(L p x)^(j+1))
    have pair : G'*((L p y)^(j+1)-(L p x)^(j+1))=g*((L p y)^(n+1)-(L p x)^(n+1)) :=
      div_mul_cancel₀ _ (plus j).ne'
    refine ⟨G',div_pos (mul_pos pg (plus n)) (plus j),R p g f n x-G'*(L p x)^(j+1),?_⟩
    intro t ht; dsimp only [R]; rcases only t ht with q|q <;> rw [q]
    · ring
    · linear_combination -pair

end MathlibExt.Probability
