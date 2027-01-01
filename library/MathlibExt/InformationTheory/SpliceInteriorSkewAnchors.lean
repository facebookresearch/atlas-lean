/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Centered records of a random word boundary

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares words coordinatewise. The random splice boundary and
signed mixed-moment inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SpliceInteriorSkewAnchors

/-- **Covariance across the ends and centered skew across a nested triple.** In a
one-boundary word the events that a site lies on one chosen side are nested in increasing
order $A_1\subseteq A_2\subseteq A_3$ along three ordered sites. Each site reading is its gain
times the corresponding indicator plus integrable noise, independent across sites and of
the boundary. With passage probabilities $x\le y\le z$, the extreme indicators have covariance
$x(1-z)$ and the three indicators have centered mixed moment $x(1-z)(1-2y)$. For the site readings
with respective gains $s,t,u$ these are $su\cdot x(1-z)$ and $stu\cdot x(1-z)(1-2y)$. Independent
local noise has no mixed centered contribution. The site gains can have either sign, allowing the
two parental letters to exchange roles. The formula below is algebraic and does not assume
$x\le y\le z$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines distance by coordinate disagreement. This random
splice-boundary model with signed site readings is defined here. -/
def records (x y z s t u : ℝ) :=
  let c := (s*x)*(u*(1-z)); (c,c*(t*(1-2*y)))

/-- **Two different interior passage levels orient the signed splice factors.**
Use all off-diagonal covariances and only two skew readings, each with the two
outer sites and one interior anchor. Probabilities are interior and gains nonzero.
Agreement fixes every interior latent probability and gain. At the first site
only gain times passage probability is fixed; at the last, only gain times the
complementary probability is fixed. These endpoint conditions suffice as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts disagreement at individual word positions. This
partial-moment inverse for an unmarked crossover and signed sensor gains is derived here. -/
theorem identify (n j k : ℕ) (p q g G : ℕ → ℝ) (anchors : 0 < j ∧ j < n ∧ 0 < k ∧ k < n)
    (different : p j ≠ p k) (live : ∀ i ≤ n, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ q i ∈ Set.Ioo (0 : ℝ) 1 ∧
      g i ≠ 0 ∧ G i ≠ 0) :
    let read := fun p g a b c ↦ records (p a) (p b) (p c) (g a) (g b) (g c)
    ((∀ a c,a < c → c≤n → (read p g a a c).1=(read q G a a c).1) ∧
      (read p g 0 j n).2=(read q G 0 j n).2 ∧ (read p g 0 k n).2=(read q G 0 k n).2) ↔
      g 0*p 0=G 0*q 0 ∧ g n*(1-p n)=G n*(1-q n) ∧ ∀ i,0 < i → i < n → p i=q i ∧ g i=G i := by
  intro read
  let a := fun i ↦ g i*p i; let A := fun i ↦ G i*q i
  let b := fun i ↦ g i*(1-p i); let B := fun i ↦ G i*(1-q i)
  have pa i (hi : i ≤ n) : a i≠0 := mul_ne_zero (live i hi).2.2.1 (live i hi).1.1.ne'
  have pA i (hi : i ≤ n) : A i≠0 := mul_ne_zero (live i hi).2.2.2 (live i hi).2.1.1.ne'
  have pb i (hi : i ≤ n) : b i≠0 := mul_ne_zero (live i hi).2.2.1 (sub_pos.mpr (live i hi).1.2).ne'
  constructor
  · rintro ⟨cov,l,r⟩; change ∀ i m,i < m → m≤n → a i*b m=A i*B m at cov
    let h := A 0/a 0; have nz : h≠0 := div_ne_zero (pA 0 (by omega)) (pa 0 (by omega))
    have base : h*a 0=A 0 := div_mul_cancel₀ _ (pa 0 (by omega))
    have right i (lo : 0 < i) (hi : i ≤ n) : h*B i=b i := by
      have e := cov 0 i lo hi; rw [←base] at e
      apply mul_left_cancel₀ (pa 0 (by omega)); linear_combination -e
    have left i (hi : i < n) : A i=h*a i := by
      have e := cov i n hi le_rfl; have v := right n (by omega) le_rfl
      apply mul_right_cancel₀ (pb n le_rfl); linear_combination -h*e-A i*v
    have condition i (lo : 0 < i) (hi : i < n) (s : (read p g 0 i n).2=(read q G 0 i n).2) :
        (h-1)*((h-1)*p i+1)=0 := by
      change a 0*b n*(g i*(1-2*p i))=A 0*B n*(G i*(1-2*q i)) at s
      rw [←cov 0 n (by omega) le_rfl] at s
      have z := mul_left_cancel₀ (mul_ne_zero (pa 0 (by omega)) (pb n le_rfl)) s
      have u := left i hi; have v := right i lo hi.le; dsimp only [a,b,A,B] at u v
      apply mul_left_cancel₀ (live i hi.le).2.2.1; linear_combination h*z-h*u+v
    have z := condition j anchors.1 anchors.2.1 l
    have v := condition k anchors.2.2.1 anchors.2.2.2 r
    have one : h=1 := by
      by_contra ne; have e := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne)
      have f := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr ne)
      have t : (h-1)*(p j-p k)=0 := by linear_combination e-f
      exact mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr different) t
    rw [one,one_mul] at base; have endpt := right n (by omega) le_rfl; rw [one,one_mul] at endpt
    refine ⟨base,endpt.symm,?_⟩; intro i lo hi
    have u := left i hi; have w := right i lo hi.le; rw [one,one_mul] at u w
    dsimp only [a,A] at u; dsimp only [b,B] at w; have gg : g i=G i := by linear_combination -u-w
    rw [←gg] at u; exact ⟨(mul_left_cancel₀ (live i hi.le).2.2.1 u).symm,gg⟩
  · rintro ⟨l,r,h⟩; have cov i m (lt : i < m) (hm : m ≤ n) : a i*b m=A i*B m := by
      have first : a i=A i := by
        rcases Nat.eq_zero_or_pos i with rfl|lo
        · exact l
        · dsimp [a,A]; rw [(h i lo (by omega)).1,(h i lo (by omega)).2]
      have last : b m=B m := by
        by_cases eq : m=n
        · subst m; exact r
        · dsimp [b,B]; rw [(h m (by omega) (by omega)).1,(h m (by omega) (by omega)).2]
      rw [first,last]
    refine ⟨cov,?_,?_⟩ <;> change a 0*b n*_=A 0*B n*_ <;> rw [cov 0 n (by omega) le_rfl]
    · rw [(h j anchors.1 anchors.2.1).1,(h j anchors.1 anchors.2.1).2]
    · rw [(h k anchors.2.2.1 anchors.2.2.2).1,(h k anchors.2.2.1 anchors.2.2.2).2]

end MathlibExt.InformationTheory.SpliceInteriorSkewAnchors
