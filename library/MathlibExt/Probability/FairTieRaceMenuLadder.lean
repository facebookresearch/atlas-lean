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
# Selective three-way tie retention in repeated races

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions. The labelled
tie winner and loss depending on the number of simultaneous successes are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.FairTieRaceMenuLadder

private noncomputable def A (r : ℝ) := 4*r/3-1

/-- **Relative winner weights after discarding a fraction of three-clock ties.**
Work with transformed firing probabilities $x=p/(2-p)$ in $(0,1)$. At each tick
draw a fresh vector of independent Bernoulli firings with fixed clock
probabilities, independently across ticks, until the first nonempty tick. On that
tick choose uniformly among
all clocks firing, except that a three-way tie is kept with probability $r$.
For a distinguished clock of strength $x$, return its weights on menus of
size two, three and four. On the latter two the other strengths are $y,z$ and
$y,z,w$ respectively. Each menu has its own common normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent repetitions of trials. The
first occupied tick and selective retention of triple ties are introduced here. -/
noncomputable def weights (r x y z w : ℝ) : ℝ × ℝ × ℝ :=
  (x,x*(1+(4*r/3-1)*y*z),x*(1+(4*r/3-1)*(y*z+y*w+z*w))+(4-4*r)*x*y*z*w)

/-- **One four-clock comparison resolves the absolute rate left by every smaller menu.**
In two fits all transformed firing probabilities are strictly between zero and
one, and both triple-tie retention probabilities are in $[0,1]$. Use four
indices, the first two of unequal reference strengths. For four different
clocks these indices represent distinct labels. Observe the
pair winner odds against the first label for every rival label, then the odds
between the first two on the named triple and quadruple. These determine all
strengths and the retention. Even doubling every strength below one half can
preserve all pair and triple odds with two different interior retentions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan discusses independently repeated decisions.
Selectively missing simultaneous firings change how much comparing different menu sizes reveals.
-/
theorem calibrate {I : Type*} (a b c e : I)
    (x X : I → ℝ) (r R : ℝ) (live : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ X i ∈ Set.Ioo (0 : ℝ) 1)
    (keep : r ∈ Set.Icc (0 : ℝ) 1 ∧ R ∈ Set.Icc (0 : ℝ) 1) (diff : x a ≠ x b) :
    let triple := fun r (x : I → ℝ) i j ↦ (weights r (x i) (x j) (x c) (x e)).2.1
    let four := fun r (x : I → ℝ) i j ↦ (weights r (x i) (x j) (x c) (x e)).2.2
    (((∀ i,i≠a → x i*X a=X i*x a) ∧
      triple r x a b*triple R X b a=triple R X a b*triple r x b a ∧
      four r x a b*four R X b a=four R X a b*four r x b a) ↔ x=X ∧ r=R) ∧
      (∀ i j k : ℝ,i∈Set.Ioo (0:ℝ) (1/2) → j∈Set.Ioo (0:ℝ) (1/2) → k∈Set.Ioo (0:ℝ) (1/2) →
       let f := fun i j ↦ weights (15/16) i j k 0
       let g := fun i j ↦ weights (51/64) (2*i) (2*j) (2*k) 0
       (g i j).1=2*(f i j).1 ∧ (g i j).2.1=2*(f i j).2.1) := by
  intro triple four; refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨pairs,t,f⟩; let d := X a/x a; have pd : 0<d := div_pos (live a).2.1 (live a).1.1
    have scale i : X i=d*x i := by
      apply mul_right_cancel₀ (live a).1.1.ne'; dsimp [d]; field_simp [(live a).1.1.ne']
      by_cases h : i=a
      · rw [h]
      · linear_combination -(pairs i h)
    let s := A r; let S := A R
    have form q i j k l : (weights q i j k l).2.2=i*(1+A q*(j*k+j*l+k*l))+(1-3*A q)*i*j*k*l := by
      unfold weights A
      ring
    change x a*(1+s*x b*x c)*(X b*(1+S*X a*X c))=X a*(1+S*X b*X c)*(x b*(1+s*x a*x c)) at t
    simp_rw [scale] at t
    have product : d*x a*x b*x c*(x a-x b)≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero pd.ne' (live a).1.1.ne') (live b).1.1.ne') (live c).1.1.ne')
        (sub_ne_zero.mpr diff)
    have coef : S*d^2=s := by apply mul_left_cancel₀ product; linear_combination t
    dsimp only [four] at f; simp_rw [form,scale] at f
    let P := x a*x b*x c*x e; let L := fun i j ↦ x i*(1+s*(x j*x c+x j*x e+x c*x e))
    have raw i j : d*x i*(1+A R*(d*x j*(d*x c)+d*x j*(d*x e)+d*x c*(d*x e)))=d*L i j := by
      dsimp only [L]; linear_combination d*x i*(x j*x c+x j*x e+x c*x e)*coef
    rw [raw,raw] at f
    have shift : (L a b+(1-3*s)*P)*(L b a+(1-3*S)*d^3*P)=(L a b+(1-3*S)*d^3*P)*(L b
        a+(1-3*s)*P) := by
      apply mul_left_cancel₀ pd.ne'; dsimp only [L,P] at f ⊢; linear_combination f
    have D : L a b-L b a=(x a-x b)*(1+s*x c*x e) := by dsimp [L]; ring
    have pos : 0<1+s*x c*x e := by
      have ge : -1≤s := by dsimp [s,A]; linarith [keep.1.1]
      have ce : x c*x e<1 := by
        have h := mul_lt_mul_of_pos_right (live c).1.2 (live e).1.1
        linarith only [h,(live e).1.2]
      nlinarith only [ce,mul_nonneg (show 0≤s+1 by linarith) (mul_pos (live c).1.1 (live e).1.1).le]
    have sep : (L a b-L b a)*P≠0 := by
      rw [D]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr diff) pos.ne') (mul_pos (mul_pos (mul_pos
          (live a).1.1 (live b).1.1) (live c).1.1) (live e).1.1).ne'
    have cubic : (1-3*S)*d^3=1-3*s := by apply mul_left_cancel₀ sep; linear_combination shift
    have either : (d-1)*(d^2+d+1-3*s)=0 := by linear_combination cubic+3*d*coef
    have bound : 3*s≤1 := by dsimp [s,A]; linarith [keep.1.2]
    have nz : d^2+d+1-3*s ≠ 0 := by nlinarith only [bound,pd,sq_nonneg d]
    have one : d=1 := sub_eq_zero.mp ((mul_eq_zero.mp either).resolve_right nz)
    rw [one] at coef; dsimp [s,S,A] at coef
    exact ⟨funext fun i ↦ by rw [scale,one,one_mul],by linarith only [coef]⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨fun _ _ ↦ rfl,rfl,rfl⟩
  · intro i j k _ _ _ f g; constructor <;> dsimp [f,g,weights]; ring

end MathlibExt.Probability.FairTieRaceMenuLadder
