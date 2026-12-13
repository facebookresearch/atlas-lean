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
# Heterogeneous lead duplication in three-seat majorities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent majority repetitions, pp. 22–23. Vadhan repeats independent decisions and
takes their majority. Here the named lead can take over the panel at an unknown lead-specific
rate.
-/

@[expose] public section
namespace MathlibExt.Probability.UnknownLeadDuplicationInPanels

/-- **Signed mean of a three-seat panel with a designated lead.** Seat means are
$x,y,z$ on the sign scale. For sign means in $[-1,1]$ and $0\le b\le1/2$, choose the
branch independently of the votes. With probability $1-2b$ the first seat decides
alone: in this solo branch use a fresh lead vote of mean $x$. Otherwise use the
majority of three fresh independent votes of means $x,y,z$. The override probability
$1-2b$ may be different for every named lead, even when the follower population is
shared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent majority repetitions, pp. 22–23. Vadhan repeats independent decisions and
uses majority. The lead-specific override channel for signed panel means is defined here. -/
def readout (x y z b : ℝ) := (1-b)*x+b*(y+z-x*y*z)

/-- **Three distinct site biases calibrate every lead without a known honest referee.**
All ordered named triples can be queried with independent follower draws, including
repeated site names. Biases are interior and each lead sometimes allows a majority.
Then equality of the observed panel means identifies every site and every parameter
$b$, hence every override rate $1-2b$. For a bank of fair sites, in contrast,
arbitrary values of $b$ are invisible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent majority repetitions, pp. 22–23. Vadhan analyzes independent repetition. This
inverse resolves a different override parameter at every lead from heterogeneous follower
interventions. -/
theorem identify {I : Type*} (x X b B : I → ℝ) (a c d : I)
    (px : ∀ i, |x i| < 1 ∧ |X i| < 1) (pb : ∀ i, 0 < b i ∧ 0 < B i)
    (sep : x a ≠ x c ∧ x a ≠ x d ∧ x c ≠ x d) :
    ((∀ i j k,readout (x i) (x j) (x k) (b i)=readout (X i) (X j) (X k) (B i)) ↔ x=X ∧ b=B) ∧
      ∀ v V : I → ℝ,∀ i,readout 0 0 0 (v i)=readout 0 0 0 (V i) := by
  refine ⟨⟨?_,?_⟩,by intros; simp [readout]⟩
  · intro h; simp only [readout] at h
    have less (z : ℝ) (p : |z|<1) : 0<1-z^2 := by
      obtain ⟨l,r⟩ := abs_lt.mp p
      nlinarith only [mul_pos (by linarith only [l] : 0<1+z) (sub_pos.mpr r)]
    let L := b a*(1-(x a)^2); let M := B a*(1-(X a)^2)
    have pL : 0<L := by dsimp only [L]; exact mul_pos (pb a).1 (less _ (px a).1)
    have pM : 0<M := by dsimp only [M]; exact mul_pos (pb a).2 (less _ (px a).2)
    let s := L/M; let t := X a-s*x a; have ps : 0<s := div_pos pL pM
    have slope : s*M=L := div_mul_cancel₀ _ pM.ne'
    have form i : X i=s*x i+t := by
      apply mul_right_cancel₀ pM.ne'; dsimp only [t]
      have eq : L*(x i-x a)=M*(X i-X a) := by dsimp only [L,M]; linear_combination h a i a-h a a a
      linear_combination -eq-(x i-x a)*slope
    have diff i k : b i*(1-x i*x k)=B i*s*(1-X i*X k) := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr sep.1); have e := h i a k; have f := h i c k
      rw [form a] at e; rw [form c] at f
      linear_combination e-f
    have quad i : b i*x i=B i*s^2*X i := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr sep.1); have e := diff i a; have f := diff i c
      rw [form a] at e; rw [form c] at f; linear_combination f-e
    have lin i : b i=B i*s*(1-X i*t) := by
      have e := diff i a; rw [form a] at e; linear_combination e+x a*quad i
    have poly i : s*t*(x i)^2+(s^2+t^2-1)*x i+s*t=0 := by
      have e : x i*(1-X i*t)=s*X i := by
        apply mul_left_cancel₀ (mul_pos (pb i).2 ps).ne'; linear_combination quad i-x i*lin i
      rw [form] at e; linear_combination -e
    have sub i j (ne : x i ≠ x j) : s*t*(x i+x j)+(s^2+t^2-1)=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination poly i-poly j
    have z : t=0 := by
      apply mul_left_cancel₀ (mul_ne_zero ps.ne' (sub_ne_zero.mpr sep.2.2))
      linear_combination sub a c sep.1-sub a d sep.2.1
    have ss := sub a c sep.1; rw [z] at ss; have one : s=1 := by nlinarith only [ss,ps]
    exact ⟨funext fun i ↦ by simpa [z,one] using (form i).symm,
      funext fun i ↦ by simpa [z,one] using lin i⟩
  · rintro ⟨rfl,rfl⟩; intros; rfl

end MathlibExt.Probability.UnknownLeadDuplicationInPanels
