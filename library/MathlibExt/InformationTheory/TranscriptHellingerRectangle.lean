/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Probability.BhattacharyyaCoeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

/-- **Transcript mass of a simultaneous-bit protocol.**
Given kernels $A,B$ sending a bit from an input bit and a public history (a list of bit pairs,
latest first), `transcriptMass A B i j n h w` is the mass of the $n$-round continuation $w$ of
the history $h$ under inputs $i$ (first participant) and $j$ (second participant). It is $1$
for $n=0$, and for $n+1$ rounds it is $A(i,h,a)\,B(j,h,b)$ times the mass of the remaining
$n$ rounds from the history $(a,b)::h$, where $(a,b)$ is the first pair of $w$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This finite simultaneous-bit recursion and its basic properties are
written here. -/
@[expose] public def transcriptMass (A B : Bool → List (Bool × Bool) → Bool → ℝ) (i j : Bool)
    (n : ℕ) : List (Bool × Bool) → (Fin n → Bool × Bool) → ℝ :=
  Nat.rec (motive := fun k => List (Bool × Bool) → (Fin k → Bool × Bool) → ℝ)
    (fun _ _ => 1) (fun _ r h w => (A i h (w 0).1 * B j h (w 0).2)*r (w 0::h) (Fin.tail w)) n

/-- **The zero-round transcript mass is one.**
For all kernels $A,B$, inputs $i,j$, history $h$ and empty continuation $w$,
`transcriptMass A B i j 0 h w = 1`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This statement about the finite simultaneous-bit recursion is proved
here. -/
public lemma transcriptMass_zero A B i j h (w : Fin 0 → Bool × Bool) :
    transcriptMass A B i j 0 h w = 1 := rfl

/-- **Step equation of the transcript mass.**
For all kernels $A,B$, inputs $i,j$, history $h$ and $(n+1)$-round continuation $w$ with first
pair $(a,b)$, the mass of $w$ is $A(i,h,a)\,B(j,h,b)$ times the mass of `Fin.tail w` from the
history $(a,b)::h$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This statement about the finite simultaneous-bit recursion is proved
here. -/
public lemma transcriptMass_succ A B i j n h (w : Fin (n + 1) → Bool × Bool) :
    transcriptMass A B i j (n+1) h w =
      (A i h (w 0).1 * B j h (w 0).2) * transcriptMass A B i j n (w 0::h) (Fin.tail w) := rfl

/-- **Transcript masses are nonnegative.**
If all values of the kernels $A$ and $B$ are nonnegative, then every transcript mass
`transcriptMass A B i j n h w` is nonnegative.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This statement about the finite simultaneous-bit recursion is proved
here. -/
public lemma transcriptMass_nonneg {A B : Bool → List (Bool × Bool) → Bool → ℝ}
    (a0 : ∀ i h b, 0 ≤ A i h b) (b0 : ∀ i h b, 0 ≤ B i h b) (i j : Bool) (n : ℕ)
    (h : List (Bool × Bool)) (w : Fin n → Bool × Bool) : 0 ≤ transcriptMass A B i j n h w := by
  induction n generalizing h with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (mul_nonneg (a0 _ _ _) (b0 _ _ _)) (ih _ _)

/-- **Transcript masses are normalized.**
If for every input and history the two values of $A$ sum to one, and likewise for $B$, then for
all inputs $i,j$, round counts $n$ and histories $h$ the masses `transcriptMass A B i j n h w`
over all $n$-round continuations $w$ sum to one. No nonnegativity is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This statement about the finite simultaneous-bit recursion is proved
here. -/
public lemma sum_transcriptMass {A B : Bool → List (Bool × Bool) → Bool → ℝ}
    (an : ∀ i h, ∑ b, A i h b = 1) (bn : ∀ i h, ∑ b, B i h b = 1) (i j : Bool) (n : ℕ)
    (h : List (Bool × Bool)) : ∑ w, transcriptMass A B i j n h w = 1 := by
  classical
  induction n generalizing h with
  | zero => simp [transcriptMass]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool × Bool)
    rw [← e.sum_comp (fun w => transcriptMass A B i j (k+1) h w),Fintype.sum_prod_type]
    change (∑ x : Bool × Bool, ∑ w, (A i h x.1*B j h x.2)*transcriptMass A B i j k (x::h) w)=1
    simp_rw [← mul_sum,ih,mul_one]; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum,bn,mul_one,an]

/-- **Pointwise rectangle identity for transcript masses.**
For all kernels $A,B$, round counts $n$, histories $h$ and continuations $w$, the product of the
masses of $w$ under inputs $(0,0)$ and $(1,1)$ equals the product of its masses under inputs
$(0,1)$ and $(1,0)$, where $0$ and $1$ stand for `false` and `true`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183, considers interactive protocols
with private inputs. This statement about the finite simultaneous-bit recursion is proved
here. -/
public lemma transcriptMass_rect (A B : Bool → List (Bool × Bool) → Bool → ℝ) (n : ℕ)
    (h : List (Bool × Bool)) (w : Fin n → Bool × Bool) :
    transcriptMass A B false false n h w * transcriptMass A B true true n h w =
      transcriptMass A B false true n h w * transcriptMass A B true false n h w := by
  induction n generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [transcriptMass_succ]
    linear_combination (A false h (w 0).1*B false h (w 0).2*
      A true h (w 0).1*B true h (w 0).2)*(ih (w 0::h) (Fin.tail w))

/-- **Interactive bit transcripts satisfy Hellinger cut-and-paste.**
In each of $n$ rounds two participants simultaneously send one bit each, drawn from kernels
$A$ and $B$ given their private input bit and the public history (latest bit pair first).
Assume every kernel value is nonnegative and, for each input and history, the two values of
$A$ sum to one, and likewise for $B$; zero values are allowed. Let $P_{ij}$ be the transcript
law `transcriptMass A B i j n []` under inputs $i,j$. Then each $P_{ij}$ has total mass one.
The squared Hellinger distance between $P_{00}$ and $P_{11}$ equals that between $P_{01}$ and
$P_{10}$, and the squared distances between $P_{00}$ and $P_{10}$ and between $P_{01}$ and
$P_{11}$ sum to at most twice the former. Here squared Hellinger distance is the sum over
transcripts of squared differences of square-root masses, without a factor of one half.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183. The exercise asks for Hellinger
cut-and-paste and the companion distance bound for interactive protocols. The finite
simultaneous-bit recursion, normalization and both conclusions with squared Hellinger distance
are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem transcript_hellinger_rectangle (n : ℕ) (A B : Bool → List (Bool × Bool) → Bool → ℝ)
    (a0 : ∀ i h b, 0 ≤ A i h b) (b0 : ∀ i h b, 0 ≤ B i h b)
    (an : ∀ i h, ∑ b, A i h b = 1) (bn : ∀ i h, ∑ b, B i h b = 1) :
    let P := fun i j => transcriptMass A B i j n []
    let H := fun i j k l => ∑ w, (√(P i j w) - √(P k l w)) ^ 2
    (∀ i j, ∑ w, P i j w = 1) ∧ H false false true true = H false true true false ∧
      H false false true false + H false true true true ≤ 2 * H false false true true := by
  classical
  intro P H
  have pos i j w : 0 ≤ P i j w := transcriptMass_nonneg a0 b0 i j n [] w
  have factor w : √(P false false w)*√(P true true w)=√(P false true w)*√(P true false w) := by
    rw [← sqrt_mul (pos _ _ _),← sqrt_mul (pos false true w)]
    exact congrArg sqrt (transcriptMass_rect A B n [] w)
  let aff := fun i j k l => bhattacharyyaCoeff (P i j) (P k l)
  have expand i j k l : H i j k l=2-2*aff i j k l := by
    have e w : (√(P i j w)-√(P k l w))^2=P i j w+P k l w-2*√(P i j w*P k l w) := by
      rw [sqrt_mul (pos _ _ _)]
      nlinarith [sq_sqrt (pos i j w), sq_sqrt (pos k l w)]
    dsimp only [H, aff, bhattacharyyaCoeff]
    simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [sum_transcriptMass an bn,sum_transcriptMass an bn]
    ring
  have side w : 2*(√(P false false w)*√(P true true w)) ≤
      √(P false false w)*√(P true false w)+√(P false true w)*√(P true true w) := by
    let a := √(P false false w)
    let b := √(P true false w)
    let c := √(P false true w)
    let d := √(P true true w)
    have r : a*d=c*b := factor w
    have h : (a*b+c*d)^2-(2*(a*d))^2=(a*b-c*d)^2 := by linear_combination -4*a*d*r
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
    change (2*(a*d))^2 ≤ (a*b+c*d)^2; nlinarith [sq_nonneg (a*b-c*d)]
  have aff_eq i j k l : aff i j k l = ∑ w, √(P i j w)*√(P k l w) := by
    dsimp only [aff, bhattacharyyaCoeff]; simp_rw [sqrt_mul (pos _ _ _)]
  refine ⟨fun i j => sum_transcriptMass an bn i j n [],?_,?_⟩
  · rw [expand,expand,aff_eq,aff_eq]; simp_rw [factor]
  · have h := sum_le_sum (s := univ) fun w _ => side w; rw [← mul_sum,sum_add_distrib] at h
    rw [expand,expand,expand,aff_eq,aff_eq,aff_eq]; linarith

end InformationTheory
