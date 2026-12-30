/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Likelihood-equivalent dyadic donor histories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan permits either secret to supply an answer. The persistent random
donor and single-setting gap equivalence are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DyadicDonorGapCertificate

/-- **Homogeneous donor-history likelihood for informative gaps of length one, two or four.**
In each successive pair of bins count equal then opposite forced donor signs. In a symmetric
binary switching model with persistence $t/s$, a gap of length $d$ has conditional probability
$(1\pm(t/s)^d)/2$. The integer numerator below removes the common powers of $2$ and $s$
for histories of fixed gap count and duration. Integer parameters also allow polynomial tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan allows either of two secrets to answer. The persistent donor
mechanism and its homogeneous gap likelihood are defined here. -/
def score (x : Fin 6 → ℕ) (s t : ℤ) :=
  (s+t)^(x 0)*(s-t)^(x 1)*(s^2+t^2)^(x 2)*(s^2-t^2)^(x 3)*(s^4+t^4)^(x 4)*(s^4-t^4)^(x 5)

/-- **One half-persistence reading certifies the complete dyadic-gap likelihood.**
Compare two six-bin histories of the same length in questions and the same number of
informative gaps. Their scores at $(2,1)$ agree exactly when their whole homogeneous
polynomials agree at all integer settings. Equivalently their bin differences are an
integer multiple of $(1,1,-1,-2,0,1)$ in the stated ordering. Thus a single elementary
exchange generates every alias allowed by nonnegative gap counts; the comparison is not
about the actual names of the forced answers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan introduces a two-secret question model. The single rational
calibration and the invisible integer exchange for a persistent donor are proved here. -/
theorem classify (x y : Fin 6 → ℕ)
    (count : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = y 0 + y 1 + y 2 + y 3 + y 4 + y 5)
    (span : x 0 + x 1 + 2 * (x 2 + x 3) + 4 * (x 4 + x 5) =
      y 0 + y 1 + 2 * (y 2 + y 3) + 4 * (y 4 + y 5)) :
    let matchAt := score x 2 1=score y 2 1
    let move := ∃ k : ℤ, (∀ i : Fin 6,(x i:ℤ)-y i=k*(![1,1,-1,-2,0,1] i))
    (matchAt ↔ move) ∧ (move ↔ ∀ s t,score x s t=score y s t) := by
  intro matchAt move
  let A := fun z : Fin 6 → ℕ ↦ z 0+z 3+z 5; let B := fun z : Fin 6 → ℕ ↦ z 1+z 3+z 5
  let C := fun z : Fin 6 → ℕ ↦ z 2+z 5
  have norm z s t : score z s t=(s+t)^(A z)*(s-t)^(B z)*(s^2+t^2)^(C z)*(s^4+t^4)^(z 4) := by
    have e : s^2-t^2=(s+t)*(s-t) := by ring
    have f : s^4-t^4=((s+t)*(s-t))*(s^2+t^2) := by ring
    simp only [score,A,B,C,e,f,pow_add,mul_pow]; ring
  let code := fun z ↦ (3:ℕ)^(A z)*5^(C z)*17^(z 4)
  have number z : score z 2 1=(code z:ℤ) := by rw [norm]; dsimp [code]; norm_num
  have decode (h : matchAt) : move := by
    have eq : code x=code y := by exact_mod_cast (number x).symm.trans (h.trans (number y))
    have extract (p : ℕ) (z : Fin 6 → ℕ) :
        (code z).factorization p=A z*(3:ℕ).factorization p+C z*(5:ℕ).factorization p+
          z 4*(17:ℕ).factorization p := by
      dsimp only [code]; rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply]
    have read p := (extract p x).symm.trans
      ((congrArg (fun u : ℕ ↦ u.factorization p) eq).trans (extract p y))
    have a := read 3; have c := read 5; have f := read 17
    simp only [Nat.Prime.factorization (by decide : Nat.Prime 3),
      Nat.Prime.factorization (by decide : Nat.Prime 5),
      Nat.Prime.factorization (by decide : Nat.Prime 17),Finsupp.single_apply] at a c f
    norm_num at a c f; dsimp only [A,C] at a c; refine ⟨(x 5:ℤ)-y 5,?_⟩
    intro i; fin_cases i <;> norm_num <;> omega
  have sound (h : move) s t : score x s t=score y s t := by
    obtain ⟨k,all⟩ := h; have e := all 0; have f := all 1; have g := all 2
    have p := all 3; have q := all 4; have r := all 5; norm_num at e f g p q r
    have a : A x=A y := by dsimp [A]; omega
    have b : B x=B y := by dsimp [B]; omega
    have c : C x=C y := by dsimp [C]; omega
    have d : x 4=y 4 := by omega
    rw [norm,norm,a,b,c,d]
  have back (h : ∀ s t,score x s t=score y s t) : matchAt := h 2 1
  exact ⟨⟨decode,fun h ↦ back (sound h)⟩,⟨sound,fun h ↦ decode (back h)⟩⟩

end MathlibExt.InformationTheory.DyadicDonorGapCertificate
