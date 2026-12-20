/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Complexity.SequentialBornRegisters
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Born weights for a retained record and a controlled continuation -/

@[expose] public section
namespace RecordedBranch

/-- **Keep the projected amplitudes in the sector marked by the measurement outcome.**
A finite basis is partitioned by an outcome label. In sector $h$ the input amplitude at
$x$ is retained exactly when $x$ would yield $h$, and is otherwise set to zero. No
amplitudes from different sectors are added to one another.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.3, measurement rule, p. 409, and Chapter 20 exercises, Exercise 4, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is an explicit coherent record for
the intermediate measurement exercise. -/
noncomputable abbrev sector {X H : Type*} [DecidableEq H] (label : X → H) (ψ : X → ℂ) (h : H)
    (x : X) : ℂ :=
  Set.indicator {z | label z = h} ψ x

/-- **Compute the unnormalized Born mass of one outcome sector.**
For a normalized initial register this is the probability of observing the corresponding
label before applying the branch-dependent operation. Zero probabilities are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.3, measurement rule, p. 409, and Chapter 20 exercises, Exercise 4, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This sums the squared-amplitude
measurement rule over one class of basis outcomes. -/
noncomputable abbrev mass {X H : Type*} [Fintype X] [DecidableEq H] (label : X → H) (ψ : X → ℂ)
    (h : H) : ℝ := BornRegisters.weight (sector label ψ h)

/-- **Deferring the observation preserves the joint and marginal Born weights.**
For a finite basis and finite outcome set, take for each label `h` a row `U h`: the
coefficients, at one selected output position, of a linear map applied after the observation,
which may depend on the label. Apply the row by `dotProduct` (the sum of coordinatewise
products, without conjugation) either to the recorded sector or to the normalized projected
state after observation. In the latter case weight the squared amplitude by the sector mass. The
results agree for each label, including zero-mass labels under totalized division. Summing them
gives the same marginal weight when the record is not read; summing amplitudes first need not do
so.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.3, measurement rule, p. 409, and Chapter 20 exercises, Exercise 4, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves a one-stage probability
identity relevant to Exercise 4. It is not a circuit synthesis theorem and gives no count of
elementary gates. -/
theorem defer {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H] (label : X → H)
    (ψ : X → ℂ) (U : H → X → ℂ) :
    let early := fun h => mass label ψ h * Complex.normSq (dotProduct (U h)
      (fun x => sector label ψ h x / (Real.sqrt (mass label ψ h) : ℂ)))
    let late := fun h => Complex.normSq (dotProduct (U h) (sector label ψ h))
    (∀ h, early h=late h) ∧ ∑ h, early h=∑ h, late h := by
  intro early late
  have point (h : H) : early h=late h := by
    let p := mass label ψ h
    have nn : 0 ≤ p := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
    have bound (x : X) : Complex.normSq (sector label ψ h x) ≤ p :=
      Finset.single_le_sum (f:=fun z => Complex.normSq (sector label ψ h z))
        (fun z _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    by_cases zero : p=0
    · have van (x : X) : sector label ψ h x=0 := Complex.normSq_eq_zero.mp
        (le_antisymm (zero ▸ bound x) (Complex.normSq_nonneg _))
      change p*_ = _; simp [zero,late,dotProduct,van]
    · let d : ℂ := (Real.sqrt p : ℝ)
      have nd : Complex.normSq d=p := by simp [d,Complex.normSq_ofReal,←sq,Real.sq_sqrt nn]
      have pull : dotProduct (U h) (fun x => sector label ψ h x / d) =
          dotProduct (U h) (sector label ψ h)/d := by
        simp [dotProduct,Finset.sum_div,mul_div_assoc]
      change p*Complex.normSq (dotProduct (U h) (fun x => sector label ψ h x / d)) = _
      rw [pull,map_div₀,nd]; unfold late; field_simp
  exact ⟨point,Finset.sum_congr rfl (fun h _ => point h)⟩

end RecordedBranch
