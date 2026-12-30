/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Majorana vacuum stress correlator from point splitting

For `G(z,w) = (z-w)⁻¹`, the signed Gaussian vacuum of the product of two normal-ordered
split stresses
tends to `1/(4(z-w)⁴)` as both complex splits tend to zero, for `z ≠ w`.

## i. Overview

The chiral normalization is `⟨χ(z)χ(w)⟩ = 1/(z-w)` and `T = -(1/2) :χ∂χ:`.
The two insertion types distinguish the field and its derivative. A signed Gaussian
vacuum on finite insertion words supplies the fermionic Wick signs. We prove the
simultaneous point-splitting limit `⟨T(z)T(w)⟩ = 1/(4(z-w)⁴)` at distinct points.
This is a formal linear vacuum model; a Hilbert representation and the full operator OPE
are separate constructions. Kernels are totalized at coincident points; the physical domain
uses separated insertions, with the Wick-cancelled continuous extension used in the limit.

## ii. Key results

- `hasDerivAt_fermionContraction_mixed`: the first-variable complex derivative of the
  second-variable derivative of `G(z,w) = (z-w)⁻¹` is `-2/(z-w)³`, for `z ≠ w`.
- `vacuum_stress_mul_stress`: the two signed cross pairings after normal ordering.
- `majoranaStressCorrelator_limit`: the simultaneous point-splitting limit at distinct points.

## iii. Table of contents

- A. Field insertions and their contraction.
- B. Signed Gaussian moments and point splitting.
- C. The Majorana stress coincidence limit.

## iv. References

- [P. Ginsparg, *Applied Conformal Field Theory*
  (§3.1, (3.1), p. 27; §3.2, p. 30)][ginsparg1988appliedcft].

Ginsparg gives `⟨T(z)T(w)⟩ = (c/2)/(z-w)⁴` and `c = 1/2` for the contraction
`ψ(z)ψ(w) = -1/(z-w)` and `T = (1/2) :ψ∂ψ:`. The conversion `χ = iψ`, derivative
contractions, signed Gaussian vacuum and Wick point-splitting computation are derived here.

Related formalizations are Fedor K. Popov and Leonardo Rastelli's
[LeanVOA](https://github.com/Fedor-Popov/Lean_VOA), the
[TauCeti](https://github.com/TauCetiProject/TauCeti) contributors' CAR and Pfaffian work,
and Joseph Tooby-Smith's [Physlib](https://github.com/leanprover-community/physlib) Wick algebra.
No code from those projects is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.Majorana

open Filter
open scoped Topology

/-! ## A. Field insertions and their contraction -/

/-- The field `χ(z)` or its first derivative `∂χ(z)`.

Source: The two insertion constructors are defined here to encode a field and its
first complex derivative; this is a formal choice of insertion data.
-/
inductive Insertion where
  | field (z : ℂ)
  | derivative (z : ℂ)

/-- The chiral fermion contraction `⟨χ(z)χ(w)⟩ = (z-w)⁻¹`, which is zero at `z = w`
under the convention `0⁻¹ = 0`.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30)]
[ginsparg1988appliedcft] gives `ψ(z)ψ(w) = -1/(z-w)`. The sign conversion by
`χ = iψ` and the coincident-point convention are defined here. -/
noncomputable def fermionContraction (z w : ℂ) : ℂ := (z - w)⁻¹

/-- The contraction table for field and derivative insertions:
`⟨χ(z)χ(w)⟩ = (z-w)⁻¹`, `⟨χ(z)∂χ(w)⟩ = (z-w)⁻²`,
`⟨∂χ(z)χ(w)⟩ = -(z-w)⁻²` and `⟨∂χ(z)∂χ(w)⟩ = -2/(z-w)³`.
Each entry is zero at `z = w`. The derivative entries are derived here from
`G(z,w) = (z-w)⁻¹` in the first or second complex variable.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30)]
[ginsparg1988appliedcft] supplies the negative fermion kernel. The conversion `χ = iψ`,
the four-entry derivative table and its totalized coincident values are derived here.
-/
noncomputable def insertionContraction : Insertion → Insertion → ℂ
  | .field z, .field w => fermionContraction z w
  | .field z, .derivative w => ((z - w) ^ 2)⁻¹
  | .derivative z, .field w => -((z - w) ^ 2)⁻¹
  | .derivative z, .derivative w => -2 / (z - w) ^ 3

/-- Interchanging two odd insertions negates their contraction.

Source: Derived here from the explicit four-entry contraction table, including its
totalized coincident values; no additional hypothesis on the insertions is imposed.
-/
lemma insertionContraction_skew (a b : Insertion) :
    insertionContraction a b = -insertionContraction b a := by
  rcases a with z | z <;> rcases b with w | w
  all_goals
    by_cases h : z = w
    · subst w
      simp [insertionContraction, fermionContraction]
    · have hn := sub_ne_zero.mpr h
      have hnr := sub_ne_zero.mpr (Ne.symm h)
      dsimp [insertionContraction, fermionContraction]
      field_simp [hn, hnr]
      ring

/-- For `z ≠ w`, `ζ ↦ fermionContraction ζ w = (ζ-w)⁻¹` has complex derivative
`-(z-w)⁻²` at `z`, the contraction `⟨∂χ(z)χ(w)⟩`. Derived here from the explicit kernel.

Source: Derived here by complex differentiation of the explicit positive kernel
`(z-w)⁻¹`; the source does not state this formal derivative lemma.
-/
lemma hasDerivAt_fermionContraction_left {z w : ℂ} (hzw : z ≠ w) :
    HasDerivAt (fun ζ => fermionContraction ζ w)
      (insertionContraction (.derivative z) (.field w)) z := by
  have h := ((hasDerivAt_id z).sub_const w).inv (sub_ne_zero.mpr hzw)
  change HasDerivAt (fun ζ => fermionContraction ζ w) (-1 / (z - w) ^ 2) z at h
  refine h.congr_deriv ?_
  simp only [insertionContraction, neg_div, one_div]

/-- For `z ≠ w`, `fermionContraction z : ζ ↦ (z-ζ)⁻¹` has complex derivative
`(z-w)⁻²` at `w`, the contraction `⟨χ(z)∂χ(w)⟩`. Derived here from the explicit kernel.

Source: Derived here by complex differentiation of the explicit positive kernel
`(z-w)⁻¹`; the source does not state this formal derivative lemma.
-/
lemma hasDerivAt_fermionContraction_right {z w : ℂ} (hzw : z ≠ w) :
    HasDerivAt (fermionContraction z)
      (insertionContraction (.field z) (.derivative w)) w := by
  have h := ((hasDerivAt_const w z).sub (hasDerivAt_id w)).inv (sub_ne_zero.mpr hzw)
  change HasDerivAt (fermionContraction z) (-(0 - 1 : ℂ) / (z - w) ^ 2) w at h
  refine h.congr_deriv ?_
  simp only [insertionContraction, zero_sub, neg_neg, one_div]

private lemma hasDerivAt_inverse_square_left {z w : ℂ} (hzw : z ≠ w) :
    HasDerivAt (fun ζ : ℂ => ((ζ - w) ^ 2)⁻¹)
      (insertionContraction (.derivative z) (.derivative w)) z := by
  have hn := sub_ne_zero.mpr hzw
  have h := (((hasDerivAt_id z).sub_const w).pow 2).inv (pow_ne_zero 2 hn)
  refine h.congr_deriv ?_
  dsimp [insertionContraction]
  field_simp [hn]

/-- For `z ≠ w`, `ζ ↦ deriv (fermionContraction ζ) w` has complex derivative
`-2/(z-w)³` at `z`, the contraction `⟨∂χ(z)∂χ(w)⟩`. This is the derivative in the
first complex variable of the second-variable derivative, derived here from the kernel.

Source: Derived here by complex differentiation of the explicit positive kernel
`(z-w)⁻¹`; the source does not state this formal mixed derivative lemma.
-/
lemma hasDerivAt_fermionContraction_mixed {z w : ℂ} (hzw : z ≠ w) :
    HasDerivAt (fun ζ => deriv (fermionContraction ζ) w)
      (insertionContraction (.derivative z) (.derivative w)) z := by
  have hclosed : IsClosed ({w} : Set ℂ) := isClosed_singleton
  have hopen : IsOpen {ζ : ℂ | ζ ≠ w} := by
    change IsOpen (({w} : Set ℂ)ᶜ)
    exact hclosed.isOpen_compl
  have heq : (fun ζ => deriv (fermionContraction ζ) w) =ᶠ[𝓝 z]
      fun ζ => ((ζ - w) ^ 2)⁻¹ := by
    filter_upwards [hopen.mem_nhds hzw] with ζ hζ
    exact (hasDerivAt_fermionContraction_right hζ).deriv
  exact (hasDerivAt_inverse_square_left hzw).congr_of_eventuallyEq heq

/-! ## B. Signed Gaussian moments and point splitting -/

/-- Signed Gaussian moments for an arbitrary contraction `G` on ordered insertions:
`moment G [] = 1`, and `moment G (a :: as)` is the sum over `0 ≤ j < as.length` of
`(-1)^j * G a as[j] * moment G (as.eraseIdx j)`. The empty sum is zero.
This first-insertion pairing recurrence is defined here on finite insertion words.

Source: The finite-word first-insertion pairing recurrence is defined here for arbitrary
`G`. Its use as a signed Gaussian vacuum is a prescribed algebraic model.
-/
noncomputable def moment (G : Insertion → Insertion → ℂ) : List Insertion → ℂ
  | [] => 1
  | a :: as => ((as.zipIdx).map fun p =>
      (-1 : ℂ) ^ p.2 * G a p.1 * moment G (as.eraseIdx p.2)).sum
termination_by as => as.length
decreasing_by
  exact lt_of_le_of_lt (List.length_eraseIdx_le ..) (Nat.lt_succ_self _)
/-- For every contraction `G`, the empty ordered insertion word has
signed Gaussian moment `moment G [] = 1`.

Source: Derived here by evaluating the prescribed finite-word moment recurrence.
-/
@[simp] lemma moment_nil (G : Insertion → Insertion → ℂ) : moment G [] = 1 := by
  rw [moment]
/-- For every contraction `G` and insertion `a`, the one-insertion
signed Gaussian moment is `moment G [a] = 0`.

Source: Derived here by evaluating the prescribed finite-word moment recurrence.
-/
@[simp] lemma moment_one (G : Insertion → Insertion → ℂ) (a : Insertion) :
    moment G [a] = 0 := by
  simp [moment]
/-- For every contraction `G` and ordered insertions `a,b`, the
two-insertion signed Gaussian moment is `moment G [a,b] = G a b`.

Source: Derived here by evaluating the prescribed finite-word moment recurrence.
-/
@[simp] lemma moment_two (G : Insertion → Insertion → ℂ) (a b : Insertion) :
    moment G [a, b] = G a b := by
  simp [moment]

/-- For any contraction `G`, four ordered insertions have signed Gaussian moment
`G a b * G c d - G a c * G b d + G a d * G b c`.

Source: Derived here by evaluating the prescribed first-insertion pairing recurrence
on four ordered insertions; `G` is arbitrary.
-/
lemma moment_four (G : Insertion → Insertion → ℂ) (a b c d : Insertion) :
    moment G [a, b, c, d] = G a b * G c d - G a c * G b d + G a d * G b c := by
  simp [moment]
  ring

/-- Finite linear combinations of ordered field/derivative insertion words.

Source: This word algebra is defined here using Mathlib’s free monoid and complex
monoid algebra; it is a formal algebra, without a prescribed Hilbert representation.
-/
abbrev WordAlgebra := MonoidAlgebra ℂ (FreeMonoid Insertion)

/-- The complex linear functional on insertion words defined by
`vacuum G (word as) = moment G as` for any contraction `G`, extended linearly to
`WordAlgebra`. This signed Gaussian vacuum is defined here.

Source: This complex linear functional is defined here by the prescribed finite-word
moments and Mathlib’s linear-combination map. No positivity or Hilbert realization is asserted.
-/
noncomputable def vacuum (G : Insertion → Insertion → ℂ) : WordAlgebra →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ fun w : FreeMonoid Insertion => moment G w.toList).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The basis word represented by an ordered list of insertions.

Source: This basis-word map is defined here using Mathlib’s free monoid and monoid algebra.
-/
noncomputable def word (as : List Insertion) : WordAlgebra :=
  MonoidAlgebra.single (FreeMonoid.ofList as) 1
/-- For every contraction `G` and finite ordered list `as` of insertions,
`vacuum G (word as) = moment G as`.

Source: Derived here from the basis-word map and the prescribed linear vacuum functional.
-/
@[simp] lemma vacuum_word (G : Insertion → Insertion → ℂ) (as : List Insertion) :
    vacuum G (word as) = moment G as := by
  simp [vacuum, word, Finsupp.linearCombination_single]
/-- The basis word for the empty insertion list is the multiplicative
identity: `word [] = (1 : WordAlgebra)`.

Source: Derived here from the basis-word definition and Mathlib’s monoid-algebra unit.
-/
@[simp] lemma word_nil : word [] = (1 : WordAlgebra) := rfl
/-- For any finite ordered insertion lists `as,bs`, multiplication
concatenates their basis words: `word as * word bs = word (as ++ bs)`.

Source: Derived here from the basis-word definition and Mathlib’s monoid-algebra product.
-/
lemma word_mul (as bs : List Insertion) : word as * word bs = word (as ++ bs) := by
  simp [word, MonoidAlgebra.single_mul_single]
/-- For every contraction `G`, the signed Gaussian vacuum is normalized
on the unit: `vacuum G 1 = 1`.

Source: Derived here from the prescribed empty-word moment and linear vacuum functional.
-/
@[simp] lemma vacuum_one (G : Insertion → Insertion → ℂ) : vacuum G 1 = 1 := by
  rw [← word_nil, vacuum_word, moment_nil]

/-- The normal-ordered split stress
`-(1/2)(χ(z₁)∂χ(z₂) - G(χ(z₁), ∂χ(z₂)) * 1)` in `WordAlgebra`, for any contraction
`G`. The field is at `z₁`, its derivative at `z₂`, and the subtracted constant is
`G (.field z₁) (.derivative z₂)`. This word-algebra definition is made here.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§3.2, p. 30)]
[ginsparg1988appliedcft] gives `T = (1/2):ψ∂ψ:` with the negative fermion kernel.
The conversion `χ = iψ`, sign and explicit split word-algebra subtraction are defined here.
-/
noncomputable def stress (G : Insertion → Insertion → ℂ) (z₁ z₂ : ℂ) : WordAlgebra :=
  (-1 / 2 : ℂ) • (word [.field z₁, .derivative z₂] -
    G (.field z₁) (.derivative z₂) • 1)

/-- For every contraction `G` and split points `z₁,z₂`, the signed Gaussian vacuum
of the normal-ordered stress is zero: `vacuum G (stress G z₁ z₂) = 0`.

Source: Derived here from the prescribed two-insertion moment and normal-ordering
subtraction; no skewness or analytic hypothesis on `G` is needed.
-/
lemma vacuum_stress (G : Insertion → Insertion → ℂ) (z₁ z₂ : ℂ) :
    vacuum G (stress G z₁ z₂) = 0 := by
  simp [stress]

/-- For any contraction `G`, the signed Gaussian vacuum of
`stress G z₁ z₂ * stress G w₁ w₂` is
`(1/4)(-G(χ(z₁),χ(w₁)) G(∂χ(z₂),∂χ(w₂))
       + G(χ(z₁),∂χ(w₂)) G(∂χ(z₂),χ(w₁)))`.
The internal pairings cancel under normal ordering. This Wick computation for arbitrary
`G` is derived here from the finite-word moment recurrence.

Source: Derived here from the prescribed finite-word Gaussian recurrence and
normal-ordering subtraction; the arbitrary-contraction identity is not stated in the source.
-/
lemma vacuum_stress_mul_stress (G : Insertion → Insertion → ℂ) (z₁ z₂ w₁ w₂ : ℂ) :
    vacuum G (stress G z₁ z₂ * stress G w₁ w₂) = (1 / 4 : ℂ) *
      (-G (.field z₁) (.field w₁) * G (.derivative z₂) (.derivative w₂) +
        G (.field z₁) (.derivative w₂) * G (.derivative z₂) (.field w₁)) := by
  simp only [stress, sub_mul, mul_sub, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, mul_one, one_mul, map_smul, map_sub, word_mul,
    vacuum_word, List.cons_append, List.nil_append, moment_four, moment_two, vacuum_one,
    smul_eq_mul]
  ring

/-! ## C. The Majorana stress coincidence limit -/

/-- For `G = insertionContraction` with `⟨χ(z)χ(w)⟩ = (z-w)⁻¹`, the signed Gaussian
vacuum value of `stress G (z+ε.1) z * stress G (w+ε.2) w`, defined here for two complex
splits. Thus `χ` is at `z+ε.1` and `w+ε.2`, and `∂χ` is at `z` and `w`.

Source: This scalar split correlator is defined here from the prescribed finite-word
vacuum and positive contraction table; it is not a Hilbert-space operator correlator.
-/
noncomputable def splitStressCorrelator (z w : ℂ) (ε : ℂ × ℂ) : ℂ :=
  vacuum insertionContraction
    (stress insertionContraction (z + ε.1) z * stress insertionContraction (w + ε.2) w)

/-- `splitStressCorrelator z w (0,0) = (1/4)/(z-w)⁴` for all complex `z,w`, with
`⟨χ(z)χ(w)⟩ = (z-w)⁻¹`. Both sides are zero at `z = w` under the coincident-point
convention. This value is derived here by cancelling the internal Wick pairings.

Source: Derived here from the explicit positive kernel and finite-word Wick identity.
The all-points totalized value is an algebraic extension, not a physical coincident correlator.
-/
lemma splitStressCorrelator_zero (z w : ℂ) :
    splitStressCorrelator z w (0, 0) = (1 / 4 : ℂ) / (z - w) ^ 4 := by
  rw [splitStressCorrelator, vacuum_stress_mul_stress]
  simp only [add_zero, insertionContraction, fermionContraction, div_eq_mul_inv, ← inv_pow]
  ring

/-- For `z ≠ w`, `splitStressCorrelator z w`, the signed Gaussian vacuum product of
`-(1/2):χ(z+ε.1)∂χ(z):` and `-(1/2):χ(w+ε.2)∂χ(w):` with kernel `(z-w)⁻¹`, is
continuous at `(0,0)`. This continuity of the correlator is derived here.

Source: Derived here from continuity of the explicit cross contractions at distinct
centres after the internal Wick pairings cancel.
-/
lemma continuousAt_splitStressCorrelator {z w : ℂ} (hzw : z ≠ w) :
    ContinuousAt (splitStressCorrelator z w) (0, 0) := by
  have hn := sub_ne_zero.mpr hzw
  have h₀ : ContinuousAt (fun ε : ℂ × ℂ => fermionContraction (z + ε.1) (w + ε.2))
      (0, 0) := by
    exact ((continuousAt_const.add continuousAt_fst).sub
      (continuousAt_const.add continuousAt_snd)).inv₀ (by simpa using hn)
  have h₁ : ContinuousAt (fun ε : ℂ × ℂ => ((z + ε.1 - w) ^ 2)⁻¹) (0, 0) := by
    exact ((continuousAt_const.add continuousAt_fst).sub continuousAt_const).pow 2 |>.inv₀
      (by simpa using pow_ne_zero 2 hn)
  have h₂ : ContinuousAt (fun ε : ℂ × ℂ => -((z - (w + ε.2)) ^ 2)⁻¹) (0, 0) := by
    exact (((continuousAt_const.sub (continuousAt_const.add continuousAt_snd)).pow 2).inv₀
      (by simpa using pow_ne_zero 2 hn)).neg
  have hc : ContinuousAt (fun _ : ℂ × ℂ => (-2 : ℂ) / (z - w) ^ 3) (0, 0) :=
    continuousAt_const
  have heq : splitStressCorrelator z w = fun ε => (1 / 4 : ℂ) *
      (-fermionContraction (z + ε.1) (w + ε.2) * ((-2 : ℂ) / (z - w) ^ 3) +
        ((z + ε.1 - w) ^ 2)⁻¹ * (-((z - (w + ε.2)) ^ 2)⁻¹)) := by
    funext ε
    exact vacuum_stress_mul_stress _ _ _ _ _
  rw [heq]
  exact (continuousAt_const : ContinuousAt (fun _ : ℂ × ℂ => (1 / 4 : ℂ)) (0, 0)).mul
    ((h₀.neg.mul hc).add (h₁.mul h₂))

/-- **The Majorana stress vacuum correlator.** For `z ≠ w`, take the normal-ordered split
stresses `-(1/2):χ(z+ε₁)∂χ(z):` and `-(1/2):χ(w+ε₂)∂χ(w):`, with
`⟨χ(z)χ(w)⟩ = (z-w)⁻¹`. Their signed Gaussian vacuum product
`splitStressCorrelator z w (ε₁,ε₂)` tends to `1/(4(z-w)⁴) = (c/2)/(z-w)⁴`, with
`c = 1/2`, as `(ε₁,ε₂) → (0,0)` in the full complex product neighbourhood.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§3.1, (3.1) and the remark after it, p. 27; §3.2, p. 30)]
[ginsparg1988appliedcft] gives `(c/2)/(z-w)⁴` and `c = 1/2` for the negative kernel
`ψ(z)ψ(w) = -1/(z-w)` and `T = (1/2):ψ∂ψ:`. The conversion `χ = iψ`, signed Gaussian
vacuum and simultaneous Wick point-splitting computation are derived here. -/
theorem majoranaStressCorrelator_limit {z w : ℂ} (hzw : z ≠ w) :
    Tendsto (splitStressCorrelator z w) (𝓝 (0, 0))
      (𝓝 ((1 / 4 : ℂ) / (z - w) ^ 4)) := by
  simpa only [splitStressCorrelator_zero] using (continuousAt_splitStressCorrelator hzw).tendsto

end ConformalFieldTheory.Majorana
