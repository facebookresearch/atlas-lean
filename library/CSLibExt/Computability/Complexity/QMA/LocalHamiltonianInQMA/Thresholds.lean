/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# Polynomial-time encodings of the verifier thresholds

The completeness and soundness thresholds of the 2-local Hamiltonian verifier are
$c(n) = \frac{8P + 1}{16P}$ and $s(n) = \frac{8P - 1}{16P}$ with $P = (17 n + 3)(n + 1)$. Their
encodings as sign, numerator and denominator are polynomial-time computable from an input of
length $n$ and have nonzero denominators (`lhCompleteness_polyTime`, `lhSoundness_polyTime`):
the length of the input is computed in binary, and the numerator and denominator by binary
addition and multiplication.

Sources: S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University
Press, 2009, Chapter 1; C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-- **The product $P(n) = (17 n + 3)(n + 1)$.** -/
def thresholdDen (n : ℕ) : ℕ := labelBound n * (n + 1)

/-- **Encoding of the completeness threshold.** $(+, 8 P + 1, 16 P)$ for $P = P(|x|)$. -/
def lhCompletenessEnc (x : List Bool) : RatEnc :=
  (false, 8 * thresholdDen x.length + 1, 16 * thresholdDen x.length)

/-- **Encoding of the soundness threshold.** $(+, 8 P - 1, 16 P)$ for $P = P(|x|)$. -/
def lhSoundnessEnc (x : List Bool) : RatEnc :=
  (false, 8 * thresholdDen x.length - 1, 16 * thresholdDen x.length)

theorem thresholdDen_pos (n : ℕ) : 0 < thresholdDen n := by
  unfold thresholdDen labelBound
  positivity

theorem toRat_lhCompletenessEnc (x : List Bool) :
    toRat (lhCompletenessEnc x) = lhCompleteness x.length := by
  have hP : (0 : ℚ) < thresholdDen x.length := by exact_mod_cast thresholdDen_pos x.length
  unfold lhCompletenessEnc lhCompleteness toRat
  simp only [Bool.false_eq_true, ite_false, one_mul]
  unfold thresholdDen labelBound at hP ⊢
  push_cast at hP ⊢
  have h1 : (17 * (x.length : ℚ) + 3) ≠ 0 := by positivity
  have h2 : ((x.length : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem toRat_lhSoundnessEnc (x : List Bool) :
    toRat (lhSoundnessEnc x) = lhSoundness x.length := by
  have hP0 := thresholdDen_pos x.length
  have hP : (0 : ℚ) < thresholdDen x.length := by exact_mod_cast hP0
  unfold lhSoundnessEnc lhSoundness toRat
  simp only [Bool.false_eq_true, ite_false, one_mul]
  rw [Nat.cast_sub (by omega)]
  unfold thresholdDen labelBound at hP ⊢
  push_cast at hP ⊢
  have h1 : (17 * (x.length : ℚ) + 3) ≠ 0 := by positivity
  have h2 : ((x.length : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

-- `n ↦ a n + b` is raw polynomial-time.
private theorem polyRaw_affine (a b : ℕ) : PolyRaw (fun n : ℕ => a * n + b) :=
  PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair (PolyRaw.const a) PolyRaw.id)
    BinaryNatArith.natMul_raw) (PolyRaw.const b)) BinaryNatArith.natAdd_raw

private theorem polyRaw_thresholdDen : PolyRaw thresholdDen :=
  (PolyRaw.comp (PolyRaw.pair (polyRaw_affine 17 3) (polyRaw_affine 1 1))
    BinaryNatArith.natMul_raw).congr fun n => by
      simp only [thresholdDen, labelBound, one_mul]

private theorem polyRaw_scaled (e : ℕ) : PolyRaw (fun n : ℕ => e * thresholdDen n) :=
  (PolyRaw.comp polyRaw_thresholdDen (polyRaw_affine e 0)).congr fun n => by simp

-- `n ↦ (false, c P(n) + d, e P(n))` is raw polynomial-time.
private theorem polyRaw_enc (c d e : ℕ) :
    PolyRaw (fun n : ℕ => ((false, c * thresholdDen n + d, e * thresholdDen n) : RatEnc)) :=
  PolyRaw.pair (PolyRaw.const false)
    (PolyRaw.pair (PolyRaw.comp polyRaw_thresholdDen (polyRaw_affine c d)) (polyRaw_scaled e))

/-- **The completeness threshold has a polynomial-time encoding.** Some polynomial-time map sends
every input $x$ to an encoded rational with nonzero denominator and value $c(|x|)$. -/
theorem lhCompleteness_polyTime :
    ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = ((lhCompleteness x.length : ℚ) : ℝ) := by
  refine ⟨lhCompletenessEnc, ?_, fun x => ⟨?_, by rw [toRat_lhCompletenessEnc]⟩⟩
  · exact (PolyRaw.comp (PolyRaw.length (α := Bool)) (polyRaw_enc 8 1 16)).isPolyTime
  · have := thresholdDen_pos x.length
    simp only [lhCompletenessEnc]
    omega

/-- **The soundness threshold has a polynomial-time encoding.** Some polynomial-time map sends
every input $x$ to an encoded rational with nonzero denominator and value $s(|x|)$. -/
theorem lhSoundness_polyTime :
    ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = ((lhSoundness x.length : ℚ) : ℝ) := by
  refine ⟨lhSoundnessEnc, ?_, fun x => ⟨?_, by rw [toRat_lhSoundnessEnc]⟩⟩
  · have hsub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := BinaryNatArith.natSub_raw
    exact (PolyRaw.comp (PolyRaw.length (α := Bool))
      (PolyRaw.pair (PolyRaw.const false)
        (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair (polyRaw_scaled 8) (PolyRaw.const 1)) hsub)
          (polyRaw_scaled 16)))).isPolyTime
  · have := thresholdDen_pos x.length
    simp only [lhSoundnessEnc]
    omega

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
