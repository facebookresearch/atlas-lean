/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.StandardLocalCharacters
import Mathlib.Tactic

/-!
# Values and conductors of the standard local characters

The archimedean examples distinguish the real trace from the complex trace. The cubic root
of unity distinguishes the finite-place sign from its conjugate. At every prime of the
rational field the conductor and the inverse different are both the full valuation ring.
-/

noncomputable section

open NumberField NumberField.LocalCharacter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField NumberField.LiesOver

example : archimedean ℝ (1 / 2) = -1 := by
  apply Subtype.ext
  change Complex.exp (↑(2 * Real.pi * -(Algebra.trace ℝ ℝ (1 / 2))) * Complex.I) = -1
  rw [Algebra.trace_self_apply]
  convert Complex.exp_neg_pi_mul_I using 2
  push_cast
  ring

example : archimedean ℂ (1 / 4) = -1 := by
  apply Subtype.ext
  change Complex.exp (↑(2 * Real.pi * -(Algebra.trace ℝ ℂ (1 / 4))) * Complex.I) = -1
  rw [Algebra.trace_complex_apply]
  convert Complex.exp_neg_pi_mul_I using 2
  norm_num
  ring

example : padic 2 (1 / 2) = -1 := by
  apply Subtype.ext
  have h := ((padic_characterization (p := 2)).mpr rfl).2.2 1
  simpa only [Nat.cast_ofNat, pow_one, Circle.coe_neg, Circle.coe_one,
    show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I] using h

example : (padic 3 (1 / 3) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  simpa only [Nat.cast_ofNat, pow_one] using ((padic_characterization (p := 3)).mpr rfl).2.2 1

example (p : ℕ) [Fact p.Prime] : ∃! χ : AddChar ℚ_[p] Circle,
    Continuous χ ∧ (∀ x, χ x = 1 ↔ x ∈ PadicInt.subring p) ∧
      ∀ n : ℕ, (χ (1 / (p : ℚ_[p]) ^ n) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n) :=
  ⟨padic p, (padic_characterization (p := p)).mpr rfl, fun _ h ↦ padic_characterization.mp h⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

private local instance instRatSelf : Algebra ℚ ℚ := DivisionRing.toRatAlgebra

private local instance instSelfLiesOver : @Ideal.LiesOver _ _ _ _
    (@inst_ringOfIntegersAlgebra ℚ ℚ _ _ instRatSelf) v.asIdeal v.asIdeal := by
  constructor
  ext z
  have hz : RingOfIntegers.mapRingHom (algebraMap ℚ ℚ) z = z := by
    apply Subtype.ext
    change Rat.cast (z : ℚ) = (z : ℚ)
    simp
  change z ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (algebraMap ℚ ℚ) z ∈ v.asIdeal
  rw [hz]

private theorem rational_apply (x : v.adicCompletion ℚ) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let prime : Fact p.val.Prime := ⟨p.property⟩
    finite v v x = @padic p prime (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v x) := by
  let E := v.adicCompletion ℚ
  have hid : (adicCompletionMap v v).toAlgebra = Algebra.id E := by
    apply Algebra.algebra_ext
    intro y
    apply congr_fun ((v.denseRange_algebraMap ℚ).equalizer (continuous_adicCompletionMap v v)
      continuous_id _) y
    funext q
    exact adicCompletionMap_algebraMap v v q
  have htr : @Algebra.trace E E _ _ (adicCompletionMap v v).toAlgebra x = x := by
    rw [hid]
    exact Algebra.trace_self_apply x
  dsimp only
  change @padic _ ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
      (@Algebra.trace E E _ _ (adicCompletionMap v v).toAlgebra x)) = _
  rw [htr]

/-- **Rational conductor regression.** At each finite place of $\mathbb Q$, the conductor and
inverse different are both the valuation ring. This ring maps onto $\mathbb Z_p$ under the
canonical identification of the completion with $\mathbb Q_p$.

Source: the roadmap credits [B. Poonen, *Tate's thesis* (§4.3, paragraph after
Definition 4.5)][poonen2015tatesThesis] (not read; unverified). -/
public theorem MathlibExtTest.rationalLocalConductor :
    ∃ h : @Ideal.LiesOver _ _ _ _ (@inst_ringOfIntegersAlgebra ℚ ℚ _ _ DivisionRing.toRatAlgebra)
        v.asIdeal v.asIdeal,
      {a : v.adicCompletion ℚ | ∀ x : v.adicCompletionIntegers ℚ, @finite ℚ _ _ v v h (a * x) = 1} =
        (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) ∧
      (@inverseDifferent ℚ _ _ v v h : Set (v.adicCompletion ℚ)) = v.adicCompletionIntegers ℚ ∧
      Rat.HeightOneSpectrum.adicCompletion.padicEquiv v '' (@inverseDifferent ℚ _ _ v v h : Set _) =
        @PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v)
          ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩ := by
  refine ⟨instSelfLiesOver v, ?_⟩
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let prime : Fact p.val.Prime := ⟨p.property⟩
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have hk (t : v.adicCompletion ℚ) : finite v v t = 1 ↔ t ∈ v.adicCompletionIntegers ℚ := by
    rw [rational_apply, ((padic_characterization (p := p)).mpr rfl).2.1]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := hb.surjOn h
      exact e.injective he ▸ ha
    · exact fun h ↦ hb.mapsTo h
  have hcond : {a : v.adicCompletion ℚ | ∀ x : v.adicCompletionIntegers ℚ, finite v v (a * x) = 1} =
      (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
    ext a
    constructor
    · intro h
      exact (hk a).mp (by simpa using h 1)
    · intro ha x
      exact (hk _).mpr ((v.adicCompletionIntegers ℚ).toSubring.mul_mem ha x.property)
  have hd := ((standardLocalCharacters ℚ).2.2 v v).2.2.2.symm.trans hcond
  exact ⟨hcond, hd, hd ▸ hb.image_eq⟩
