/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients
import MathlibExt.NumberTheory.QuadraticForms.PrimitiveRepresentationsRoots
import MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard

/-!
# Primitive representation coefficients in the one-class case

For the principal form at an odd negative fundamental discriminant, reduction leaves only one
form when the class number is one. Each square root of the discriminant then contributes the two
primitive vectors exchanged by negation.
-/

namespace MetaMathlibExt.StarkHeegner

open BinaryQuadraticForm

/-- **Primitive coefficients of the principal form.** Let $D=1-4c<-4$ be fundamental with
$h(D)=1$. For $n>0$, the number of coprime pairs $(x,y)\in\mathbb Z^2$ with
$x^2+xy+cy^2=n$ is $2\sum_{ab=n}|\mu(a)|\chi_D(b)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, (17.4)–(17.8))][openmaths2026classnumbersi]. This is the primitive-vector version. -/
public theorem principal_primitive_count {c n : ℕ} (hn : 0 < n) (hc : 1 < c)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) :
    (Nat.card {z : ℤ × ℤ // IsCoprime z.1 z.2 ∧ z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2 = n} : ℤ) =
      2 * AbsMoebiusKronecker.nu (1 - 4 * (c : ℤ)) n := by
  let D := 1 - 4 * (c : ℤ)
  have hneg : D < -4 := by dsimp [D]; omega
  have hcard : (reducedFormsOfDiscriminant D).card = 1 :=
    (card_reducedFormsOfDiscriminant_of_isFundamental ⟨by omega, hf⟩).trans hone
  have hmem : ((1, 1, c) : ℤ × ℤ × ℤ) ∈ reducedFormsOfDiscriminant D := by
    apply GaussClassNumberTotient.mem_reducedForms.mpr
    simp only [D, IsGaussReduced_iff, discrim, one_pow, abs_one]
    exact ⟨⟨by decide, by omega, le_rfl, by omega, fun _ ↦ by decide⟩, by ring⟩
  obtain ⟨f, he⟩ := Finset.card_eq_one.mp hcard
  have hf' : ((1, 1, c) : ℤ × ℤ × ℤ) = f := Finset.mem_singleton.mp (he ▸ hmem)
  have hrep := sum_natCard_primitiveRepresentations hf hneg hn
  change (∑ f ∈ reducedFormsOfDiscriminant D, _) = _ at hrep
  rw [he, ← hf', Finset.sum_singleton] at hrep
  have hroot := card_filter_sq_sub_dvd_eq_nu hf hn.ne'
  simpa [D, ← hroot, one_mul, Nat.cast_mul] using congrArg (fun t : ℕ ↦ (t : ℤ)) hrep

end MetaMathlibExt.StarkHeegner
