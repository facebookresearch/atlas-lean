/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCentralIdealDifferenceNativeLowDegree

/-!
# Actual ideal coefficients transport original central-difference criteria

The original additive ideal coefficient map intertwines the actual
operators 1-conjugation(vs). An actual ideal-map bijection transports
operator injectivity and surjectivity, and therefore the original
native low-degree vanishing criteria, without a cohomology outcome premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual original ring coefficients intertwine the actual ideal-difference operators.**
Fix \(G,R,S,I,J,f,v\) with arbitrary rings and \(I\subseteq f^{-1}(J)\),
and let \(s\in G\). The original additive ideal map satisfies
\[f_I\circ L_s=L'_s\circ f_I,\qquad
L_s(b)=b-v(s)bv(s)^{-1}.\]
The target representation is the actual original unit-coefficient image \(v_f\).

Source: derived here.
-/
theorem originalIdealDifferenceOperator_coefficient_naturality
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (s : G) (b : I) :
    idealCoefficientAddMap I J f h (originalIdealDifferenceOperator I v s b) =
      originalIdealDifferenceOperator J (mappedUnitGroupBase f v) s
        (idealCoefficientAddMap I J f h b) := by
  change idealCoefficientAddMap I J f h (b - unitIdealConjugation I (v s) b) =
    idealCoefficientAddMap I J f h b - unitIdealConjugation J
      (Units.map f.toMonoidHom (v s)) (idealCoefficientAddMap I J f h b)
  rw [map_sub, unitIdealConjugation_coefficient_naturality]

/-- **An actual ideal-map bijection transports original difference injectivity.**
Fix \(G,R,S,I,J,f,v,s\) above. If the actual ideal coefficient map \(f_I\)
is bijective and the original \(L_s\) is injective, then the actual target
\(L'_s\) is injective. Original target coefficients lift through \(f_I\),
and the earned operator square detects their original preimages.

Source: derived here.
-/
theorem originalIdealDifferenceOperator_target_injective
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (s : G)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h))
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    Function.Injective (originalIdealDifferenceOperator J (mappedUnitGroupBase f v) s) := by
  intro b c hbc
  obtain ⟨a, rfl⟩ := hf.2 b
  obtain ⟨d, rfl⟩ := hf.2 c
  apply congrArg (idealCoefficientAddMap I J f h)
  apply hL
  apply hf.1
  rw [originalIdealDifferenceOperator_coefficient_naturality,
    originalIdealDifferenceOperator_coefficient_naturality]
  exact hbc

/-- **An actual surjective ideal coefficient map transports original difference surjectivity.**
Fix \(G,R,S,I,J,f,v,s\) above. If \(f_I\) and the original \(L_s\) are surjective,
the actual target \(L'_s\) is surjective. The original coefficient preimage
and original operator preimage give its actual target preimage through \(f_I\).
No target-surjectivity outcome is imposed as a premise.

Source: derived here.
-/
theorem originalIdealDifferenceOperator_target_surjective
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (s : G)
    (hf : Function.Surjective (idealCoefficientAddMap I J f h))
    (hL : Function.Surjective (originalIdealDifferenceOperator I v s)) :
    Function.Surjective (originalIdealDifferenceOperator J (mappedUnitGroupBase f v) s) := by
  intro c
  obtain ⟨a, ha⟩ := hf c
  obtain ⟨b, hb⟩ := hL a
  refine ⟨idealCoefficientAddMap I J f h b, ?_⟩
  rw [← originalIdealDifferenceOperator_coefficient_naturality, hb, ha]

/-- **Actual ideal-map and difference bijectivity earn target native H1 vanishing.**
Fix \(G,R,S,I,J,f,v,s\) above, with actual group centrality of \(s\).
If \(f_I\) and \(L_s\) are bijective, the earned target operator \(L'_s\)
is bijective and the existing native target H1 satisfies
\[\forall x\in H^1(\widehat A_{v_f}),\quad x=0.\]
Neither target operator bijectivity nor H1 vanishing is assumed.

Source: derived here.
-/
theorem originalNativeH1_target_zero_of_central_difference_bijective
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h))
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H1
      (normalizedIdealConjugationIntRep J (mappedUnitGroupBase f v)), x = 0 := by
  apply originalNativeH1_zero_of_central_difference_bijective
    J (mappedUnitGroupBase f v) s hs
  exact ⟨originalIdealDifferenceOperator_target_injective I J f h v s hf hL.1,
    originalIdealDifferenceOperator_target_surjective I J f h v s hf.2 hL.2⟩

/-- **Actual ideal-map bijectivity and original difference injectivity earn target native H0 zero.**
Fix \(G,R,S,I,J,f,v,s\) above with actual bijective ideal coefficient map and injective \(L_s\).
The earned target difference injectivity gives
\[\forall x\in H^0(\widehat A_{v_f}),\quad x=0.\]
The original independent ring universes and actual coefficient maps are retained.

Source: derived here.
-/
theorem originalNativeH0_target_zero_of_difference_injective
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (s : G)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h))
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H0
      (normalizedIdealConjugationIntRep J (mappedUnitGroupBase f v)), x = 0 :=
  originalNativeH0_zero_of_difference_injective J (mappedUnitGroupBase f v) s
    (originalIdealDifferenceOperator_target_injective I J f h v s hf hL)

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
