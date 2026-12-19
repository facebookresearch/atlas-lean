/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCentralIdealDifferenceGroupRestriction
public import MathlibExt.RingTheory.OriginalIdealNativeLowDegreePresentation

/-!
# Actual central-difference criteria give native categorical and unique-gauge consequences

The actual original operator detects fixed ideal coefficients and makes crossed
coefficients principal. Existing native zero-object, short-exact and additive
equivalence constructors express those derived facts. No categorical vanishing,
principal-map isomorphism or unique-gauge outcome is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **Actual original difference injectivity earns the native H0 zero object.**
Fix \(G,R,I,v,s\) with an arbitrary ring and two-sided ideal. If the actual
operator \(L_s(b)=b-v(s)bv(s)^{-1}\) is injective, then
\[H^0(\widehat A_v)\quad\text{is a native zero object}.\]
Every native H0 element is proved zero from the original coefficient operator.

Source: derived here.
-/
theorem originalNativeH0_isZero_of_difference_injective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    Limits.IsZero (groupCohomology.H0 (normalizedIdealConjugationIntRep I v)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => (originalNativeH0_zero_of_difference_injective I v s hL x).trans
    (originalNativeH0_zero_of_difference_injective I v s hL y).symm⟩

/-- **Actual central-difference bijectivity earns the native H1 zero object.**
Fix \(G,R,I,v,s\) with actual group centrality of \(s\) and bijective original \(L_s\).
The proved original principalness criterion gives
\[H^1(\widehat A_v)\quad\text{is a native zero object}.\]
No H1-vanishing or zero-object result is supplied as a premise.

Source: derived here.
-/
theorem originalNativeH1_isZero_of_central_difference_bijective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    Limits.IsZero (groupCohomology.H1 (normalizedIdealConjugationIntRep I v)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => (originalNativeH1_zero_of_central_difference_bijective I v s hs hL x).trans
    (originalNativeH1_zero_of_central_difference_bijective I v s hs hL y).symm⟩

/-- **An actual injective ideal difference makes the native H1 presentation short exact.**
Fix \(G,R,I,v,s\) with injective actual \(L_s\). The original lifted principal map
is injective by evaluation at \(s\), while the original native H1 presentation
is exact and ends in the proved projection epimorphism. Therefore
\[\widehat I\longrightarrow Z_v\longrightarrow H^1(\widehat A_v)\]
is short exact in native ModuleCat, with no short-exactness outcome premise.

Source: derived here.
-/
theorem originalIdealNativeH1ShortComplex_shortExact_of_difference_injective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    (originalIdealNativeH1ShortComplex I v).ShortExact := by
  haveI : Mono (originalIdealNativeH1ShortComplex I v).f := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro b c hbc
    apply ULift.ext
    apply hL
    exact congrArg (fun a : originalCrossedIdealCoefficientAddSubgroup I v => a.val s) hbc
  haveI : Epi (originalIdealNativeH1ShortComplex I v).g :=
    originalIdealNativeH1ShortComplex_epi I v
  exact ⟨originalIdealNativeH1ShortComplex_exact I v⟩

/-- **The actual original central-difference criterion makes the principal map bijective.**
Fix \(G,R,I,v,s\) with actual centrality and bijective original \(L_s\).
Then
\[d_v:I\to Z_v\quad\text{is bijective}.\]
Injectivity comes from evaluation at \(s\), and surjectivity comes from the
derived principalness of every original crossed coefficient.

Source: derived here.
-/
theorem originalPrincipalCrossedIdealMap_bijective_of_central_difference
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    Function.Bijective (principalCrossedIdealCoefficientAddMap I v) := by
  constructor
  · intro b c hbc
    apply hL.1
    exact congrArg (fun a : originalCrossedIdealCoefficientAddSubgroup I v => a.val s) hbc
  · intro a
    exact AddMonoidHom.mem_range.mp
      (originalCrossedCoeff_principal_of_central_difference_bijective I v s hs hL a)

/-- **The actual principal-map bijection gives an original additive coefficient equivalence.**
Fix \(G,R,I,v,s\) above with actual centrality and bijective original \(L_s\).
The native additive equivalence constructor gives
\[I\simeq^+Z_v,\qquad b\mapsto d_vb.\]
Its input is the derived bijection of the actual original principal map,
not an expected coefficient equivalence.

Source: derived here.
-/
def originalPrincipalCrossedIdealEquivOfCentralDifference
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (s : G)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    I ≃+ originalCrossedIdealCoefficientAddSubgroup I v :=
  AddEquiv.ofBijective (principalCrossedIdealCoefficientAddMap I v)
    (originalPrincipalCrossedIdealMap_bijective_of_central_difference I v s hs hL)

/-- **Every original quotient lift has a unique actual invisible kernel-unit gauge.**
Fix \(G,R,I,v,s\) with square-zero ideal products, actual group centrality,
and bijective original \(L_s\). For an original lift \(m\) with \(\bar m=\bar v\),
\[\exists!b\in I,\qquad (1+b)v(g)(1+b)^{-1}=m(g)\quad(g\in G).\]
Existence uses derived native H1 vanishing, while uniqueness is detected by
the actual original ideal difference operator.

Source: derived here.
-/
theorem originalUniqueKernelGauge_of_central_difference_bijective
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (s : G) (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s))
    (m : G →* Rˣ)
    (hm : ∀ g : G, idealUnitReduction I (m g) = idealUnitReduction I (v g)) :
    ∃! b : I, originalUnitGroupKernelGauge I hI b v = m := by
  have hex : ∃ b : I, originalUnitGroupKernelGauge I hI b v = m := by
    apply (originalUnitGroupKernelGauge_exists_iff_nativeH1_eq I hI v m v
      (fun _ => rfl) hm).mpr
    have hzero := originalNativeH1_zero_of_central_difference_bijective I v s hs hL
    exact (hzero _).trans (hzero _).symm
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, ?_⟩
  intro c hc
  exact originalKernelGauge_injective_of_difference_injective I hI v s hL.1
    (hc.trans hb.symm)

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
