/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCentralIdealDifferenceNativeLowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Actual original generator operators earn finite-cyclic native cohomology vanishing

Use the existing native finite-cyclic norm short complexes and cohomology
isomorphisms. Actual injectivity and surjectivity of the generator difference
make those complexes exact, without an expected cohomology outcome. The
original ideal-conjugation model enters through its explicit common-height adapters.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u uG uR

namespace MathlibExt.OriginalIdealFiniteCyclic

open CategoryTheory Limits
open Rep Rep.FiniteCyclicGroup
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.SquareZeroBoundary

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **Actual generator-difference injectivity makes the native even norm complex exact.**
Fix a finite commutative group \(G\), commutative scalar ring \(k\), native representation \(A\),
and original \(g\in G\). Let \(T_g=\rho_A(g)-1\) and \(N_A\) be the native norm map.
If the actual \(T_g\) is injective, then
\[A\xrightarrow{N_A}A\xrightarrow{T_g}A\]
is exact. An actual element in the kernel is zero, with original norm preimage zero.

Source: derived here.
-/
theorem nativeNormEven_exact_of_actual_generator_injective (A : Rep k G) (g : G)
    (hT : Function.Injective (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    (normHomCompSub A g).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  have hx0 : x = 0 := hT (hx.trans (map_zero _).symm)
  refine ⟨0, ?_⟩
  simpa only [map_zero] using hx0.symm

/-- **Actual generator-difference surjectivity makes the native odd norm complex exact.**
Fix \(G,k,A,g\) above. If the actual \(T_g\) is surjective, then
\[A\xrightarrow{T_g}A\xrightarrow{N_A}A\]
is exact. Each original norm-kernel element has an actual preimage under \(T_g\).
No exactness or norm-kernel image outcome is assumed.

Source: derived here.
-/
theorem nativeNormOdd_exact_of_actual_generator_surjective (A : Rep k G) (g : G)
    (hT : Function.Surjective (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    (subCompNormHom A g).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x _
  exact hT x

/-- **Actual generator injection earns the native finite-cyclic H0 zero object.**
Fix \(G,k,A,g\) above and assume \(g\) generates the original finite group.
If actual \(T_g\) is injective, its native kernel is zero, so the existing
finite-cyclic isomorphism gives
\[H^0(G,A)\quad\text{a native zero object}.\]
No cohomology vanishing premise or new H0 factory is introduced.

Source: derived here.
-/
theorem nativeFiniteCyclic_H0_isZero_of_actual_generator_injective (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hT : Function.Injective (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    IsZero (groupCohomology A 0) := by
  letI : Subsingleton (LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) :=
    ⟨fun x y => Subtype.ext (hT (x.property.trans y.property.symm))⟩
  have hK : IsZero (ModuleCat.of k
      (LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap)) :=
    ModuleCat.isZero_of_subsingleton _
  exact IsZero.of_iso hK (groupCohomologyIso₀ A g hg)

/-- **Actual generator injection earns zero in every positive even native cyclic degree.**
Fix \(G,k,A,g\) above with actual generation, and let \(n>0\) be even.
Injectivity of actual \(T_g\) makes the native norm-even short complex exact.
The existing native cyclic isomorphism therefore gives \(H^n(G,A)=0\).
No periodic complex or cohomology factory is duplicated.

Source: derived here.
-/
theorem nativeFiniteCyclic_even_isZero_of_actual_generator_injective
    (A : Rep k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hT : Function.Injective (applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (n : ℕ) [NeZero n] (hn : Even n) : IsZero (groupCohomology A n) := by
  have hZ := (ShortComplex.exact_iff_isZero_homology _).mp
    (nativeNormEven_exact_of_actual_generator_injective A g hT)
  exact IsZero.of_iso hZ (groupCohomologyIsoEven A g hg n hn)

/-- **Actual generator surjection earns zero in every odd native cyclic degree.**
Fix \(G,k,A,g\) above with actual generation, and let \(n\) be odd.
Surjectivity of actual \(T_g\) makes the native norm-odd short complex exact.
The existing native cyclic isomorphism therefore gives \(H^n(G,A)=0\).
No cohomology-zero or norm-image conclusion is assumed.

Source: derived here.
-/
theorem nativeFiniteCyclic_odd_isZero_of_actual_generator_surjective
    (A : Rep k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hT : Function.Surjective (applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (n : ℕ) (hn : Odd n) : IsZero (groupCohomology A n) := by
  have hZ := (ShortComplex.exact_iff_isZero_homology _).mp
    (nativeNormOdd_exact_of_actual_generator_surjective A g hT)
  exact IsZero.of_iso hZ (groupCohomologyIsoOdd A g hg n hn)

/-- **Actual generator bijectivity earns zero in every native finite-cyclic cohomology degree.**
Fix \(G,k,A,g\) above with actual generation and bijective original \(T_g\).
Then
\[\forall n\in\mathbb N,\qquad H^n(G,A)\text{ is a native zero object}.\]
Degree zero, even and odd cases reuse the existing native cyclic models.

Source: derived here.
-/
theorem nativeFiniteCyclic_all_isZero_of_actual_generator_bijective
    (A : Rep k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hT : Function.Bijective (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    ∀ n : ℕ, IsZero (groupCohomology A n) := by
  intro n
  by_cases hn0 : n = 0
  · subst n
    exact nativeFiniteCyclic_H0_isZero_of_actual_generator_injective A g hg hT.1
  · letI : NeZero n := ⟨hn0⟩
    rcases Nat.even_or_odd n with hn | hn
    · exact nativeFiniteCyclic_even_isZero_of_actual_generator_injective A g hg hT.1 n hn
    · exact nativeFiniteCyclic_odd_isZero_of_actual_generator_surjective A g hg hT.2 n hn

section OriginalIdeal

variable {G₀ : Type uG} [CommGroup G₀] [Fintype G₀] {R : Type uR} [Ring R]

/-- **Actual original ideal-difference bijectivity lifts to the native generator operator.**
Fix \(G₀,R,I,v,s\) with arbitrary ring and two-sided ideal. If the original operator
\(L_s(b)=b-v(s)bv(s)^{-1}\) is bijective, then the actual normalized native
\(T_{\hat s}=\widehat\rho(\hat s)-1\) is bijective.
The original down value is \(-L_s(b)\), so both actual inverse directions are retained.

Source: derived here.
-/
theorem originalIdeal_native_generator_bijective (I : Ideal R) [I.IsTwoSided]
    (v : G₀ →* Rˣ) (s : G₀)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    Function.Bijective
      (applyAsHom (normalizedIdealConjugationIntRep I v) (ULift.up s) -
        𝟙 (normalizedIdealConjugationIntRep I v)).hom.toLinearMap := by
  constructor
  · intro a b hab
    apply ULift.ext
    apply hL.1
    have h := congrArg ULift.down hab
    change unitIdealConjugation I (v s) a.down - a.down =
      unitIdealConjugation I (v s) b.down - b.down at h
    simpa only [neg_sub] using congrArg Neg.neg h
  · intro b
    obtain ⟨a, ha⟩ := hL.2 (-b.down)
    refine ⟨ULift.up a, ?_⟩
    apply ULift.ext
    change unitIdealConjugation I (v s) a - a = b.down
    have h := congrArg Neg.neg ha
    simpa only [neg_sub, neg_neg] using h

/-- **Actual original ideal operators earn vanishing in all native finite-cyclic degrees.**
Fix finite commutative \(G₀\), arbitrary \(R\), two-sided ideal \(I\), and original \(v\).
If \(s\) generates \(G₀\) and actual \(L_s\) is bijective, then
\[\forall n,\qquad H^n(\widehat G₀,\widehat A_v)\text{ is a native zero object}.\]
Original universes remain independent through explicit up/down adapters.

Source: derived here.
-/
theorem originalIdeal_nativeFiniteCyclic_all_isZero (I : Ideal R) [I.IsTwoSided]
    (v : G₀ →* Rˣ) (s : G₀) (hs : ∀ x : G₀, x ∈ Subgroup.zpowers s)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    ∀ n : ℕ, IsZero (groupCohomology (normalizedIdealConjugationIntRep I v) n) := by
  apply nativeFiniteCyclic_all_isZero_of_actual_generator_bijective
    (normalizedIdealConjugationIntRep I v) (ULift.up s)
  · intro x
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hs x.down)
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨z, ?_⟩
    apply ULift.ext
    exact hz
  · exact originalIdeal_native_generator_bijective I v s hL

end OriginalIdeal

end MathlibExt.OriginalIdealFiniteCyclic
