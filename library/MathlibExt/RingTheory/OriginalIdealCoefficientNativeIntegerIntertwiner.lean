/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealConjugationNativeIntegerRep
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Actual ideal coefficients give native integer-linear intertwiners

Original ring maps retain ideal membership, addition and unit-conjugation order.
Their native integer-linear maps are actual intertwiners of the earned ideal
representations. Identity, composition, cocycles and coboundaries retain the
original maps, with independent ring and carrier universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS uT

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]

/-- **An actual original ideal coefficient is a native integer-linear intertwiner.**
Fix a group \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
Let \(A_I,A_J\) be the native integer representations from original conjugation,
with target base \(v_f=\mathrm{Units}(f)\circ v\). The actual ideal map gives
\[f_I:A_I\longrightarrow A_J,\qquad
f_I(v(g)bv(g)^{-1})=v_f(g)f_I(b)v_f(g)^{-1}.\]
Its integer linearity comes from the original additive homomorphism.

Source: derived here.
-/
def originalIdealCoefficientIntIntertwiner (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    Representation.IntertwiningMap (originalIdealConjugationIntRep I v).ρ
      (originalIdealConjugationIntRep J (mappedUnitGroupBase f v)).ρ where
  toLinearMap := (idealCoefficientAddMap I J f h).toIntLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro b
    exact unitIdealConjugation_coefficient_naturality I J f h (v g) b

/-- **The native integer intertwiner retains the original ideal coefficient value.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\).

Source: derived here.
-/
theorem originalIdealCoefficientIntIntertwiner_apply (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (v : G →* Rˣ) (b : I) :
    originalIdealCoefficientIntIntertwiner I J f h v b =
      idealCoefficientAddMap I J f h b := rfl

/-- **Actual original ring coefficients retain native one-cocycles.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\).
If \(a(gh)=g\cdot a(h)+a(g)\) for the earned original ideal action, then
\[a_f(gh)=g\cdot a_f(h)+a_f(g),\qquad a_f=f_I\circ a,\]
for the earned target action from \(v_f\). The original native cocycle
predicate is transported through actual addition and conjugation maps.

Source: derived here.
-/
theorem originalIdealCoefficient_nativeIsCocycle (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (a : G → I)
    (ha : letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
      groupCohomology.IsCocycle₁ a) :
    letI : DistribMulAction G J :=
      originalIdealConjugationDistribMulAction J (mappedUnitGroupBase f v)
    groupCohomology.IsCocycle₁ (fun g => idealCoefficientAddMap I J f h (a g)) := by
  letI : DistribMulAction G J :=
    originalIdealConjugationDistribMulAction J (mappedUnitGroupBase f v)
  intro g k
  have hgk := ha g k
  change a (g * k) = unitIdealConjugation I (v g) (a k) + a g at hgk
  change idealCoefficientAddMap I J f h (a (g * k)) =
    unitIdealConjugation J (Units.map f.toMonoidHom (v g))
      (idealCoefficientAddMap I J f h (a k)) + idealCoefficientAddMap I J f h (a g)
  rw [hgk, map_add, unitIdealConjugation_coefficient_naturality]

/-- **Actual original ring coefficients retain native one-coboundaries.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\).
No boundary or reconstruction result is assumed for the target.

Source: derived here.
-/
theorem originalIdealCoefficient_nativeIsCoboundary (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (a : G → I)
    (ha : letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
      groupCohomology.IsCoboundary₁ a) :
    letI : DistribMulAction G J :=
      originalIdealConjugationDistribMulAction J (mappedUnitGroupBase f v)
    groupCohomology.IsCoboundary₁ (fun g => idealCoefficientAddMap I J f h (a g)) := by
  letI : DistribMulAction G J :=
    originalIdealConjugationDistribMulAction J (mappedUnitGroupBase f v)
  obtain ⟨c, hc⟩ := ha
  refine ⟨idealCoefficientAddMap I J f h c, ?_⟩
  intro g
  have hcg := hc g
  change unitIdealConjugation I (v g) c - c = a g at hcg
  change unitIdealConjugation J (Units.map f.toMonoidHom (v g))
      (idealCoefficientAddMap I J f h c) - idealCoefficientAddMap I J f h c =
    idealCoefficientAddMap I J f h (a g)
  rw [← unitIdealConjugation_coefficient_naturality I J f h (v g) c, ← map_sub, hcg]

/-- **The actual native integer intertwiners retain original ring-map composition.**
Fix \(G\), arbitrary rings \(R,S,T\), two-sided ideals \(I,J,K\), ring maps
\(f:R\to S\), \(g:S\to T\) with \(f(I)\subseteq J\), \(g(J)\subseteq K\),
and \(v:G\to R^\times\). Then
\[g_J^{\mathrm{native}}\circ f_I^{\mathrm{native}}=(gf)_I^{\mathrm{native}}.\]
The common map is the actual original ideal coefficient \(b\mapsto g(f(b))\).

Source: derived here.
-/
theorem originalIdealCoefficientIntIntertwiner_comp (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (K : Ideal T) [K.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (g : S →+* T) (k : J ≤ K.comap g)
    (v : G →* Rˣ) :
    (originalIdealCoefficientIntIntertwiner J K g k (mappedUnitGroupBase f v)).comp
        (originalIdealCoefficientIntIntertwiner I J f h v) =
      originalIdealCoefficientIntIntertwiner I K (g.comp f)
        (fun _ hb => k (h hb)) v := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  rfl

/-- **The original identity coefficient gives the native integer identity intertwiner.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).

Source: derived here.
-/
theorem originalIdealCoefficientIntIntertwiner_id (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) :
    originalIdealCoefficientIntIntertwiner I I (RingHom.id R) (fun _ hb => hb) v =
      Representation.IntertwiningMap.id (originalIdealConjugationIntRep I v).ρ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  rfl

/-- **Actual ideal-map bijectivity earns a native integer representation equivalence.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\).

Source: derived here.
-/
def originalIdealCoefficientIntEquiv (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    Representation.Equiv (originalIdealConjugationIntRep I v).ρ
      (originalIdealConjugationIntRep J (mappedUnitGroupBase f v)).ρ :=
  (originalIdealCoefficientIntIntertwiner I J f h v).ofBijective hf

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
