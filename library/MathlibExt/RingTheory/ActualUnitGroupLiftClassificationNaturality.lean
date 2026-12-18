/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ActualUnitGroupLiftCoefficientNaturality

/-!
# Actual quotient-lift fibers and crossed-coefficient classification commute with ring maps

The actual original lift and crossed-coefficient fibers map through an arbitrary
coefficient ring map. Their explicit classification equivalence commutes with those
maps; injective coefficients detect equality of original lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {G : Type uG} [Group G] {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **An actual ring coefficient maps the entire original quotient-lift fiber.**
Fix a group \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and a unit representation
\(v:G\to R^\times\). A lift \(m\) lies in the fiber when
\(\overline{m(x)}=\overline{v(x)}\) for every \(x\in G\).

The induced fiber map sends \(m\) to \(\mathrm{Units}(f)\circ m\),
with quotient agreement supplied by the actual reduction square.

Source: derived here.
-/
def mappedUnitGroupLiftFiber (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x)} →
      {m : G →* Sˣ // ∀ x : G, idealUnitReduction J (m x) =
        idealUnitReduction J (mappedUnitGroupBase f v x)} := fun m =>
  ⟨mappedUnitGroupBase f m.val, mappedUnitGroupLift_reduction I J f h m.val v m.property⟩

/-- **The actual ring coefficient maps the entire crossed-ideal-coefficient fiber.**
Fix a group \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
A crossed coefficient is \(a:G\to I\) with \(a(1)=0\) and
\(a(xy)=a(x)+v(x)a(y)v(x)^{-1}\).

The induced map sends \(a\) to \(f_I\circ a:G\to J\),
retaining its actual identity and crossed-conjugation laws.

Source: derived here.
-/
def mappedUnitGroupCrossedCoefficientFiber (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    {a : G → I // a 1 = 0 ∧ ∀ x y : G, a (x * y) =
      a x + unitIdealConjugation I (v x) (a y)} →
      {a : G → J // a 1 = 0 ∧ ∀ x y : G, a (x * y) = a x +
        unitIdealConjugation J (mappedUnitGroupBase f v x) (a y)} := fun a =>
  ⟨mappedUnitCrossedCoefficients I J f h a.val,
    mappedUnitCrossedCoefficients_one I J f h a.val a.property.1,
    mappedUnitCrossedCoefficients_mul I J f h v a.val a.property.2⟩

/-- **The full original lift classification commutes with actual ring coefficients.**
Fix a group \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\)
whose pairwise products vanish, and \(f:R\to S\) with
\(I\subseteq f^{-1}(J)\). For \(v:G\to R^\times\), let \(C_I\)
and \(C_J\) be the actual quotient-lift-to-crossed-coefficient equivalences.
Write \(L_f,A_f\) for the actual fiber maps on lifts and coefficients.

For every original quotient lift \(m\),
\[C_J(L_f(m))=A_f(C_I(m)).\]
This compares the original recovered ideal coefficients without a desired-square premise.

Source: derived here.
-/
theorem actualUnitGroupLiftCrossedCoefficientEquiv_naturality
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0) (v : G →* Rˣ)
    (m : {m : G →* Rˣ // ∀ x : G, idealUnitReduction I (m x) =
      idealUnitReduction I (v x)}) :
    actualUnitGroupLiftCrossedCoefficientEquiv J hJ (mappedUnitGroupBase f v)
        (mappedUnitGroupLiftFiber I J f h v m) =
      mappedUnitGroupCrossedCoefficientFiber I J f h v
        (actualUnitGroupLiftCrossedCoefficientEquiv I hI v m) := by
  apply Subtype.ext
  funext x
  exact (actualUnitLiftIdealCoefficient_naturality I J f h hI hJ
    m.val v m.property x).symm

/-- **An injective ring coefficient detects equality of the original unit-group maps.**
Fix a group \(G\), arbitrary rings \(R,S\), and an injective ring map
\(f:R\to S\). For actual unit-group homomorphisms \(m,n:G\to R^\times\),
\[\mathrm{Units}(f)\circ m=\mathrm{Units}(f)\circ n\implies m=n.\]
The proof detects actual unit values; it uses no flatness or tensor-preservation premise.

Source: derived here.
-/
theorem mappedUnitGroupBase_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (mappedUnitGroupBase (G := G) f) := by
  intro m n hmn
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply hf
  exact congrArg (fun p : G →* Sˣ => (p x).val) hmn

/-- **Injective coefficients faithfully transport the entire original quotient-lift fiber.**
Fix a group \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
If \(f\) is injective, the actual lift-fiber map \(L_f\) is injective:
\[L_f(m)=L_f(n)\implies m=n.\]
The original quotient conditions are retained and no property of tensor products is inferred.

Source: derived here.
-/
theorem mappedUnitGroupLiftFiber_injective (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Injective f) (v : G →* Rˣ) :
    Function.Injective (mappedUnitGroupLiftFiber I J f h v) := by
  intro m n hmn
  apply Subtype.ext
  apply mappedUnitGroupBase_injective f hf
  exact congrArg Subtype.val hmn

end MathlibExt.UnitGroupLiftReconstruction
