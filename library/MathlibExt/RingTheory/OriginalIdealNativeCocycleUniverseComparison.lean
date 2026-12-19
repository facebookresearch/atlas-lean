/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealConjugationNativeIntegerRep

/-!
# Explicit common-height adapters compare original crossed coefficients with native one-cocycles

Mathlib's low-degree cohomology model uses a common universe. Lift the original
group, ideal and integer coefficient ring to U=max(uG,uR), use the earned original
conjugation action, and compare actual cocycles by the original up/down maps.
No smallness or desired model isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G] {R : Type uR} [Ring R]

/-- **The original ideal action gives the native common-height integer representation.**
Fix an arbitrary group \(G\), ring \(R\), two-sided ideal \(I\), and
\(v:G\to R^\times\), with independent universes \(u_G,u_R\).
Put \(U=\max(u_G,u_R)\), \(\widehat G=\mathrm{ULift}(G)\),
\(\widehat I=\mathrm{ULift}(I)\), and \(\widehat{\mathbb Z}=\mathrm{ULift}(\mathbb Z)\).
The original action gives the native representation over \(\widehat{\mathbb Z}\),
with \(\hat g\cdot\hat b=\mathrm{up}(v(g)b v(g)^{-1})\).
Integer scalar values are retained by the native \(\mathrm{down}\) ring equivalence.

Source: derived here.
-/
def normalizedIdealConjugationIntRep (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : Rep.{max uG uR} (ULift.{max uG uR} ℤ) (ULift.{uR} G) := by
  letI : DistribMulAction G I := originalIdealConjugationDistribMulAction I v
  letI : DistribMulAction (ULift.{uR} G) (ULift.{uG} I) := inferInstance
  letI : SMulCommClass (ULift.{uR} G) (ULift.{max uG uR} ℤ) (ULift.{uG} I) :=
    ⟨fun g z b => by
      apply ULift.ext
      change unitIdealConjugation I (v g.down) (z.down • b.down) =
        z.down • unitIdealConjugation I (v g.down) b.down
      exact (unitIdealConjugation I (v g.down)).map_zsmul z.down b.down⟩
  exact Rep.ofDistribMulAction (ULift.{max uG uR} ℤ) (ULift.{uR} G) (ULift.{uG} I)

/-- **The native common-height action retains the original ideal coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
For \(\hat g=\mathrm{up}(g)\), \(\hat b=\mathrm{up}(b)\), the native action satisfies
\[\mathrm{down}(\widehat A_v.\rho(\hat g)(\hat b))=v(g)bv(g)^{-1}.\]
This is the original ideal value, with no quotient or carrier replacement.

Source: derived here.
-/
theorem normalizedIdealConjugationIntRep_down (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (g : ULift.{uR} G) (b : ULift.{uG} I) :
    ((normalizedIdealConjugationIntRep I v).ρ g b).down =
      unitIdealConjugation I (v g.down) b.down := rfl

/-- **Original crossed coefficients are equivalent to the actual native one-cocycles.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
For the original crossed subgroup \(Z_v\), define
\[E_v:Z_v\simeq^+Z^1(\widehat G,\widehat I),\qquad
(E_va)(\hat g)=\mathrm{up}(a(\mathrm{down}(\hat g))).\]
The inverse reads \(f\) at \(\mathrm{up}(g)\) and takes \(\mathrm{down}\).
The native cocycle identity earns the original identity condition, and actual up/down
inverse laws prove the equivalence without an expected-isomorphism premise.

Source: derived here.
-/
def originalCrossedNativeCocyclesEquiv (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : originalCrossedIdealCoefficientAddSubgroup I v ≃+
      groupCohomology.cocycles₁ (normalizedIdealConjugationIntRep I v) where
  toFun a := ⟨fun g => ULift.up (a.val g.down), by
    apply (groupCohomology.mem_cocycles₁_iff _).mpr
    intro g h
    apply ULift.ext
    change a.val (g.down * h.down) =
      unitIdealConjugation I (v g.down) (a.val h.down) + a.val g.down
    simpa only [add_comm] using a.property.2 g.down h.down⟩
  invFun f := ⟨fun g => (f (ULift.up g)).down, by
    constructor
    · have h := congrArg (fun b : ULift.{uG} I => b.down)
        (groupCohomology.cocycles₁_map_one f)
      exact h
    · intro g h
      have hf := (groupCohomology.mem_cocycles₁_iff f).mp f.property
        (ULift.up g) (ULift.up h)
      have hd := congrArg (fun b : ULift.{uG} I => b.down) hf
      change (f (ULift.up (g * h))).down =
        unitIdealConjugation I (v g) (f (ULift.up h)).down + (f (ULift.up g)).down at hd
      simpa only [add_comm] using hd⟩
  left_inv a := by
    apply Subtype.ext
    funext g
    rfl
  right_inv f := by
    apply Subtype.ext
    funext g
    rfl
  map_add' a b := by
    apply Subtype.ext
    funext g
    rfl

/-- **The native cocycle comparison retains every original pointwise coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
Then
\[\mathrm{down}((E_va)(\hat g))=a(\mathrm{down}(\hat g)).\]
This is the actual original ideal coefficient, with both source universes retained.

Source: derived here.
-/
theorem originalCrossedNativeCocyclesEquiv_down (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v)
    (g : ULift.{uR} G) :
    (originalCrossedNativeCocyclesEquiv I v a g).down = a.val g.down := rfl

/-- **The inverse native cocycle comparison retains the original group input.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
Then
\[(E_v^{-1}f)(g)=\mathrm{down}(f(\mathrm{up}(g))).\]
The original group and ideal carriers are recovered through their actual native maps.

Source: derived here.
-/
theorem originalCrossedNativeCocyclesEquiv_symm_apply (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ)
    (f : groupCohomology.cocycles₁ (normalizedIdealConjugationIntRep I v)) (g : G) :
    ((originalCrossedNativeCocyclesEquiv I v).symm f).val g =
      (f (ULift.up g)).down := rfl

/-- **Original principal coefficients are exactly the native normalized coboundaries.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\).
Then
\[E_va\in B^1(\widehat G,\widehat I)\iff a\in\operatorname{range}(d_v).\]
The original principal coefficient \(b-v(g)bv(g)^{-1}\) is the native coboundary
of \(-\mathrm{up}(b)\). The reverse implication retains the original coefficient
\(-\mathrm{down}(c)\) of a native coboundary witness \(c\).

Source: derived here.
-/
theorem originalCrossedNativeCocyclesEquiv_boundary_iff (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (a : originalCrossedIdealCoefficientAddSubgroup I v) :
    (originalCrossedNativeCocyclesEquiv I v a :
        ULift.{uR} G → ULift.{uG} I) ∈
      groupCohomology.coboundaries₁ (normalizedIdealConjugationIntRep I v) ↔
      a ∈ (principalCrossedIdealCoefficientAddMap I v).range := by
  constructor
  · rintro ⟨c, hc⟩
    apply AddMonoidHom.mem_range.mpr
    refine ⟨-c.down, ?_⟩
    apply Subtype.ext
    funext g
    have hg := congrArg (fun f : ULift.{uR} G → ULift.{uG} I =>
      (f (ULift.up g)).down) hc
    change unitIdealConjugation I (v g) c.down - c.down = a.val g at hg
    change -c.down - unitIdealConjugation I (v g) (-c.down) = a.val g
    rw [map_neg]
    calc
      -c.down - -unitIdealConjugation I (v g) c.down =
          unitIdealConjugation I (v g) c.down - c.down := by abel
      _ = a.val g := hg
  · intro ha
    obtain ⟨b, rfl⟩ := AddMonoidHom.mem_range.mp ha
    refine ⟨-ULift.up b, ?_⟩
    funext g
    apply ULift.ext
    change unitIdealConjugation I (v g.down) (-b) - (-b) =
      b - unitIdealConjugation I (v g.down) b
    rw [map_neg]
    abel

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
