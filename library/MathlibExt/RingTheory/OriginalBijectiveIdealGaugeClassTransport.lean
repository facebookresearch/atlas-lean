/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedQuotientUnitGaugeClassAction

/-!
# Actual bijective ideal coefficients earn faithful original gauge-class transport

Actual injectivity and surjectivity of the original ideal coefficient map earn
bijectivity on crossed coefficients and their native quotient by principal maps.
No desired gauge-class bijection or original unit-lift reconstruction law is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {G : Type uG} [Group G] {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual injective ideal coefficients detect the entire original crossed coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
The proof detects each original ideal coefficient and needs no injectivity premise on all of \(R\).

Source: derived here.
-/
theorem crossedIdealCoefficientRingAddMap_injective (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Injective (idealCoefficientAddMap I J f h)) :
    Function.Injective (crossedIdealCoefficientRingAddMap I J f h v) := by
  intro a b hab
  apply Subtype.ext
  funext x
  apply hf
  exact congrArg
    (fun z : originalCrossedIdealCoefficientAddSubgroup J (mappedUnitGroupBase f v) => z.val x) hab

/-- **An actual bijective ideal map lifts every original target crossed coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
Actual injectivity earns the original identity and crossed laws from the target laws.

Source: derived here.
-/
theorem crossedIdealCoefficientRingAddMap_surjective (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Injective (idealCoefficientAddMap I J f h))
    (hs : Function.Surjective (idealCoefficientAddMap I J f h)) :
    Function.Surjective (crossedIdealCoefficientRingAddMap I J f h v) := by
  classical
  intro a
  let b (x : G) : I := Classical.choose (hs (a.val x))
  have hb (x : G) : idealCoefficientAddMap I J f h (b x) = a.val x :=
    Classical.choose_spec (hs (a.val x))
  have h1 : b 1 = 0 := by
    apply hf
    rw [hb 1, a.property.1, map_zero]
  have hmul : ∀ x y : G, b (x * y) = b x + unitIdealConjugation I (v x) (b y) := by
    intro x y
    apply hf
    rw [map_add, unitIdealConjugation_coefficient_naturality, hb (x * y), hb x, hb y]
    exact a.property.2 x y
  refine ⟨⟨b, h1, hmul⟩, ?_⟩
  apply Subtype.ext
  funext x
  exact hb x

/-- **Actual bijective ideal coefficients faithfully transport original gauge classes.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
Then the native quotient map
\[\overline A_f:Z_v/\operatorname{range}d_v\to
Z_{v_f}/\operatorname{range}d_{v_f}\]
is injective. A principal target difference lifts through the actual ideal map;
injectivity on original crossed coefficients recovers the source principal difference.

Source: derived here.
-/
theorem originalCrossedGaugeClassRingMap_injective (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Injective (idealCoefficientAddMap I J f h))
    (hs : Function.Surjective (idealCoefficientAddMap I J f h)) :
    Function.Injective (originalCrossedGaugeClassRingMap I J f h v) := by
  apply (QuotientAddGroup.map_injective_iff
    (principalCrossedIdealCoefficientAddMap I v).range
    (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range
    (crossedIdealCoefficientRingAddMap I J f h v)
    (principalCrossedIdealRange_ringMap I J f h v)).mpr
  intro a ha
  obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.mp ha
  obtain ⟨b, hb⟩ := hs c
  have hd : crossedIdealCoefficientRingAddMap I J f h v
      (principalCrossedIdealCoefficientAddMap I v b) =
      crossedIdealCoefficientRingAddMap I J f h v a := by
    calc
      _ = principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)
          (idealCoefficientAddMap I J f h b) :=
        congrArg (fun k => k b)
          (principalCrossedIdealCoefficientAddMap_ring_naturality I J f h v)
      _ = principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v) c := by rw [hb]
      _ = _ := hc
  exact AddMonoidHom.mem_range.mpr
    ⟨b, crossedIdealCoefficientRingAddMap_injective I J f h v hf hd⟩

/-- **Actual bijective ideal coefficients cover every original target gauge class.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
The original quotient map \(\overline A_f\) is surjective because every
original target crossed coefficient lifts through the actual original ideal map.
No surjectivity conclusion is assumed for the target quotient.

Source: derived here.
-/
theorem originalCrossedGaugeClassRingMap_surjective (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Injective (idealCoefficientAddMap I J f h))
    (hs : Function.Surjective (idealCoefficientAddMap I J f h)) :
    Function.Surjective (originalCrossedGaugeClassRingMap I J f h v) := by
  apply QuotientAddGroup.map_surjective_of_surjective
    (principalCrossedIdealCoefficientAddMap I v).range
    (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range
    (crossedIdealCoefficientRingAddMap I J f h v)
  intro q
  refine QuotientAddGroup.induction_on q ?_
  intro a
  obtain ⟨b, hb⟩ := crossedIdealCoefficientRingAddMap_surjective I J f h v hf hs a
  refine ⟨b, ?_⟩
  change originalCrossedIdealGaugeClassMap J (mappedUnitGroupBase f v)
      (crossedIdealCoefficientRingAddMap I J f h v b) =
    originalCrossedIdealGaugeClassMap J (mappedUnitGroupBase f v) a
  rw [hb]

/-- **The original ideal-map bijection earns an actual native additive gauge-class equivalence.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
The proved injectivity and surjectivity give
\[Z_v/\operatorname{range}d_v\simeq^+
Z_{v_f}/\operatorname{range}d_{v_f}.\]
Its forward map is the original native quotient map \(\overline A_f\),
not an independently supplied equivalence or intended-outcome factory.

Source: derived here.
-/
def originalCrossedGaugeClassRingEquiv (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h)) :
    originalCrossedIdealCoefficientAddSubgroup I v ⧸
        (principalCrossedIdealCoefficientAddMap I v).range ≃+
      originalCrossedIdealCoefficientAddSubgroup J (mappedUnitGroupBase f v) ⧸
        (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).range :=
  AddEquiv.ofBijective (originalCrossedGaugeClassRingMap I J f h v)
    ⟨originalCrossedGaugeClassRingMap_injective I J f h v hf.1 hf.2,
      originalCrossedGaugeClassRingMap_surjective I J f h v hf.1 hf.2⟩

/-- **Actual bijective ideal transport reflects gauge equivalence of original unit lifts.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Let
\(S\) be an arbitrary ring, \(J\subseteq S\) an actual two-sided ideal, and \(f:R\to S\) a ring
map with \(I\subseteq f^{-1}(J)\). Write \(v:G\to R^\times\) for the original unit representation.
Assume every pair of elements of \(I\) has zero product. Assume the same pairwise-zero product
condition in \(J\).
For original quotient lifts \(m,n\),
\[[\mathrm{Units}(f)\circ n]_{v_f}=[\mathrm{Units}(f)\circ m]_{v_f}
\iff[n]_v=[m]_v.\]
Thus original kernel-unit gauge equivalence is detected after actual ideal coefficient transport.

Source: derived here.
-/
theorem originalUnitLiftGaugeClass_ring_detects_equality
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hJ : ∀ a : S, a ∈ J → ∀ b : S, b ∈ J → a * b = 0)
    (hf : Function.Bijective (idealCoefficientAddMap I J f h))
    (m n v : G →* Rˣ)
    (hm : ∀ x : G, idealUnitReduction I (m x) = idealUnitReduction I (v x))
    (hn : ∀ x : G, idealUnitReduction I (n x) = idealUnitReduction I (v x)) :
    originalUnitLiftGaugeClass J hJ (mappedUnitGroupBase f n) (mappedUnitGroupBase f v)
        (mappedUnitGroupLift_reduction I J f h n v hn) =
      originalUnitLiftGaugeClass J hJ (mappedUnitGroupBase f m) (mappedUnitGroupBase f v)
        (mappedUnitGroupLift_reduction I J f h m v hm) ↔
      originalUnitLiftGaugeClass I hI n v hn = originalUnitLiftGaugeClass I hI m v hm := by
  rw [← originalUnitLiftGaugeClass_ring_naturality I J f h hI hJ n v hn,
    ← originalUnitLiftGaugeClass_ring_naturality I J f h hI hJ m v hm]
  exact (originalCrossedGaugeClassRingMap_injective I J f h v hf.1 hf.2).eq_iff

end MathlibExt.UnitGroupLiftReconstruction
