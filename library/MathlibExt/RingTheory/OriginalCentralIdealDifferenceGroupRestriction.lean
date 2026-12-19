/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCentralIdealDifferenceNativeLowDegree

/-!
# Actual group restriction retains original central-difference and gauge criteria

An original group map carries a chosen source element to the original central
witness. Actual operator equality retains injectivity and bijectivity.
Injectivity of the group map earns source centrality, so native low-degree
vanishing and original gauge criteria transfer through the actual group data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R]

/-- **An injective original group map detects the chosen central witness.**
Fix groups \(H,G\), an actual group homomorphism \(k:H\to G\), and \(t\in H,s\in G\)
with \(k(t)=s\). If \(k\) is injective and \(s\) is actually central in \(G\), then
\[th=ht\quad(h\in H).\]
The actual original group multiplication, not a centrality outcome, detects this condition.

Source: derived here.
-/
theorem originalCentralWitness_of_injective_groupMap (k : H →* G)
    (hk : Function.Injective k) (t : H) (s : G) (ht : k t = s)
    (hs : ∀ g : G, Commute s g) : ∀ h : H, Commute t h := by
  intro h
  change t * h = h * t
  apply hk
  rw [map_mul, map_mul, ht]
  exact (hs (k h)).eq

/-- **Original group restriction retains the actual chosen ideal-difference operator.**
Fix \(H,G,R,I,v\) with an arbitrary ring and two-sided ideal, and \(k:H\to G\).
If \(k(t)=s\), then for every original \(b\in I\),
\[L_t^{v\circ k}(b)=L_s^v(b).\]
Both sides are the same original unit-conjugation difference.

Source: derived here.
-/
theorem originalIdealDifferenceOperator_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (k : H →* G) (t : H) (s : G) (ht : k t = s) (b : I) :
    originalIdealDifferenceOperator I (v.comp k) t b =
      originalIdealDifferenceOperator I v s b := by
  change b - unitIdealConjugation I (v (k t)) b =
    b - unitIdealConjugation I (v s) b
  rw [ht]

/-- **Actual injective group restriction retains the original native H1 vanishing criterion.**
Fix \(H,G,R,I,v,k,t,s\) above, with injective \(k\), \(k(t)=s\), actual centrality
of \(s\), and bijective original \(L_s^v\). Source centrality and actual operator
equality then give
\[\forall x\in H^1(\widehat A_{v\circ k}),\quad x=0.\]
No source centrality or native vanishing conclusion is imposed as a premise.

Source: derived here.
-/
theorem originalNativeH1_groupRestriction_zero_of_difference_bijective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (k : H →* G)
    (hk : Function.Injective k) (t : H) (s : G) (ht : k t = s)
    (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H1 (normalizedIdealConjugationIntRep I (v.comp k)), x = 0 := by
  have hop : originalIdealDifferenceOperator I (v.comp k) t =
      originalIdealDifferenceOperator I v s := by
    apply AddMonoidHom.ext
    intro b
    exact originalIdealDifferenceOperator_groupRestriction I v k t s ht b
  apply originalNativeH1_zero_of_central_difference_bijective I (v.comp k) t
    (originalCentralWitness_of_injective_groupMap k hk t s ht hs)
  simpa only [hop] using hL

/-- **Original group restriction retains actual native H0 detection.**
Fix \(H,G,R,I,v,k,t,s\) above with \(k(t)=s\) and injective original \(L_s^v\).
Actual operator equality gives
\[\forall x\in H^0(\widehat A_{v\circ k}),\quad x=0.\]
This needs neither group-map injectivity nor a global no-invariants premise.

Source: derived here.
-/
theorem originalNativeH0_groupRestriction_zero_of_difference_injective
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) (k : H →* G)
    (t : H) (s : G) (ht : k t = s)
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    ∀ x : groupCohomology.H0 (normalizedIdealConjugationIntRep I (v.comp k)), x = 0 := by
  have hop : originalIdealDifferenceOperator I (v.comp k) t =
      originalIdealDifferenceOperator I v s := by
    apply AddMonoidHom.ext
    intro b
    exact originalIdealDifferenceOperator_groupRestriction I v k t s ht b
  apply originalNativeH0_zero_of_difference_injective I (v.comp k) t
  simpa only [hop] using hL

/-- **An actual injective ideal difference detects the original gauge coefficient.**
Fix \(G,R,I,v\) with square-zero ideal products, and \(s\in G\) with injective actual \(L_s\).
For original invisible kernel-unit gauges,
\[\Gamma_b(v)=\Gamma_c(v)\implies b=c.\]
The original recovered coefficients cancel to \(L_s(b)=L_s(c)\);
no global fixed-point or unique-gauge outcome is assumed.

Source: derived here.
-/
theorem originalKernelGauge_injective_of_difference_injective
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (s : G)
    (hL : Function.Injective (originalIdealDifferenceOperator I v s)) :
    Function.Injective (fun b : I => originalUnitGroupKernelGauge I hI b v) := by
  intro b c hbc
  have hb := actualUnitLiftIdealCoefficient_kernelGauge I hI b v v (fun _ => rfl) s
  have hc := actualUnitLiftIdealCoefficient_kernelGauge I hI c v v (fun _ => rfl) s
  rw [hbc] at hb
  apply hL
  exact add_left_cancel (hb.symm.trans hc)

/-- **Original injective group restriction gives an actual gauge for each quotient lift.**
Fix \(H,G,R,I,v,k,t,s\) above with square-zero ideal products, injective \(k\),
the actual central witness \(k(t)=s\), and bijective \(L_s^v\).
For an original quotient lift \(m\) of \(v\circ k\),
\[\exists b\in I,\qquad (1+b)(v\circ k)(h)(1+b)^{-1}=m(h)\quad(h\in H).\]
Native H1 vanishing is derived from actual source group and operator data.

Source: derived here.
-/
theorem originalGroupRestriction_lift_has_kernelGauge
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (v : G →* Rˣ) (k : H →* G) (hk : Function.Injective k)
    (t : H) (s : G) (ht : k t = s) (hs : ∀ g : G, Commute s g)
    (hL : Function.Bijective (originalIdealDifferenceOperator I v s))
    (m : H →* Rˣ)
    (hm : ∀ h : H, idealUnitReduction I (m h) = idealUnitReduction I (v.comp k h)) :
    ∃ b : I, originalUnitGroupKernelGauge I hI b (v.comp k) = m := by
  apply (originalUnitGroupKernelGauge_exists_iff_nativeH1_eq I hI (v.comp k) m
    (v.comp k) (fun _ => rfl) hm).mpr
  have hzero := originalNativeH1_groupRestriction_zero_of_difference_bijective
    I v k hk t s ht hs hL
  exact (hzero _).trans (hzero _).symm

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
