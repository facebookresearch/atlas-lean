/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicZeroDifferentialsCohomology

/-!
# Original trivial actions and cardinal annihilation earn zero cyclic differentials

The original representation action is retained pointwise. Triviality makes the
generator morphism the identity, and actual cardinal annihilation makes the
native norm zero. Existing cyclic cohomology charts then recover the original
coefficient module in every positive degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **Original trivial action earns the actual identity generator morphism.**
Fix a commutative coefficient ring \(k\), a finite commutative group \(G\),
an original representation \(A\), and \(g\in G\). Suppose its actual action
satisfies \(\rho_A(t)b=b\) for every original \(t\in G\) and \(b\in A\).
Then the original native morphism is
\[\operatorname{applyAsHom}_A(g)=1_A.\]
The proof compares the original representation maps on their actual values.

Source: derived here.
-/
theorem originalGeneratorHom_eq_id_of_trivial_action (A : Rep k G) (g : G)
    (hρ : ∀ t : G, ∀ b : A.V, A.ρ t b = b) : Rep.applyAsHom A g = 𝟙 A := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  change A.ρ g b = b
  exact hρ g b

/-- **Original trivial action and cardinal annihilation earn the actual zero norm.**
Fix \(k,G,A\) above, with actual trivial action \(\rho_A(t)b=b\).
Assume the original additive coefficient module is killed by the actual
cardinality: \(|G|\,b=0\) for every \(b\in A\). The native norm is therefore
\[N_A(b)=\sum_{t\in G}\rho_A(t)b=|G|\,b=0.\]
No zero norm or cohomology conclusion is assumed as a premise.

Source: derived here.
-/
theorem originalNorm_eq_zero_of_trivial_cardinal_action (A : Rep k G)
    (hρ : ∀ t : G, ∀ b : A.V, A.ρ t b = b)
    (hcard : ∀ b : A.V, (Fintype.card G) • b = 0) : A.norm.asHom = 0 := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  change (∑ t : G, A.ρ t b) = 0
  calc
    (∑ t : G, A.ρ t b) = ∑ _t : G, b := Finset.sum_congr rfl (fun t _ => hρ t b)
    _ = (Fintype.card G) • b := by simp only [Finset.sum_const, Finset.card_univ]
    _ = 0 := hcard b

/-- **Original arithmetic action data recovers all positive cyclic cohomology classes.**
Fix \(k,G,A,g\) above, with \(g\) generating \(G\), actual trivial action,
and cardinal annihilation \(|G|\,A=0\). For every original positive degree \(n\),
the existing native cyclic cohomology charts give
\[H^n(G,A)\simeq A.\]
Both native differentials vanish by the original action and arithmetic; no
isomorphism, exactness or flatness outcome is imposed as a premise.

Source: derived here.
-/
def originalPositiveCohomologyIso_of_trivial_cardinal_action (A : Rep k G) (g : G)
    (hg : ∀ t : G, t ∈ Subgroup.zpowers g)
    (hρ : ∀ t : G, ∀ b : A.V, A.ρ t b = b)
    (hcard : ∀ b : A.V, (Fintype.card G) • b = 0)
    (n : ℕ) (hn : 0 < n) : groupCohomology A n ≅ ModuleCat.of k A.V :=
  originalPositiveCoefficientCohomologyIso A g hg
    (originalGeneratorHom_eq_id_of_trivial_action A g hρ)
    (originalNorm_eq_zero_of_trivial_cardinal_action A hρ hcard) n hn

/-- **Original arithmetic action data detects every positive cyclic zero object.**
For \(k,G,A,g,h_G,h_\rho,h_{\mathrm{card}},n>0\) above,
\[H^n(G,A)\text{ is zero}\ \Longleftrightarrow\ A\text{ is zero}.\]
An actual nonzero coefficient module killed by \(|G|\) thus has nonzero native
cohomology in every positive degree under its original trivial action.

Source: derived here.
-/
theorem originalPositiveCohomology_isZero_iff_of_trivial_cardinal_action
    (A : Rep k G) (g : G) (hg : ∀ t : G, t ∈ Subgroup.zpowers g)
    (hρ : ∀ t : G, ∀ b : A.V, A.ρ t b = b)
    (hcard : ∀ b : A.V, (Fintype.card G) • b = 0) (n : ℕ) (hn : 0 < n) :
    IsZero (groupCohomology A n) ↔ IsZero (ModuleCat.of k A.V) :=
  (originalPositiveCohomologyIso_of_trivial_cardinal_action A g hg hρ hcard n hn).isZero_iff

end MathlibExt.OriginalFiniteCyclicCoefficients
