/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
public import MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A uniformizer generates when the inertia group is everything

Let `A₀ → B` be a finite injective local homomorphism of discrete valuation rings, and let a finite
group `G₀` act on `B` by `A₀`-algebra automorphisms with invariant ring `A₀`. If `G₀` is its own
inertia group (it acts trivially on the residue field of `B`) and the residue field extension is
separable, then the residue field extension is trivial, the extension is totally ramified, and
every uniformizer of `B` generates `B` as an `A₀`-algebra.

This is the step of Fontaine–Ouyang, *Theory of p-adic Galois Representations*, 2022 version
(preface dated May 24, 2022), §1.3.1, p. 22, proof of Proposition 1.62: "Replacing $G$ by $G_0$
reduces us to the case of a totally ramified extension. In this case $\pi_L$ is a generator of
$\mathcal O_L$ as an $\mathcal O_K$-algebra." There $K$ is a local field with perfect residue
field (§1.3, p. 21) and $L/K$ a finite Galois extension.

The ramification API in `MathlibExt.RingTheory.RamificationInertia.RamificationQuotients` and
`MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement` assumes this generator
property as a hypothesis `hgen : Algebra.adjoin A {ϖ} = ⊤`, for a ring `A` on which `G_0` acts
trivially; `Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero` derives it in
that form.

## Main results

* `IsLocalRing.finrank_residueField_eq_one_of_inertia_eq_top`: the residue field extension is
  trivial.
* `IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top`: every uniformizer
  generates `B` over `A₀`.
* `Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero`: the same for
  `G₀ = G_0`, the inertia group of a group `G` acting on `B`.
-/

@[expose] public section

open IsLocalRing

attribute [local instance] Ideal.Quotient.field

namespace IsLocalRing

/-- **The residue field extension is trivial when the inertia group is everything.** Let
$A_0 \to B$ be a finite local homomorphism of local rings, and let a finite group $G_0$ act on $B$
by $A_0$-algebra automorphisms with invariant ring $A_0$. If every element of $G_0$ acts trivially
on the residue field $k_B$ of $B$ and $k_B$ is separable over the residue field $k_{A_0}$ of
$A_0$, then $[k_B : k_{A_0}] = 1$.

No source cited here states this step. The proof: every automorphism of $k_B$ over $k_{A_0}$ is
induced by an element of $G_0$, hence is the identity; and $k_B / k_{A_0}$ is normal, hence
Galois, so its degree is its number of automorphisms. -/
theorem finrank_residueField_eq_one_of_inertia_eq_top {A₀ B : Type*} [CommRing A₀]
    [IsLocalRing A₀] [CommRing B] [IsLocalRing B] [Algebra A₀ B] [IsLocalHom (algebraMap A₀ B)]
    [Module.Finite A₀ B] (G₀ : Type*) [Group G₀] [Finite G₀] [MulSemiringAction G₀ B]
    [SMulCommClass G₀ A₀ B] [Algebra.IsInvariant A₀ B G₀]
    (hI : Ideal.inertia G₀ (maximalIdeal B) = ⊤)
    [Algebra.IsSeparable (ResidueField A₀) (ResidueField B)] :
    Module.finrank (ResidueField A₀) (ResidueField B) = 1 := by
  have htriv : ∀ σ : (B ⧸ maximalIdeal B) ≃ₐ[A₀ ⧸ maximalIdeal A₀] (B ⧸ maximalIdeal B),
      σ = 1 := by
    intro σ
    obtain ⟨g, rfl⟩ := residueAutHom_surjective (B := B) G₀ (maximalIdeal A₀) σ
    have hg : g ∈ (residueAutHom (B := B) G₀ (maximalIdeal A₀)).ker := by
      rw [ker_residueAutHom, Ideal.ramificationGroup_zero, hI]
      exact Subgroup.mem_top g
    exact hg
  have : Normal (A₀ ⧸ maximalIdeal A₀) (B ⧸ maximalIdeal B) :=
    Ideal.Quotient.normal G₀ (maximalIdeal A₀) (maximalIdeal B)
  have : Algebra.IsSeparable (A₀ ⧸ maximalIdeal A₀) (B ⧸ maximalIdeal B) :=
    ‹Algebra.IsSeparable (ResidueField A₀) (ResidueField B)›
  have : IsGalois (A₀ ⧸ maximalIdeal A₀) (B ⧸ maximalIdeal B) := ⟨⟩
  have hcard := IsGalois.card_aut_eq_finrank (A₀ ⧸ maximalIdeal A₀) (B ⧸ maximalIdeal B)
  have hone :
      Nat.card ((B ⧸ maximalIdeal B) ≃ₐ[A₀ ⧸ maximalIdeal A₀] (B ⧸ maximalIdeal B)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (htriv a).trans (htriv b).symm⟩, ⟨1⟩⟩
  change Module.finrank (A₀ ⧸ maximalIdeal A₀) (B ⧸ maximalIdeal B) = 1
  rw [← hcard, hone]

end IsLocalRing

namespace IsDiscreteValuationRing

/-- **A uniformizer generates when the inertia group is everything.** Let $A_0 \to B$ be a finite
injective local homomorphism of discrete valuation rings, and let a finite group $G_0$ act on $B$
by $A_0$-algebra automorphisms with invariant ring $A_0$. If every element of $G_0$ acts trivially
on the residue field $k_B$ of $B$, that is, $G_0$ is its own inertia group, and $k_B$ is separable
over the residue field of $A_0$, then every uniformizer $\varpi$ of $B$ satisfies
$B = A_0[\varpi]$.

Source: Fontaine–Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated
May 24, 2022), §1.3.1, p. 22, proof of Proposition 1.62: "Replacing $G$ by $G_0$ reduces us to
the case of a totally ramified extension. In this case $\pi_L$ is a generator of $\mathcal O_L$ as
an $\mathcal O_K$-algebra." There $K$ is a local field with perfect residue field and $L/K$ is
finite Galois.

The proof route here: the residue field extension is trivial
(`IsLocalRing.finrank_residueField_eq_one_of_inertia_eq_top`), so the ramification index equals
the degree of the fraction field extension, and
`IsDiscreteValuationRing.eisenstein_adjoin_of_ramificationIdx_eq_finrank` applies. No source
cited here states this step. -/
theorem adjoin_uniformizer_eq_top_of_inertia_eq_top {A₀ B : Type*} [CommRing A₀] [IsDomain A₀]
    [IsDiscreteValuationRing A₀] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A₀ B] [IsLocalHom (algebraMap A₀ B)] [Module.Finite A₀ B] [FaithfulSMul A₀ B]
    (G₀ : Type*) [Group G₀] [Finite G₀] [MulSemiringAction G₀ B] [SMulCommClass G₀ A₀ B]
    [Algebra.IsInvariant A₀ B G₀] (hI : Ideal.inertia G₀ (maximalIdeal B) = ⊤)
    [Algebra.IsSeparable (ResidueField A₀) (ResidueField B)] {ϖ : B} (hϖ : Irreducible ϖ) :
    Algebra.adjoin A₀ {ϖ} = ⊤ := by
  have hf := IsLocalRing.finrank_residueField_eq_one_of_inertia_eq_top (A₀ := A₀) G₀ hI
  let : Algebra (FractionRing A₀) (FractionRing B) :=
    FractionRing.liftAlgebra A₀ (FractionRing B)
  have : IsScalarTower A₀ (FractionRing A₀) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A₀ (FractionRing B)
  have he := finrank_eq_ramificationIdx_mul_finrank_residueField
    (A := A₀) (B := B) (K := FractionRing A₀) (L := FractionRing B)
  rw [hf, mul_one] at he
  exact (eisenstein_adjoin_of_ramificationIdx_eq_finrank
    (K := FractionRing A₀) (L := FractionRing B) ϖ hϖ he.symm).1

end IsDiscreteValuationRing

namespace Ideal

/-- **The generator hypothesis for the inertia group.** Let $B$ be a discrete valuation ring with
an action of a finite group $G$ by ring automorphisms, let $G_0$ be its inertia group (the
ramification group of index $0$), and let $A_0 \to B$ be a finite injective local homomorphism
from a discrete valuation ring such that $G_0$ acts by $A_0$-algebra automorphisms with invariant
ring $A_0$. If the residue field of $B$ is separable over that of $A_0$, then every uniformizer
$\varpi$ of $B$ satisfies $B = A_0[\varpi]$.

This is `IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top` for $G_0$, which is
its own inertia group. -/
theorem adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero {B : Type*} [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G B] {A₀ : Type*} [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀]
    [Algebra A₀ B] [IsLocalHom (algebraMap A₀ B)] [Module.Finite A₀ B] [FaithfulSMul A₀ B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A₀ B]
    [Algebra.IsInvariant A₀ B (ramificationGroup G (maximalIdeal B) 0)]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A₀) (IsLocalRing.ResidueField B)] {ϖ : B}
    (hϖ : Irreducible ϖ) :
    Algebra.adjoin A₀ {ϖ} = ⊤ := by
  refine IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top
    (ramificationGroup G (maximalIdeal B) 0) ?_ hϖ
  rw [eq_top_iff]
  rintro σ -
  have hσ : (σ : G) ∈ inertia G (maximalIdeal B) :=
    ramificationGroup_zero G (maximalIdeal B) ▸ σ.2
  exact mem_inertia.mpr fun x => mem_inertia.mp hσ x

end Ideal
