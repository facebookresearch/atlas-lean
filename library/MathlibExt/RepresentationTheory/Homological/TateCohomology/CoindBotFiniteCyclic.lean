/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Tate cohomology of coinduced representations of finite cyclic groups

Let `R` be a commutative ring, `G` a finite cyclic group and `B` a representation of the trivial
subgroup `⊥` of `G`, that is, an `R`-module. The representation
`Rep.coind (⊥ : Subgroup G).subtype B` coinduced from `B` is the `R`-module of functions `G → B`,
on which `h : G` acts by `(h • f) x = f (x * h)`. This file shows that all its Tate cohomology
groups vanish (`TateCohomology.isZero_tateCohomology_coind_bot`).

For a generator `g` of `G`, the Tate cohomology of a representation `M` of `G` is, in every
degree, the homology of `M --N--> M --(ρ(g) - 1)--> M` or of `M --(ρ(g) - 1)--> M --N--> M`,
with `N` the norm map: Mathlib's `Rep.FiniteCyclicGroup` isomorphisms give this away from
degrees `0` and `-1`, and the Tate complex gives it in those two degrees. So the Tate cohomology
of `M` vanishes as soon as `range N = ker (ρ(g) - 1)` and `range (ρ(g) - 1) = ker N`. For the
coinduced representation these two equalities say that the group cohomology in degrees `2` and `1`
is zero, which holds by Shapiro's lemma because the trivial subgroup has no higher cohomology.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace TateCohomology

section CommGroup

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

/-- The norm map of `A`, followed by the degree-zero cochain differential. -/
private noncomputable abbrev zeroSC (A : Rep R G) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk A.norm.asHom.toModuleCatHom
    (groupCohomology.d₀₁ A) (Rep.norm_comp_d_eq_zero A)

/-- The degree-one chain differential of `A`, followed by the norm map. -/
private noncomputable abbrev negOneSC (A : Rep R G) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (groupHomology.d₁₀ A)
    A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)

/-- The short complex of the Tate complex at degree `0`, identified with `zeroSC A`. -/
private noncomputable def zeroNormIso (A : Rep R G) :
    (tateComplex A).sc' (-1) 0 1 ≅ zeroSC A :=
  ShortComplex.isoMk (groupHomology.chainsIso₀ A)
    (groupCohomology.cochainsIso₀ A) (groupCohomology.cochainsIso₁ A)
    (by
      change (groupHomology.chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom =
        A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
      rw [Rep.tateNorm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (groupCohomology.comp_d₀₁_eq A)

/-- The short complex of the Tate complex at degree `-1`, identified with `negOneSC A`. -/
private noncomputable def negOneNormIso (A : Rep R G) :
    (tateComplex A).sc' (-2) (-1) 0 ≅ negOneSC A :=
  ShortComplex.isoMk (groupHomology.chainsIso₁ A)
    (groupHomology.chainsIso₀ A) (groupCohomology.cochainsIso₀ A)
    (groupHomology.comp_d₁₀_eq A)
    (by
      change (groupHomology.chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom =
        A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
      rw [Rep.tateNorm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- For a generator `g` of `G`, the Tate cohomology of `M` vanishes in every degree when
`range N = ker (ρ(g) - 1)` and `range (ρ(g) - 1) = ker N`. -/
private theorem isZero_of_range_eq_ker (M : Rep R G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (h₁ : LinearMap.range M.norm.asHom.hom.toLinearMap =
      LinearMap.ker (Rep.applyAsHom M g - 𝟙 M).hom.toLinearMap)
    (h₂ : LinearMap.range (Rep.applyAsHom M g - 𝟙 M).hom.toLinearMap =
      LinearMap.ker M.norm.asHom.hom.toLinearMap)
    (n : ℤ) : IsZero (tateCohomology M n) := by
  classical
  have key : ∀ S : ShortComplex (ModuleCat R),
      LinearMap.range S.f.hom = LinearMap.ker S.g.hom → IsZero S.homology := fun S h ↦
    S.exact_iff_isZero_homology.1 ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).2 h)
  have hE : IsZero (Rep.FiniteCyclicGroup.normHomCompSub M g).homology := key _ h₁
  have hO : IsZero (Rep.FiniteCyclicGroup.subCompNormHom M g).homology := key _ h₂
  have h0 : IsZero (tateCohomology M 0) := by
    refine IsZero.of_iso ?_ (((tateComplex M).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).trans
      (ShortComplex.homologyMapIso (zeroNormIso M)))
    refine key _ ?_
    change LinearMap.range M.norm.asHom.hom.toLinearMap =
      LinearMap.ker (groupCohomology.d₀₁ M).hom
    rw [h₁, groupCohomology.d₀₁_ker_eq_invariants]
    ext x
    simpa [Rep.sub_hom, sub_eq_zero] using
      (Representation.mem_invariants_iff_of_forall_mem_zpowers M.ρ g hg x).symm
  have hm1 : IsZero (tateCohomology M (-1)) := by
    refine IsZero.of_iso ?_
      (((tateComplex M).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).trans
        (ShortComplex.homologyMapIso (negOneNormIso M)))
    refine key _ ?_
    change LinearMap.range (groupHomology.d₁₀ M).hom =
      LinearMap.ker M.norm.asHom.hom.toLinearMap
    rw [← h₂, groupHomology.range_d₁₀_eq_coinvariantsKer,
      Representation.FiniteCyclicGroup.coinvariantsKer_eq_range M.ρ g hg]
    ext x
    simp [Rep.sub_hom]
  obtain ⟨i, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases i with _ | j
    · exact h0
    · have : NeZero (j + 1) := ⟨by omega⟩
      refine IsZero.of_iso ?_ ((isoGroupCohomology (R := R) (G := G) (j + 1)).app M)
      rcases Nat.even_or_odd (j + 1) with he | ho
      · exact hE.of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoEven M g hg (j + 1) he)
      · exact hO.of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd M g hg (j + 1) ho)
  · rcases i with _ | _ | j
    · simpa using h0
    · simpa using hm1
    · have : NeZero (j + 1) := ⟨by omega⟩
      refine IsZero.of_iso ?_ ((isoGroupHomology (R := R) (G := G) (-((j + 2 : ℕ) : ℤ)) (j + 1)
        (by push_cast; ring)).app M)
      rcases Nat.even_or_odd (j + 1) with he | ho
      · exact hO.of_iso (Rep.FiniteCyclicGroup.groupHomologyIsoEven M g hg (j + 1) he)
      · exact hE.of_iso (Rep.FiniteCyclicGroup.groupHomologyIsoOdd M g hg (j + 1) ho)

end CommGroup

/-- **Tate cohomology of a representation coinduced from the trivial subgroup of a finite
cyclic group vanishes.** Let $R$ be a commutative ring, $G$ a finite cyclic group and $B$ a
representation over $R$ of the trivial subgroup of $G$, that is, an $R$-module. Let
$\operatorname{Ind}^G(B)$ be the representation of $G$ coinduced from $B$: the $R$-module of all
functions $f \colon G \to B$, on which $h \in G$ acts by $(h f)(x) = f(xh)$. Then the Tate
cohomology group $\hat H^n(G, \operatorname{Ind}^G(B))$ is zero for every integer $n$.

For a general finite group $G$ this also follows from Shapiro's lemma (Mathlib's for
$|n|$ large, together with the Tate isomorphisms in low degrees); the cyclic case is proved here
directly.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §1, the definition of
$\operatorname{Ind}^G(M_0)$ as the maps $G \to M_0$ before Remark 1.3, and §3, Proposition 3.1
(the Tate cohomology of an induced $G$-module vanishes in every degree, for a finite group $G$
and $R = \mathbb{Z}$). The case of a general commutative ring $R$, and the proof through the
norm map and a generator of $G$, are derived here. -/
theorem isZero_tateCohomology_coind_bot {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [IsCyclic G] (B : Rep.{u} R (⊥ : Subgroup G)) (n : ℤ) :
    IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) n) := by
  let _ : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let M := Rep.coind (⊥ : Subgroup G).subtype B
  have van (i : ℕ) : IsZero (groupCohomology M (i + 1)) :=
    (isZero_groupCohomology_succ_of_subsingleton B i).of_iso (groupCohomology.coindIso B (i + 1))
  have eqn (S : ShortComplex (ModuleCat R)) (h : IsZero S.homology) :=
    (S.exact_iff_isZero_homology.2 h).moduleCat_range_eq_ker
  exact isZero_of_range_eq_ker M g hg
    (eqn _ ((van 1).of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoEven M g hg 2 even_two).symm))
    (eqn _ ((van 0).of_iso (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd M g hg 1 odd_one).symm)) n

end TateCohomology
