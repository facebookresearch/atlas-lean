/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import MathlibExt.GroupTheory.KrophollerGroup.Internal.Coefficients
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.ThreeStepDimensionShift

/-!
# Rational cohomological dimension of the Kropholler group

Let `G` be the Kropholler group, defined by generators `x, y, t` and relators in `KrophollerGroup`.
Its cohomological dimension over `ℚ` is `4`: the trivial `ℚG`-module has projective dimension at
most `4`, and the fourth cohomology group with coefficients in the module `coeffRep` is nonzero.

## Main results

* `trivial_hasProjectiveDimensionLT`: the trivial `ℚG`-module has projective dimension at most `4`.
* `ext_four_nontrivial`: `Ext⁴(ℚ, coeffRep)` is nonzero.
* `rationalCohomologicalDimensionEqFour_holds`: the resulting statement in terms of group
  cohomology.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 12.41 (P. H. Kropholler). UnsolvedMath
record UM-00700860 (`KOU-12.41`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.KrophollerGroup

open CategoryTheory CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
open scoped MonoidAlgebra

/-! ### Projective dimension of the trivial module -/

private lemma siteRep_hasProjectiveDimensionLT : HasProjectiveDimensionLT siteRep 2 := by
  obtain ⟨A, hA, hfin, hle, hmem⟩ := exists_finite_filtration
  have hinv : ∀ n, IsUnit (Nat.card (A n) : ℚ) := fun n => by
    have := hfin n
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.card_pos.ne')
  exact Rep.ofMulAction_hasProjectiveDimensionLT_two hA origin
    (fun n g hg => torsionGroup_smul (hle n hg) origin) exists_smul_origin hmem hfin hinv

private lemma siteRep₃_hasProjectiveDimensionLT : HasProjectiveDimensionLT siteRep₃ 2 :=
  Rep.prod_hasProjectiveDimensionLT _ _ 2 siteRep_hasProjectiveDimensionLT
    (Rep.prod_hasProjectiveDimensionLT _ _ 2 siteRep_hasProjectiveDimensionLT
      siteRep_hasProjectiveDimensionLT)

/- The trivial module has projective dimension at most `4`. -/
private theorem trivial_hasProjectiveDimensionLT :
    HasProjectiveDimensionLT (Rep.trivial ℚ KrophollerGroup ℚ) 5 :=
  Abelian.hasProjectiveDimensionLT_of_exact₃ diff₃ diff₂ diff₁ augmentation diff₃_comp_diff₂
    diff₂_comp_diff₁ diff₁_comp_augmentation diff₃_diff₂_exact diff₂_diff₁_exact
    diff₁_augmentation_exact 1 siteRep_hasProjectiveDimensionLT siteRep₃_hasProjectiveDimensionLT
    siteRep₃_hasProjectiveDimensionLT siteRep_hasProjectiveDimensionLT

/-! ### A nonzero class in degree four -/

private lemma germRep_ρ_mkQ (g : KrophollerGroup) (f : oddFun) :
    germRep.ρ g (finOdd.mkQ f) = finOdd.mkQ (oddRep.ρ g f) := rfl

private lemma almostInvariant_iff (f : oddFun) :
    AlmostInvariant f ↔ ∀ a ∈ torsionGroup, germRep.ρ a (finOdd.mkQ f) = finOdd.mkQ f := by
  refine forall₂_congr fun a _ => ?_
  rw [germRep_ρ_mkQ, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).symm

/- An element moving the base site to a given site. -/
private def transport (q : Site) : KrophollerGroup := (exists_smul_origin q).choose

private lemma transport_smul (q : Site) : transport q • origin = q :=
  (exists_smul_origin q).choose_spec

private lemma germRep_ρ_eq {g h : KrophollerGroup} (hgh : g • origin = h • origin) :
    germRep.ρ g (finOdd.mkQ baseVector) = germRep.ρ h (finOdd.mkQ baseVector) := by
  have h1 : h⁻¹ * g ∈ torsionGroup :=
    mem_torsionGroup_of_smul_origin (by rw [mul_smul, hgh, inv_smul_smul])
  have h2 := (almostInvariant_iff _).1 baseVector_almostInvariant _ h1
  have h3 : germRep.ρ g = germRep.ρ h ∘ₗ germRep.ρ (h⁻¹ * g) := by
    rw [← Rep.ρ_mul, mul_inv_cancel_left]
  rw [h3, LinearMap.comp_apply, h2]

/- The morphism from the permutation module of the sites sending the base site to the class of
the distinguished function. -/
private def classMap : siteRep ⟶ germRep :=
  Rep.ofMulActionHom germRep (fun q => germRep.ρ (transport q) (finOdd.mkQ baseVector)) fun g q =>
    (germRep_ρ_eq (by rw [transport_smul, mul_smul, transport_smul])).trans
      (LinearMap.congr_fun (Rep.ρ_mul (A := germRep) g (transport q)) _)

private lemma classMap_origin :
    classMap.hom (MonoidAlgebra.single origin 1) = finOdd.mkQ baseVector := by
  refine (Rep.ofMulActionHom_single germRep _ _ origin (1 : ℚ)).trans ((one_smul ℚ _).trans ?_)
  rw [germRep_ρ_eq (h := 1) (by rw [transport_smul, one_smul]), map_one]
  rfl

private lemma siteRep_ρ_single (g : KrophollerGroup) (q : Site) :
    siteRep.ρ g (MonoidAlgebra.single q (1 : ℚ)) = MonoidAlgebra.single (g • q) 1 :=
  Representation.ofMulAction_single g q 1

local notation "δ₀" => (MonoidAlgebra.single origin 1 : ℚ[Site])

/- The third differential at the base site, in terms of the action of the generators. -/
private lemma linear₃_origin : linear₃ δ₀ =
    -((δ₀, 0, 0) : Triple) - siteRep₃.ρ genT⁻¹ (siteRep₃.ρ genY (δ₀, 0, 0)) +
      ((0, δ₀, 0) - siteRep₃.ρ genY (0, δ₀, 0)) + (siteRep₃.ρ genX (0, 0, δ₀) - (0, 0, δ₀)) := by
  have h₁ : ry (rt δ₀) = siteRep.ρ genT⁻¹ (siteRep.ρ genY δ₀) := by
    rw [siteRep_ρ_single, siteRep_ρ_single, MonoidAlgebra.mapDomainLinearMap_single,
      MonoidAlgebra.mapDomainLinearMap_single]
    congr 1
  have h₂ : ry δ₀ = siteRep.ρ genY δ₀ := by
    rw [siteRep_ρ_single, MonoidAlgebra.mapDomainLinearMap_single]
    congr 1
  have h₃ : rx δ₀ = siteRep.ρ genX δ₀ := by
    rw [siteRep_ρ_single, MonoidAlgebra.mapDomainLinearMap_single]
    congr 1
  have h₀ : ∀ g : KrophollerGroup, siteRep.ρ g 0 = 0 := fun g => map_zero _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change -δ₀ - ry (rt δ₀) = -δ₀ - siteRep.ρ genT⁻¹ (siteRep.ρ genY δ₀) +
      (0 - siteRep.ρ genY 0) + (siteRep.ρ genX 0 - 0)
    rw [h₁, h₀, h₀]
    simp only [sub_zero, add_zero]
  · change δ₀ - ry δ₀ = -0 - siteRep.ρ genT⁻¹ (siteRep.ρ genY 0) +
      (δ₀ - siteRep.ρ genY δ₀) + (siteRep.ρ genX 0 - 0)
    rw [h₂, h₀, h₀, h₀]
    simp only [neg_zero, sub_zero, add_zero, zero_add]
  · change rx δ₀ - δ₀ = -0 - siteRep.ρ genT⁻¹ (siteRep.ρ genY 0) +
      (0 - siteRep.ρ genY 0) + (siteRep.ρ genX δ₀ - δ₀)
    rw [h₃, h₀, h₀]
    simp only [neg_zero, sub_zero, zero_add]

/- The value of a morphism to the germs at a vector fixed by the stabiliser of the base site is
represented by an almost invariant function. -/
private lemma exists_almostInvariant {W : Rep ℚ KrophollerGroup} (g : W ⟶ germRep) (v : W)
    (hv : ∀ a ∈ torsionGroup, W.ρ a v = v) :
    ∃ n : oddFun, AlmostInvariant n ∧ finOdd.mkQ n = g.hom v := by
  obtain ⟨n, hn⟩ := finOdd.mkQ_surjective (g.hom v)
  refine ⟨n, (almostInvariant_iff n).2 fun a ha => ?_, hn⟩
  rw [hn, ← Rep.hom_comm_apply, hv a ha]

/- `Ext⁴` of the trivial module with coefficients in the odd functions of finite support does not
vanish. -/
private theorem ext_four_nontrivial :
    ¬Subsingleton (Abelian.Ext (Rep.trivial ℚ KrophollerGroup ℚ) coeffRep 4) := by
  intro hX
  have hI : Subsingleton (Abelian.Ext siteRep₃ oddRep 1) :=
    Rep.ext_prod_subsingleton _ _ _ 1 subsingleton_ext_one_siteRep
      (Rep.ext_prod_subsingleton _ _ _ 1 subsingleton_ext_one_siteRep subsingleton_ext_one_siteRep)
  obtain ⟨g, h, hgh⟩ := Abelian.exists_eq_comp_add_comp_of_ext_four diff₃ diff₂ diff₁ augmentation
    diff₃_comp_diff₂ diff₂_comp_diff₁ diff₁_comp_augmentation diff₃_diff₂_exact diff₂_diff₁_exact
    diff₁_augmentation_exact coeffComplex_shortExact siteRep₃_hasProjectiveDimensionLT
    siteRep_hasProjectiveDimensionLT hX hI classMap
  have hδ : ∀ a ∈ torsionGroup, siteRep.ρ a δ₀ = δ₀ := fun a ha => by
    rw [siteRep_ρ_single, torsionGroup_smul ha]
  -- the part factoring through all odd functions vanishes
  have h0 : h.hom δ₀ = 0 := by
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨a, ha, hap⟩ := exists_smul_eq_flip p
    refine eq_zero_of_flip (a := a) ?_ hap
    rw [← oddRep_apply, ← Rep.hom_comm_apply, hδ a ha]
  obtain ⟨n₁, k₁, e₁⟩ := exists_almostInvariant g ((δ₀, 0, 0) : Triple) fun a ha =>
    Prod.ext (hδ a ha) (Prod.ext (map_zero (siteRep.ρ a)) (map_zero (siteRep.ρ a)))
  obtain ⟨n₂, k₂, e₂⟩ := exists_almostInvariant g ((0, δ₀, 0) : Triple) fun a ha =>
    Prod.ext (map_zero (siteRep.ρ a)) (Prod.ext (hδ a ha) (map_zero (siteRep.ρ a)))
  obtain ⟨n₃, k₃, e₃⟩ := exists_almostInvariant g ((0, 0, δ₀) : Triple) fun a ha =>
    Prod.ext (map_zero (siteRep.ρ a)) (Prod.ext (map_zero (siteRep.ρ a)) (hδ a ha))
  have hd : diff₃.hom δ₀ = -(δ₀, 0, 0) - siteRep₃.ρ genT⁻¹ (siteRep₃.ρ genY (δ₀, 0, 0)) +
      ((0, δ₀, 0) - siteRep₃.ρ genY (0, δ₀, 0)) + (siteRep₃.ρ genX (0, 0, δ₀) - (0, 0, δ₀)) :=
    linear₃_origin
  have key : finOdd.mkQ baseVector = finOdd.mkQ
      ((-n₁ - oddRep.ρ genT⁻¹ (oddRep.ρ genY n₁)) + (n₂ - oddRep.ρ genY n₂) +
        (oddRep.ρ genX n₃ - n₃)) := by
    have h1 : classMap.hom δ₀ = g.hom (diff₃.hom δ₀) + finOdd.mkQ (h.hom δ₀) := by
      rw [hgh]; rfl
    rw [classMap_origin, h0, map_zero, add_zero, hd] at h1
    have hc : ∀ (k : KrophollerGroup) {w : Triple} {n : oddFun}, finOdd.mkQ n = g.hom w →
        finOdd.mkQ (oddRep.ρ k n) = g.hom (siteRep₃.ρ k w) := by
      intro k w n hw
      rw [Rep.hom_comm_apply, ← hw]; rfl
    have hL : ∀ a b c d e e' : Triple, g.hom (-a - b + (c - d) + (e - e')) =
        -g.hom a - g.hom b + (g.hom c - g.hom d) + (g.hom e - g.hom e') := by
      intro a b c d e e'
      simp only [map_add, map_sub, map_neg]
    have hR : ∀ a b c d e e' : oddFun, finOdd.mkQ (-a - b + (c - d) + (e - e')) =
        -finOdd.mkQ a - finOdd.mkQ b + (finOdd.mkQ c - finOdd.mkQ d) +
          (finOdd.mkQ e - finOdd.mkQ e') := by
      intro a b c d e e'
      simp only [map_add, map_sub, map_neg]
    rw [h1, hR, hc genT⁻¹ (hc genY e₁), hc genY e₂, hc genX e₃, e₁, e₂, e₃]
    exact hL _ _ _ _ _ _
  refine baseVector_ne k₁ k₂ k₃ (w := baseVector - ((-n₁ - oddRep.ρ genT⁻¹ (oddRep.ρ genY n₁)) +
    (n₂ - oddRep.ρ genY n₂) + (oddRep.ρ genX n₃ - n₃))) ?_ (by abel)
  exact (Submodule.Quotient.eq _).1 key

/- Group cohomology vanishes exactly when the corresponding extension group does. -/
private lemma subsingleton_groupCohomology_iff (M : Rep ℚ KrophollerGroup) (n : ℕ) :
    Subsingleton (groupCohomology M n) ↔
      Subsingleton (Abelian.Ext (Rep.trivial ℚ KrophollerGroup ℚ) M n) :=
  (groupCohomologyIsoExt M n ≪≫ (Rep.barResolution ℚ KrophollerGroup).isoFirstVariableLinearExt
    ℚ n M).toLinearEquiv.toEquiv.subsingleton_congr

end MathlibExt.GroupTheory.KrophollerGroup

namespace MathlibExt.GroupTheory.CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted

open CategoryTheory KrophollerGroup

/-- **Rational cohomological dimension 4 of the Kropholler group (Kourovka 12.41).** Let $G$ be
the Kropholler group. This is the proposition that $H^4(G, M) \neq 0$ for some $\mathbb{Q}G$-module
$M$, and $H^n(G, M) = 0$ for every $\mathbb{Q}G$-module $M$ and every integer $n > 4$; that is, the
cohomological dimension of $G$ over $\mathbb{Q}$ is $4$.

This is the answer to Kourovka Notebook Problem 12.41 (P. H. Kropholler). -/
def rationalCohomologicalDimensionEqFour : Prop :=
  (∃ M : Rep ℚ KrophollerGroup, Nontrivial (groupCohomology M 4)) ∧
    ∀ (M : Rep ℚ KrophollerGroup) (n : ℕ), 4 < n → Subsingleton (groupCohomology M n)

/--
**The Kropholler group has rational cohomological dimension 4.** Let $G$ be the Kropholler group.
Then $H^4(G, M) \neq 0$ for some $\mathbb{Q}G$-module $M$, and $H^n(G, M) = 0$ for every
$\mathbb{Q}G$-module $M$ and every integer $n > 4$. This resolves Kourovka Notebook Problem 12.41
by P. H. Kropholler, which asks whether this cohomological dimension is 3 or 4.

The Kourovka Notebook (21st issue) marks 12.41 solved: $G$ is not constructible, so by Theorem
III.8 of Bridson and Kropholler its cohomological dimension over $\mathbb{Q}$ is its homological
dimension plus 1, and the homological dimension is the Hirsch length 3 (U. Stammbach).

Source: E. I. Khukhro and
V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Problem 12.41 (P. H. Kropholler); resolution: M. R. Bridson and P. H.
Kropholler, J. Reine Angew. Math. 699 (2015), 217-243; U. Stammbach, J. London Math. Soc. (2) 2
(1970), 567-570, Theorem III.8 of Bridson-Kropholler (non-constructible groups: cd = hd + 1) and
Stammbach (hd = Hirsch length = 3); the Kourovka Notebook (21st issue) marks 12.41 solved: it is 4.
-/
theorem rationalCohomologicalDimensionEqFour_holds :
    rationalCohomologicalDimensionEqFour := by
  refine ⟨⟨coeffRep, ?_⟩, fun M n hn => ?_⟩
  · rw [← not_subsingleton_iff_nontrivial, subsingleton_groupCohomology_iff]
    exact ext_four_nontrivial
  · rw [subsingleton_groupCohomology_iff]
    have := trivial_hasProjectiveDimensionLT
    exact HasProjectiveDimensionLT.subsingleton _ 5 n hn M

end MathlibExt.GroupTheory.CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
