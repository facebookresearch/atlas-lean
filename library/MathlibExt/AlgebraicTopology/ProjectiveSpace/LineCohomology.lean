/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
import MathlibExt.Algebra.Homology.HomCochainComplexQuasiIso
import MathlibExt.Algebra.Homology.HomologicalComplex.HomologyProjection
import MathlibExt.Algebra.Homology.ZeroDifferential
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

/-!
# Singular cohomology and its normalized generator on the complex projective line

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Theorem 3.19, pp. 220–221; §3.1, pp. 191 and 198, for evaluation on cycle representatives
  and its application to singular cohomology.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite ZeroObject
open scoped LinearAlgebra.Projectivization

namespace AlgebraicTopology.ProjectiveLine

abbrev space := TopCat.of (ℙ ℂ (Fin 2 → ℂ))
abbrev chains := singularIntegralChainFunctor.obj space
abbrev cochains (G : AddCommGrpCat.{0}) :=
  (homCochainComplexFunctor AddCommGrpCat G).obj (op chains)

private def sphereIso : space ≅ TopCat.sphere.{0} 2 := TopCat.isoOfHomeo
  (Projectivization.complexProjectiveLineHomeomorphSphere.trans Homeomorph.ulift.symm)

private def zeroCoordinate : chains.homology 0 ≅ singularIntegralCoefficients :=
  (singularIntegralHomologyFunctor 0).mapIso sphereIso ≪≫
    spherePositiveH0Iso singularIntegralCoefficients 2 (by decide)

private def twoCoordinate : chains.homology 2 ≅ singularIntegralCoefficients :=
  (singularIntegralHomologyFunctor 2).mapIso sphereIso ≪≫
    sphereHomologyDiagonalIso singularIntegralCoefficients 2 (by decide)

private lemma zeroAt {n : ℕ} (h₀ : n ≠ 0) (h₂ : n ≠ 2) : IsZero (chains.homology n) :=
  (isZero_sphereHomology_of_ne singularIntegralCoefficients 2 n h₀ h₂).of_iso
    ((singularIntegralHomologyFunctor n).mapIso sphereIso)

private instance homologyProjective (n : ℕ) : Projective (chains.homology n) := by
  by_cases h : n = 0
  · subst n; exact Projective.of_iso zeroCoordinate.symm inferInstance
  by_cases h' : n = 2
  · subst n; exact Projective.of_iso twoCoordinate.symm inferInstance
  exact (zeroAt h h').projective

private def cycleSection (n : ℕ) : chains.homology n ⟶ chains.cycles n :=
  Projective.factorThru (𝟙 _) (chains.homologyπ n)

private lemma section_π (n : ℕ) : cycleSection n ≫ chains.homologyπ n = 𝟙 _ :=
  Projective.factorThru_comp ..

set_option backward.isDefEq.respectTransparency false in
private def representatives : homologyZeroComplex chains ⟶ chains where
  f n := cycleSection n ≫ chains.iCycles n
  comm' i j _ := by
    rw [Category.assoc, chains.iCycles_d, comp_zero, homologyZeroComplex_d, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private instance : QuasiIso representatives := by
  apply (quasiIso_iff _).mpr
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  let D := homologyZeroComplex chains
  have h : cyclesMap representatives n = D.iCycles n ≫ cycleSection n := by
    apply (cancel_mono (chains.iCycles n)).mp
    exact (cyclesMap_i representatives n).trans (Category.assoc ..).symm
  have e : homologyMap representatives n = (homologyZeroComplexHomologyIso chains n).hom := by
    apply (cancel_epi (D.homologyπ n)).mp
    rw [homologyπ_naturality, h, Category.assoc, section_π]
    exact (Category.comp_id (D.iCycles n)).trans (homologyZeroComplexHomologyIso_π chains n).symm
  rw [e]; infer_instance

variable (G : AddCommGrpCat.{0})

private abbrev dualModel := (homCochainComplexFunctor AddCommGrpCat G).obj
  (op (homologyZeroComplex chains))

set_option backward.isDefEq.respectTransparency false in
private lemma dualModel_d (i j : ℕ) : (dualModel G).d i j = 0 := by
  ext f
  change (homologyZeroComplex chains).d j i ≫ f = 0
  rw [homologyZeroComplex_d, zero_comp]

private def dualMap := (homCochainComplexFunctor AddCommGrpCat G).map representatives.op

private instance : QuasiIso (dualMap G) := by
  have h₁ (n : ℕ) : Projective ((homologyZeroComplex chains).X n) := homologyProjective n
  have h₂ (n : ℕ) : Projective (chains.X n) := inferInstanceAs (Projective (∐ fun _ :
    (TopCat.toSSet.obj space).obj (op (SimplexCategory.mk n)) => singularIntegralCoefficients.{0}))
  exact homCochainComplexFunctor_map_quasiIso_of_projective representatives G

/-- **Evaluation on homology of the complex projective line.** For an abelian group $G$ and
$n\ge 0$, evaluation of singular cohomology classes on integral homology gives an isomorphism
$H^n(\mathbb{CP}^1;G)\cong\operatorname{Hom}(H_n(\mathbb{CP}^1;\mathbb Z),G)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 191 and 198 (evaluation on cycles and its application to singular
cohomology), and §3.2, Theorem 3.19, pp. 220–221 (the integral projective-space calculation);
the evaluation isomorphism for the projective line and arbitrary abelian coefficients is
derived here. -/
def evaluationIso (n : ℕ) : (cochains G).homology n ≅ AddCommGrpCat.of (chains.homology n ⟶ G) :=
  asIso (homologyMap (dualMap G) n) ≪≫ zeroDifferentialHomologyIso _ n (dualModel_d G)

set_option backward.isDefEq.respectTransparency false in
private lemma eval_rep (n : ℕ) (z : (cochains G).cycles n) :
    (evaluationIso G n).hom ((cochains G).homologyπ n z) =
      (cycleSection n ≫ chains.iCycles n) ≫ ((cochains G).iCycles n z) := by
  have e : (cochains G).homologyπ n ≫ (evaluationIso G n).hom =
      (cochains G).iCycles n ≫ (dualMap G).f n := by
    change (cochains G).homologyπ n ≫ homologyMap (dualMap G) n ≫ _ = _
    rw [← Category.assoc, homologyπ_naturality, Category.assoc,
      ZeroDifferential.projection_homologyIso (dualModel_d G) n, cyclesMap_i]
  exact ConcreteCategory.congr_hom e z

set_option backward.isDefEq.respectTransparency false in
/-- **Evaluation on representatives.** For the complex projective line and an abelian group
$G$, if a singular cocycle $a$ represents a cohomology class and a singular integral cycle
$b$ represents a homology class of the same degree, the evaluation homomorphism associated
to $[a]$ sends $[b]$ to $a(b)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 191 (evaluation on cycle representatives); p. 198 applies the
construction to singular cohomology. -/
theorem evaluationIso_apply_cycle (n : ℕ) (a : (cochains G).cycles n) (b : chains.cycles n) :
    (evaluationIso G n).hom ((cochains G).homologyπ n a) (chains.homologyπ n b) =
      (show chains.X n ⟶ G from (cochains G).iCycles n a) (chains.iCycles n b) := by
  let φ : chains.X n ⟶ G := (cochains G).iCycles n a
  let j := (ComplexShape.down ℕ).prev n
  have hφ : chains.d j n ≫ φ = 0 := ConcreteCategory.congr_hom ((cochains G).iCycles_d n j) a
  let ψ := chains.homologyι n ≫ chains.descOpcycles φ j rfl hφ
  have h : chains.homologyπ n ≫ ψ = chains.iCycles n ≫ φ := by
    rw [show ψ = _ from rfl, ← Category.assoc, homology_π_ι, Category.assoc, chains.p_descOpcycles]
  rw [eval_rep]
  change ((chains.homologyπ n ≫ (cycleSection n ≫ chains.iCycles n) ≫ φ) b) = _
  rw [Category.assoc (cycleSection n), ← h, ← Category.assoc (cycleSection n), section_π,
    Category.id_comp, h]
  rfl

private def cyclicCoordinate {n : ℕ} (e : singularIntegralCoefficients ≅ chains.homology n) :
    (cochains G).homology n ≅ G :=
  evaluationIso G n ≪≫ (preadditiveYoneda.obj G).mapIso e.op ≪≫
    (AddCommGrpCat.uliftZMultiplesAddEquiv G).toAddCommGrpIso

/-- **Additive singular cohomology of the complex projective line.** For any abelian
group $G$ and any $n\ge 0$, the group $H^n(\mathbb{CP}^1;G)$ is isomorphic to $G$ for
$n=0,2$ and is zero in every other degree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Theorem 3.19, pp. 220–221, for integral coefficients; the formula
with arbitrary abelian coefficients follows here by evaluation on integral homology. -/
def cohomologyIso (n : ℕ) : (cochains G).homology n ≅ (if n = 0 ∨ n = 2 then G else 0) := by
  by_cases h₀ : n = 0
  · subst n; simpa using cyclicCoordinate G zeroCoordinate.symm
  by_cases h₂ : n = 2
  · subst n; simpa using cyclicCoordinate G twoCoordinate.symm
  rw [ite_eq_right (not_or.mpr ⟨h₀, h₂⟩)]
  exact evaluationIso G n ≪≫ ((preadditiveYoneda.obj G).map_isZero (zeroAt h₀ h₂).op).isoZero

/-- **Degree-two evaluation on a generator of the projective line.** For any abelian group $G$
and any integral homology generator $b$ of $H_2(\mathbb{CP}^1;\mathbb Z)$, that is, any class
whose integer multiples exhaust the group, evaluation at $b$ is an isomorphism
$H^2(\mathbb{CP}^1;G)\cong G$. Injectivity of $k\mapsto kb$ is not assumed: it follows because
$H_2(\mathbb{CP}^1;\mathbb Z)\cong\mathbb Z$. Thus the sign of the integral coordinate
can be specified by the chosen generator, without requiring a choice of cycle representative.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 191 and 198, for evaluation on cycles and its application to singular
cohomology, and §3.2, Theorem 3.19, pp. 220–221, for the integral projective-space calculation;
the prescribed-generator formulation is derived here. -/
def generatorCoordinate (b : chains.homology 2) (hb : Function.Surjective (fun k : ℤ => k • b)) :
    (cochains G).homology 2 ≅ G :=
  have hbij : Function.Bijective (fun k : ℤ => k • b) := by
    obtain ⟨b₀, h₀⟩ : ∃ b₀ : chains.homology 2, Function.Bijective (fun k : ℤ => k • b₀) := by
      let e := AddEquiv.ulift.symm.trans twoCoordinate.symm.addCommGroupIsoToAddEquiv
      refine ⟨e (1 : ℤ), ?_⟩
      simpa only [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id] using e.bijective
    refine ⟨?_, hb⟩
    obtain ⟨m, hm⟩ := h₀.2 b
    obtain ⟨k, hk⟩ := hb b₀
    have hm' : m • b₀ = b := hm
    have hk' : k • b = b₀ := hk
    have hkm : (k * m) • b₀ = (1 : ℤ) • b₀ := by rw [mul_smul, hm', hk', one_smul]
    have h1 : k * m = 1 := h₀.1 hkm
    have hm0 : m ≠ 0 := by rintro rfl; simp at h1
    intro x y hxy
    have hxy' : x • b = y • b := hxy
    rw [← hm', smul_smul, smul_smul] at hxy'
    exact mul_right_cancel₀ hm0 (h₀.1 hxy')
  let e := AddEquiv.ofBijective (zmultiplesHom _ b) hbij
  cyclicCoordinate G ((AddEquiv.ulift.trans e).toAddCommGrpIso)

lemma generatorCoordinate_apply (b : chains.homology 2)
    (hb : Function.Surjective (fun k : ℤ => k • b))
    (a : (cochains G).homology 2) :
    (generatorCoordinate G b hb).hom a = (evaluationIso G 2).hom a b := by
  change (evaluationIso G 2).hom a ((1 : ℤ) • b) = _
  rw [one_smul]

/-- **Evaluating a restriction to a complex projective line.** Let $f:\mathbb{CP}^1\to X$
be continuous and $G$ an abelian group. For a degree-$n$ singular cocycle $a$ on $X$ and
an integral $n$-cycle $b$ on the line, evaluation of $f^*[a]$ on $[b]$ is the value of
$a$ on the singular chain $f_\#b$. In particular this applies to a line included in a
higher-dimensional complex projective space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 191 for evaluation on cycles, p. 198 for singular cohomology, and
p. 201 for pullbacks; the formula here specializes naturality to the projective line. -/
theorem evaluationIso_pullback_cycle {X : TopCat.{0}} (f : space ⟶ X) (n : ℕ) :
    let K := singularIntegralChainFunctor.obj X
    let C := (homCochainComplexFunctor AddCommGrpCat G).obj (op K)
    let F := (homCochainComplexFunctor AddCommGrpCat G).map (singularIntegralChainFunctor.map f).op
    ∀ (a : C.cycles n) (b : chains.cycles n),
      (evaluationIso G n).hom ((homologyMap F n) (C.homologyπ n a)) (chains.homologyπ n b) =
        (show K.X n ⟶ G from C.iCycles n a)
          ((singularIntegralChainFunctor.map f).f n (chains.iCycles n b)) := by
  intro K C F a b
  have he := ConcreteCategory.congr_hom (homologyπ_naturality F n) a
  change (homologyMap F n) (C.homologyπ n a) = (cochains G).homologyπ n (cyclesMap F n a) at he
  rw [he, evaluationIso_apply_cycle]
  have e := ConcreteCategory.congr_hom (cyclesMap_i F n) a
  exact congrArg (fun φ : chains.X n ⟶ G => φ (chains.iCycles n b)) e

/-- **The normalized integral degree-two class on the projective line.** Given any generator
$b$ of $H_2(\mathbb{CP}^1;\mathbb Z)$, that is, any class whose integer multiples exhaust the
group, there is exactly one degree-two integral singular cohomology class taking the value one
on $b$. Its integer multiples parametrize the whole
cohomology group bijectively.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Theorem 3.19, pp. 220–221, for the degree-two generator. The sign
normalization relative to a prescribed homology generator is derived here. -/
theorem existsUnique_normalizedGenerator (b : chains.homology 2)
    (hb : Function.Surjective (fun k : ℤ => k • b)) :
    ∃ x : (cochains (AddCommGrpCat.of ℤ)).homology 2,
      (evaluationIso (AddCommGrpCat.of ℤ) 2).hom x b = 1 ∧
        Function.Bijective (fun k : ℤ => k • x) ∧
        ∀ a, (evaluationIso (AddCommGrpCat.of ℤ) 2).hom a b = 1 → a = x := by
  let e := (generatorCoordinate (AddCommGrpCat.of ℤ) b hb).addCommGroupIsoToAddEquiv
  have ev (a) : e a = (evaluationIso (AddCommGrpCat.of ℤ) 2).hom a b :=
    generatorCoordinate_apply _ b hb a
  refine ⟨e.symm 1, (ev _).symm.trans (e.apply_symm_apply 1), ?_, ?_⟩
  · have he (k : ℤ) : k • e.symm 1 = e.symm k := by
      rw [← map_zsmul, zsmul_eq_mul, mul_one]; rfl
    simp only [he]
    exact e.symm.bijective
  · intro a ha
    exact e.injective ((ev a).trans (ha.trans (e.apply_symm_apply 1).symm))

/-- **Existence of a homology generator of the complex projective line.** The integral
second singular homology of $\mathbb{CP}^1$ contains an element whose integer multiples
parametrize the group bijectively. No sign is fixed by this existence statement.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 0.6, pp. 6–7, and Corollary 2.14, p. 114, for the projective line
and the homology of the sphere. -/
theorem exists_homologyGenerator :
    ∃ b : chains.homology 2, Function.Bijective (fun k : ℤ => k • b) := by
  let e := AddEquiv.ulift.symm.trans twoCoordinate.symm.addCommGroupIsoToAddEquiv
  refine ⟨e (1 : ℤ), ?_⟩
  simpa only [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id] using e.bijective

end AlgebraicTopology.ProjectiveLine
