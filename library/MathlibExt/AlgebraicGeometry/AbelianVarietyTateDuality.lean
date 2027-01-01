/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import MathlibExt.Algebra.Module.Torsion.TateModule
public import MathlibExt.AlgebraicGeometry.AbelianSchemes
public import MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
import MathlibExt.AlgebraicGeometry.AbelianVarietyTate.Internal.SepClosed
import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorTranslation

/-!
# The first `ℓ`-adic cohomology of an abelian variety and its Tate module

For an abelian variety `A` over a field `k`, a separable closure `K` of `k` and a prime `ℓ`
different from the characteristic of `k`, the first `ℓ`-adic cohomology group
`H¹(A_K, ℤ_ℓ)` is isomorphic to `Hom_{ℤ_ℓ}(T_ℓ A, ℤ_ℓ)`, compatibly with the actions of
`Gal(K/k)`.

Here `A` is an abelian scheme over `Spec k`
(`MathlibExt.AlgebraicGeometry.AbelianSchemes.AbelianScheme`), and `T_ℓ A` is the Tate module
(`_root_.TateModule`) of the group `A(K)` of `K`-points of `A`, the morphisms `Spec K ⟶ A` over
`Spec k` with the group law of `A`. The cohomology `H¹(A_K, ℤ_ℓ)` is the cohomology of the
pro-étale sheaf `C(-, ℤ_ℓ)` of `ℤ_ℓ`-modules on `A_K = A ×_k Spec K`
(`MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality.Cohomology`). By Bhatt–Scholze
this is Jannsen's continuous étale cohomology `H¹_cont(A_K, (ℤ/ℓⁿ)ₙ)`, and it is the `ℓ`-adic
étale cohomology `lim H¹(A_K, ℤ/ℓⁿ)` of the source: the derived-limit exact sequence has no `lim¹`
term, as the groups `H⁰(A_K, ℤ/ℓⁿ) = ℤ/ℓⁿ` (`A_K` is connected) have surjective transition maps.
An automorphism `σ` of `K` over `k` acts on it by inverse image along `id_A × Spec σ`
(`MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators.galoisSchemeOperator`), and on `A(K)`
by `P ↦ Spec σ ≫ P`, which on coordinates applies `σ`.

## References

* J. S. Milne, *Abelian Varieties* (v2.0, 2008), Part I, Theorem 12.1(a), p. 55, and
  Remark 12.5, p. 56.
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2 (2014),
  Proposition 5.6.2 with Lemma 4.2.12 and Lemma 6.8.2(1): pro-étale cohomology with `C(-, ℤ_ℓ)`
  coefficients is Jannsen's continuous étale cohomology, which the proof of Proposition 5.6.2
  writes as `R lim` of étale cohomology with `ℤ/ℓⁿ` coefficients,
  <https://arxiv.org/abs/1309.1198v2>.
* The Stacks Project, Tag 07KY, for the exact sequences
  `0 → lim¹ Hⁱ⁻¹ → Hⁱ(R lim) → lim Hⁱ → 0`, and Tag 07KW, for the vanishing of `lim¹` on
  Mittag-Leffler systems, <https://stacks.math.columbia.edu/tag/07KY>.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.MonObj
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace MathlibExt.AlgebraicGeometry.AbelianVarietyTateDuality

section Points

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry.AbelianVarietyTate

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k)))

-- The point of `A` given by a rational point of the base change of `A`.
private def pointOfRatPoint (b : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
    A.Points (Over.mk (fieldMap k K)) :=
  Over.homMk (b.left ≫ Limits.pullback.fst A.model.hom (fieldMap k K)) (by
    have h : b.left ≫ Limits.pullback.snd A.model.hom (fieldMap k K) = 𝟙 _ := Over.w b
    exact (Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) Limits.pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fieldMap k K) h).trans
        (Category.id_comp _)))))

private lemma pointOfRatPoint_mul
    (b c : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
    pointOfRatPoint K A (b * c) = pointOfRatPoint K A b * pointOfRatPoint K A c := by
  let i : Over.mk (fieldMap k K) ⟶ (Over.map (fieldMap k K)).obj (𝟙_ (Over (Spec (.of K)))) :=
    Over.homMk (𝟙 _) (by simp)
  have h (b : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
      pointOfRatPoint K A b = i ≫ ((Over.mapPullbackAdj (fieldMap k K)).homEquiv _ _).symm b := by
    ext1
    exact ((Category.id_comp _).trans
      (Over.mapPullbackAdj_homEquiv_symm_apply_left (fieldMap k K) b)).symm
  rw [h, h, h, ← comp_mul]
  exact congrArg (i ≫ ·) ((Over.mapPullbackAdj (fieldMap k K)).homEquiv_symm_mul b c)

private lemma pointOfRatPoint_bijective : Function.Bijective (pointOfRatPoint K A) := by
  constructor
  · intro b c h
    ext1
    refine Limits.pullback.hom_ext
      (congrArg (fun φ : Over.mk (fieldMap k K) ⟶ A.model ↦ φ.left) h) ?_
    exact (Over.w b).trans (Over.w c).symm
  · intro P
    have h : P.left ≫ A.model.hom = 𝟙 _ ≫ fieldMap k K := (Over.w P).trans (Category.id_comp _).symm
    refine ⟨Over.homMk (Limits.pullback.lift P.left (𝟙 _) h) (Limits.pullback.lift_snd _ _ _), ?_⟩
    ext1
    exact Limits.pullback.lift_fst _ _ _

-- The rational points of the base change of `A` are the points of `A` with values in `K`.
private def pointsEquiv : RatPoints (A.baseChange (fieldMap k K)) ≃+
    Additive (A.Points (Over.mk (fieldMap k K))) :=
  AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun b : RatPoints (A.baseChange (fieldMap k K)) ↦
      Additive.ofMul (pointOfRatPoint K A (Additive.toMul b)))
    fun _ _ ↦ congrArg Additive.ofMul (pointOfRatPoint_mul K A _ _)) (pointOfRatPoint_bijective K A)

private lemma pointsEquiv_left (b : RatPoints (A.baseChange (fieldMap k K))) :
    (Additive.toMul (pointsEquiv K A b)).left =
      (Additive.toMul b).left ≫ Limits.pullback.fst A.model.hom (fieldMap k K) := rfl

private lemma pointsEquiv_symm_conj (σ : K ≃ₐ[k] K)
    (g : Additive (A.Points (Over.mk (fieldMap k K))) →+
      Additive (A.Points (Over.mk (fieldMap k K))))
    (hg : ∀ P, (Additive.toMul (g P)).left =
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ (Additive.toMul P).left)
    (b : RatPoints (A.baseChange (fieldMap k K))) :
    (pointsEquiv K A).symm (g (pointsEquiv K A b)) =
      Additive.ofMul (galoisConjugatePoint K A σ (Additive.toMul b)) := by
  rw [AddEquiv.symm_apply_eq]
  apply Additive.toMul.injective
  ext1
  rw [hg, pointsEquiv_left, pointsEquiv_left]
  exact ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _)).trans
    (Limits.pullback.lift_fst _ _ _).symm

end Points

end MathlibExt.AlgebraicGeometry.AbelianVarietyTateDuality

namespace WantedExt.AlgebraicGeometry.AbelianVarietyTateDualityWanted

open MathlibExt.AlgebraicGeometry.AbelianVarietyTateDuality

/-- **The ℓ-adic H¹ of an abelian variety is the dual of its Tate module, Galois-equivariantly.**
Let $k$ be a field, $K$ a separable closure of $k$, $\ell$ a prime different from the
characteristic of $k$, and $A$ an abelian variety over $k$. Write $A(K)$ for the group of
$K$-points of $A$ and $T_\ell A = \varprojlim_n A(K)[\ell^n]$ for its Tate module. Then there is a
$\mathbb{Z}_\ell$-linear isomorphism
$$\varphi \colon H^1(A_K, \mathbb{Z}_\ell) \xrightarrow{\ \sim\ }
  \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, \mathbb{Z}_\ell)$$
compatible with the actions of $\operatorname{Gal}(K/k)$: for every $\sigma$, every
$x \in H^1(A_K, \mathbb{Z}_\ell)$ and every $t \in T_\ell A$,
$\varphi(\sigma x)(\sigma t) = \varphi(x)(t)$, that is,
$\varphi(\sigma x) = \varphi(x) \circ \sigma^{-1}$.

Here $H^1(A_K, \mathbb{Z}_\ell)$ is the cohomology of the pro-étale sheaf
$C(-, \mathbb{Z}_\ell)$ on $A_K = A \times_k \operatorname{Spec} K$, and $\sigma$ acts on it by
inverse image along $\mathrm{id}_A \times \operatorname{Spec} \sigma$. On $T_\ell A$, $\sigma$
acts through the induced map of Tate modules (`TateModule.map`) of any additive map $g$ of
$A(K)$ with $g(P) = \operatorname{Spec} \sigma \gg P$ for all $P$; exactly one such $g$ exists,
the action of $\sigma$ on points.

This is the degree-one case of Milne, *Abelian Varieties* (v2.0, 2008), Remark 12.5, p. 56,
the Galois compatibility of the isomorphism of Theorem 12.1(a), p. 55, stated through the
existence of a compatible isomorphism rather than for the canonical one; for $k$ separably closed
it is Theorem 12.1(a) in that existence form. The étale cohomology
$H^1(A_K, \mathbb{Z}_\ell) = \varprojlim_n H^1(A_K, \mathbb{Z}/\ell^n)$ of the source is read
through pro-étale cohomology, which computes it here. -/
theorem h1_linearEquiv_dual_tateModule
    (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsSepClosure k K] (A : AbelianScheme (Spec (.of k))) (hℓ : ℓ ≠ ringChar k) :
    ∃ φ : Cohomology ℤ_[ℓ] (geometricFibre A.model K)
          (continuousModuleSheaf ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) (geometricFibre A.model K)) 1
        ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] (TateModule ℓ (Additive (A.Points (Over.mk (fieldMap k K))))),
      ∀ (σ : K ≃ₐ[k] K)
        (g : Additive (A.Points (Over.mk (fieldMap k K))) →+
          Additive (A.Points (Over.mk (fieldMap k K)))),
        (∀ P, (Additive.toMul (g P)).left =
          Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ (Additive.toMul P).left) →
        ∀ x t, φ (continuousCohomologyPullback ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ])
            (galoisSchemeOperator A.model K σ) 1 x)
            (MathlibExt.Algebra.Module.Torsion.TateModule.map g t) = φ x t := by
  have := IsSepClosure.sep_closed k (K := K)
  have hℓK : (ℓ : K) ≠ 0 := by
    have hℓk : (ℓ : k) ≠ 0 := by
      rw [Ne, ringChar.spec]
      intro h
      rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).1 h with h | h
      · have h₁ := ringChar.Nat.cast_ringChar (R := k)
        rw [h, Nat.cast_one] at h₁
        exact one_ne_zero h₁
      · exact hℓ h.symm
    rw [← map_natCast (algebraMap k K)]
    exact fun h ↦ hℓk ((map_eq_zero _).1 h)
  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.AbelianVarietyTate.exists_linearEquiv_dual_tateModule
    (A.baseChange (fieldMap k K)) ℓ hℓK
  let e := pointsEquiv K A
  let T : TateModule ℓ (Additive (A.Points (Over.mk (fieldMap k K)))) ≃ₗ[ℤ_[ℓ]]
      TateModule ℓ (AlgebraicGeometry.AbelianVarietyTate.RatPoints (A.baseChange (fieldMap k K))) :=
    LinearEquiv.ofLinearMap
      (MathlibExt.Algebra.Module.Torsion.TateModule.mapLinearMap (e.symm : _ →+ _))
      (MathlibExt.Algebra.Module.Torsion.TateModule.mapLinearMap (e : _ →+ _))
      (LinearMap.ext fun t ↦ Subtype.ext (funext fun n ↦ e.symm_apply_apply _))
      (LinearMap.ext fun t ↦ Subtype.ext (funext fun n ↦ e.apply_symm_apply _))
  refine ⟨φ.trans T.dualMap, fun σ g hg x t ↦ ?_⟩
  let s : AlgebraicGeometry.AbelianVarietyTate.RatPoints (A.baseChange (fieldMap k K)) →+
      AlgebraicGeometry.AbelianVarietyTate.RatPoints (A.baseChange (fieldMap k K)) :=
    (e.symm : _ →+ _).comp (g.comp (e : _ →+ _))
  have hs (a) : s a = Additive.ofMul (galoisConjugatePoint K A σ (Additive.toMul a)) :=
    pointsEquiv_symm_conj K A σ g hg a
  have h := hφ (galoisSchemeOperator A.model K σ) s
    (galoisSchemeOperator_comm_multiplication K A σ ℓ) (fun a ↦ by
      rw [hs]
      exact galoisSchemeOperator_comm_mulRight K A σ (Additive.toMul a)) x (T t)
  refine Eq.trans ?_ h
  refine congrArg (φ (continuousCohomologyPullback ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ])
    (galoisSchemeOperator A.model K σ) 1 x)) (Subtype.ext (funext fun n ↦ ?_))
  exact congrArg (fun P ↦ e.symm (g P)) (e.apply_symm_apply _).symm

end WantedExt.AlgebraicGeometry.AbelianVarietyTateDualityWanted
