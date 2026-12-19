/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodKernelProjectionCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormComposition
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual norm endomorphisms of the original finite-word tower

The two endpoint endomorphisms respecting every original word component define
an actual endomorphism of the original tower. Its native categorical norm is
the tower endomorphism formed from the two endpoint norms. This retains every
original bonding map and gives the zero, unit and composition laws without
constructing a new tower model or assuming a norm commutation square.

Source: native norm naturality, original finiteTowerMap and evaluation functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The original endpoint pair has the actual first-projection square.**
For modules over a ring and endomorphisms `t,u`,
\[
 (t\times u)\,\operatorname{first}=\operatorname{first}\,t.
\]
The two sides are actual module maps from `M × N` to `M`.

Source: the original native module pair and projection definitions. -/
theorem endpointPair_first (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N) :
    PeriodTwo.pairMap t u ≫ PeriodTwo.first M N = PeriodTwo.first M N ≫ t := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The original endpoint pair has the actual second-projection square.**
For modules over a ring and endomorphisms `t,u`,
\[
 (t\times u)\,\operatorname{second}=\operatorname{second}\,u.
\]
This is the second original coefficient square, with no added outcome hypothesis.

Source: the actual module pair and projection definitions. -/
theorem endpointPair_second (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N) :
    PeriodTwo.pairMap t u ≫ PeriodTwo.second M N = PeriodTwo.second M N ≫ u := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The actual norm of the endpoint pair is the pair of endpoint norms.**
For modules over an arbitrary ring, endomorphisms `t,u` and `e,k : ℕ`,
\[
 N_{e,k}(t\times u)=B_{e,k}(t,u).
\]
Both projections follow from native norm naturality on the two original endpoint squares.

Source: normMap_naturality and actual module pair extensionality. -/
theorem normMap_endpointPair (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (e k : ℕ) :
    normMap (PeriodTwo.pairMap t u) e k = periodNormPair t u e k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hm := congrArg (fun f : PeriodTwo.middle M N ⟶ M => f.hom z)
    (normMap_naturality (PeriodTwo.pairMap t u) t (PeriodTwo.first M N)
      (endpointPair_first M N t u) e k)
  have hn := congrArg (fun f : PeriodTwo.middle M N ⟶ N => f.hom z)
    (normMap_naturality (PeriodTwo.pairMap t u) u (PeriodTwo.second M N)
      (endpointPair_second M N t u) e k)
  exact Prod.ext hm hn

/-- **The original endpoint maps define an actual word-tower endomorphism.**
For modules over a ring, a positive word `w` of length `d`, and `t,u`
respecting every word component by `u ≫ w i = w i ≫ t`, let
\[
 \theta:A\longrightarrow A,\qquad \theta_n=t\times u,
\]
where `A` is the original finiteTower. Its original tower squares are earned
from the actual component equations.

Source: the published finiteTowerMap on the two actual endpoint endomorphisms. -/
def wordEndpointTowerEnd (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) : finiteTower M N t d hd w ⟶
      finiteTower M N t d hd w :=
  finiteTowerMap t t d hd w w t u rfl (fun i => (hw i).symm)

/-- **The original tower endomorphism has the actual endpoint-pair component.**
For a positive finite word over a ring and actual respecting endpoint maps,
\[
 \theta_n=t\times u\qquad(n\in\mathbb N).
\]
The component is on the original middle module of the original tower.

Source: the actual finiteTowerMap component definition. -/
@[simp] theorem wordEndpointTowerEnd_app (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (n : ℕ) :
    (wordEndpointTowerEnd M N t u d hd w hw).app (op n) = PeriodTwo.pairMap t u := rfl

/-- **Actual endpoint norms define a norm endomorphism of the same original tower.**
For a positive finite word over a ring, respecting endpoint maps `t,u`, and
any `e,k : ℕ`, define
\[
 \theta_{e,k}:A\longrightarrow A,\qquad
 (\theta_{e,k})_n=B_{e,k}(t,u).
\]
The norm exponent `e` is independent of the word period `d`. Native norm naturality
earns all original component squares.

Source: finiteTowerMap and the actual endpoint norm squares. -/
def wordNormTowerEnd (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (d : ℕ) (hd : 0 < d) (w : Fin d → (N ⟶ M))
    (hw : ∀ i, u ≫ w i = w i ≫ t) (e k : ℕ) :
    finiteTower M N t d hd w ⟶ finiteTower M N t d hd w :=
  finiteTowerMap t t d hd w w (normMap t e k) (normMap u e k)
    (normMap_naturality t t t rfl e k).symm
    (fun i => (normMap_naturality u t (w i) (hw i) e k).symm)

/-- **The actual tower norm has its original pair-norm component.**
For a positive finite word over a ring and actual endpoint data,
\[
 (\theta_{e,k})_n=B_{e,k}(t,u).
\]
Every original degree of the same finite-word tower is retained.

Source: the actual finiteTowerMap component definition. -/
@[simp] theorem wordNormTowerEnd_app (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e k n : ℕ) :
    (wordNormTowerEnd M N t u d hd w hw e k).app (op n) = periodNormPair t u e k := rfl

/-- **The actual tower norm is the native categorical norm of the original tower end.**
For a positive finite word over a ring and actual respecting endpoint maps,
\[
 \theta_{e,k}=N_{e,k}(\theta).
\]
The categorical norm is formed in the original preadditive inverse-sequence category.
Native evaluation and the endpoint-pair norm calculation prove the equality.

Source: map_normMap on native evaluation and normMap_endpointPair. -/
theorem wordNormTowerEnd_eq_normMap (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e k : ℕ) :
    wordNormTowerEnd M N t u d hd w hw e k =
      normMap (wordEndpointTowerEnd M N t u d hd w hw) e k := by
  apply NatTrans.ext
  funext j
  have h := map_normMap ((evaluation ℕᵒᵖ (ModuleCat.{vM} R)).obj j)
    (wordEndpointTowerEnd M N t u d hd w hw) e k
  change (normMap (wordEndpointTowerEnd M N t u d hd w hw) e k).app j =
    normMap (PeriodTwo.pairMap t u) e k at h
  change periodNormPair t u e k = _
  exact (normMap_endpointPair M N t u e k).symm.trans h.symm

/-- **The zero tower norm is the original zero endomorphism.**
For a positive word over a ring and actual endpoint maps, for any `e : ℕ`,
\[
 \theta_{e,0}=0.
\]
No vanishing or exactness premise on the original tower is required.

Source: the actual categorical norm identity and native normMap_zero. -/
@[simp] theorem wordNormTowerEnd_zero (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e : ℕ) :
    wordNormTowerEnd M N t u d hd w hw e 0 = 0 := by
  rw [wordNormTowerEnd_eq_normMap, normMap_zero]

/-- **The onefold tower norm is the original identity.**
For a positive word over a ring and actual endpoint maps, for any `e : ℕ`,
\[
 \theta_{e,1}=1_A.
\]
The result is on the original tower, rather than a replacement model.

Source: the actual categorical norm identity and native normMap_one. -/
@[simp] theorem wordNormTowerEnd_one (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e : ℕ) :
    wordNormTowerEnd M N t u d hd w hw e 1 = 𝟙 _ := by
  rw [wordNormTowerEnd_eq_normMap, normMap_one]

/-- **Tower norms compose with the actual refined exponent.**
For a positive word over a ring and actual endpoint data, any `e,k,l : ℕ` have
\[
 \theta_{e,kl}=\theta_{e,k}\theta_{ek,l}.
\]
This is the native norm composition on the same original inverse sequence.

Source: wordNormTowerEnd_eq_normMap and the published normMap_comp. -/
theorem wordNormTowerEnd_comp (M N : ModuleCat.{vM} R)
    (t : M ⟶ M) (u : N ⟶ N) (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (hw : ∀ i, u ≫ w i = w i ≫ t) (e k l : ℕ) :
    wordNormTowerEnd M N t u d hd w hw e (k * l) =
      wordNormTowerEnd M N t u d hd w hw e k ≫
        wordNormTowerEnd M N t u d hd w hw (e * k) l := by
  rw [wordNormTowerEnd_eq_normMap, wordNormTowerEnd_eq_normMap,
    wordNormTowerEnd_eq_normMap, normMap_comp]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
