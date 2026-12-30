/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Basic

/-!
# Ordered configuration spaces and evaluation of families of embeddings

The ordered configuration space `ConfigurationSpace ι X` is the space of `ι`-indexed families
of pairwise distinct points of a topological space `X`, with the subspace topology of the
product `ι → X`. Budney and Gabai write `Cₙ(M)` for it with `ι = Fin n` (Notation 12.4).

This module proves the elementary functoriality used to evaluate families of knots on
configurations:

* `ConfigurationSpace.lift`: a continuous family of injective tuples is a continuous map into
  the configuration space;
* `ConfigurationSpace.map`: an injective continuous map induces a continuous map of
  configuration spaces, compatible with identities and composition;
* `ConfigurationSpace.evaluate`: a continuous family `F : P × X → Y` of injective maps
  evaluates configurations of `X` to configurations of `Y`, jointly continuously in the
  parameter and the configuration;
* `ConfigurationSpace.homotopy`: a homotopy through injective maps (for example an isotopy)
  induces a homotopy of the induced maps of configuration spaces.

An arbitrary homotopy does not induce a homotopy of configuration spaces; the injectivity of
every stage is a hypothesis, not a consequence.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Notation 12.4, https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Function

/-- The ordered configuration space of `ι`-indexed families of pairwise distinct points of `X`,
with the subspace topology of `ι → X`. -/
abbrev ConfigurationSpace (ι X : Type*) := {x : ι → X // Injective x}

namespace ConfigurationSpace

variable {ι X Y Z P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace P]

/-- A continuous family of injective tuples, viewed as a map into the configuration space. -/
def lift (g : C(P, ι → X)) (hg : ∀ p, Injective (g p)) : C(P, ConfigurationSpace ι X) where
  toFun p := ⟨g p, hg p⟩
  continuous_toFun := g.continuous.subtype_mk _

@[simp]
lemma coe_lift_apply (g : C(P, ι → X)) (hg : ∀ p, Injective (g p)) (p : P) :
    ((lift g hg p : ConfigurationSpace ι X) : ι → X) = g p :=
  rfl

/-- An injective continuous map `f` sends a configuration `x` to the configuration `f ∘ x`. -/
def map (f : C(X, Y)) (hf : Injective f) : C(ConfigurationSpace ι X, ConfigurationSpace ι Y) :=
  lift ⟨fun x i ↦ f (x.1 i), continuous_pi fun i ↦
    f.continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩ fun x ↦ hf.comp x.2

@[simp]
lemma coe_map_apply (f : C(X, Y)) (hf : Injective f) (x : ConfigurationSpace ι X) :
    ((map f hf x : ConfigurationSpace ι Y) : ι → Y) = f ∘ x :=
  rfl

@[simp]
lemma map_id : map (ι := ι) (ContinuousMap.id X) injective_id = ContinuousMap.id _ :=
  rfl

lemma map_comp (g : C(Y, Z)) (hg : Injective g) (f : C(X, Y)) (hf : Injective f) :
    map (ι := ι) (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) :=
  rfl

/-- A continuous family `F` of injective maps `X → Y` parametrized by `P` evaluates a parameter
and a configuration of `X` to a configuration of `Y`. -/
def evaluate (F : C(P × X, Y)) (hF : ∀ p, Injective fun x ↦ F (p, x)) :
    C(P × ConfigurationSpace ι X, ConfigurationSpace ι Y) :=
  lift ⟨fun z i ↦ F (z.1, z.2.1 i), continuous_pi fun i ↦ F.continuous.comp <|
    continuous_fst.prodMk <| (continuous_apply i).comp <|
      continuous_subtype_val.comp continuous_snd⟩
    fun z ↦ (hF z.1).comp z.2.2

@[simp]
lemma coe_evaluate_apply (F : C(P × X, Y)) (hF : ∀ p, Injective fun x ↦ F (p, x))
    (z : P × ConfigurationSpace ι X) (i : ι) :
    (evaluate F hF z : ι → Y) i = F (z.1, (z.2 : ι → X) i) :=
  rfl

/-- A homotopy `H` between injective maps `f₀` and `f₁` all of whose stages are injective
induces a homotopy between the maps of configuration spaces induced by `f₀` and `f₁`. -/
def homotopy {f₀ f₁ : C(X, Y)} (hf₀ : Injective f₀) (hf₁ : Injective f₁)
    (H : f₀.Homotopy f₁) (hH : ∀ t, Injective fun x ↦ H (t, x)) :
    (map (ι := ι) f₀ hf₀).Homotopy (map f₁ hf₁) where
  toContinuousMap := evaluate H.toContinuousMap hH
  map_zero_left x := Subtype.ext <| funext fun i ↦ H.apply_zero (x.1 i)
  map_one_left x := Subtype.ext <| funext fun i ↦ H.apply_one (x.1 i)

@[simp]
lemma coe_homotopy_apply {f₀ f₁ : C(X, Y)} (hf₀ : Injective f₀) (hf₁ : Injective f₁)
    (H : f₀.Homotopy f₁) (hH : ∀ t, Injective fun x ↦ H (t, x))
    (z : unitInterval × ConfigurationSpace ι X) (i : ι) :
    (homotopy hf₀ hf₁ H hH z : ι → Y) i = H (z.1, (z.2 : ι → X) i) :=
  rfl

end ConfigurationSpace
