/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Configuration.CollarReadiness

/-!
# The clipping homotopy of a family of maps of the interval

Budney and Gabai call a point `ω` of the ordered simplex `γ`-ready if at every positive time the
straight-line path from `ω` to its clipping `p ω` evaluates under `γ` to pairwise distinct points
(Definition 12.12); here this is `unitInterval.OrderedSimplex.IsReady`. To build the class
`W₃`, they evaluate a family `α` of maps of the interval, parametrized by the ball `E⁵`, along
these paths: `F_s(x) = α_x((1 - s) ω(x) + s p(ω(x)))`, where `ω(x)` is the simplex coordinate of
the parameter `x` (Definition 12.16).

This module carries out that construction for an arbitrary parameter space `P`, a continuous
family `α : P × I → X` and a continuous map `ω : P → OrderedSimplex n`:

* `unitInterval.OrderedSimplex.clipHomotopy`: the maps `F_s` form a homotopy, in the space of
  `n`-tuples of points of `X`, from `α ∘ ω` to `α ∘ p ∘ ω`;
* `unitInterval.OrderedSimplex.readyEvaluation`: if `ω(x)` is `α_x`-ready for every `x`, then at
  positive times `F_s` is a continuous map into the ordered configuration space of `X`;
* `unitInterval.OrderedSimplex.clipHomotopy_one_two`: for the clipping `clipThree` of
  Definition 12.12, the third coordinate of `F_1(x)` is `α_x(a₃)`;
* `unitInterval.OrderedSimplex.isReady_clipThree_of_mem_boundary_of_green`: Case 2 of the proof
  of Proposition 12.15, where every self-intersection of `γ` lies over the green region, follows
  from the interval calculation of Case 1.

The parametrized statements are derived here; the source states them for its family on `E⁵`.
Its maps `F_s` take values in the compactified configuration space `C₃⟨S¹ × B³⟩`; only the values
in the configuration space itself, at positive times and at ready points, are constructed here.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Definition 12.12, Lemma 12.13, Proposition 12.15 and Definition 12.16,
  https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Function Set
open scoped unitInterval

namespace unitInterval

namespace OrderedSimplex

variable {n : ℕ} (l r : Fin n → I) (hlr : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i < l j)

/-- A point `p` of the ordered simplex is ready for a map `γ` of the unit interval if at every
positive time the straight-line path from `p` to its clipping evaluates under `γ` to pairwise
distinct points. For three intervals, the last of them a point, this is Budney and Gabai's
`γ`-readiness (Definition 12.12). -/
def IsReady {X : Type*} (γ : I → X) (p : OrderedSimplex n) : Prop :=
  ∀ s : I, 0 < s → Injective (γ ∘ (lineMap p (clip l r hlr hsep p) s).1)

variable {l r hlr hsep}

/-- Budney and Gabai, Lemma 12.13: for an injective map of the unit interval every point of the
ordered simplex is ready. The statement for `n` separated intervals is derived here. -/
lemma isReady_of_injective {X : Type*} {γ : I → X} (hγ : Injective γ) (p : OrderedSimplex n) :
    IsReady l r hlr hsep γ p :=
  fun _ hs ↦ injective_comp_lineMap_clip l r hlr hsep hγ p hs

@[simp]
lemma lineMap_apply_one (p q : OrderedSimplex n) : lineMap p q 1 = q :=
  Subtype.ext <| funext fun i ↦ by simp

@[simp]
lemma lineMap_apply_zero (p q : OrderedSimplex n) : lineMap p q 0 = p :=
  Subtype.ext <| funext fun i ↦ by simp

/-- At time `1` a ready point evaluates to the pairwise distinct points `γ ∘ p`. -/
lemma IsReady.injective_comp_clip {X : Type*} {γ : I → X} {p : OrderedSimplex n}
    (h : IsReady l r hlr hsep γ p) : Injective (γ ∘ (clip l r hlr hsep p).1) := by
  have h1 := h 1 one_pos
  rwa [lineMap_apply_one] at h1

variable (l r hlr hsep)

/-- The clipping homotopy of Budney and Gabai's Definition 12.16, for a family `α` of maps of the
unit interval parametrized by `P` and a simplex coordinate `ω : P → OrderedSimplex n`: at time `s`
the parameter `x` goes to the `n`-tuple `α_x((1 - s) ω(x) + s p(ω(x)))`. It is a homotopy from
`α ∘ ω` to `α ∘ p ∘ ω`; the version for an arbitrary parameter space is derived here. -/
def clipHomotopy {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] (α : C(P × I, X))
    (ω : C(P, OrderedSimplex n)) :
    ContinuousMap.Homotopy
      (⟨fun x i ↦ α (x, (ω x).1 i), continuous_pi fun i ↦ α.continuous.comp <|
        continuous_id.prodMk <| (continuous_apply i).comp <|
          continuous_subtype_val.comp ω.continuous⟩ : C(P, Fin n → X))
      ⟨fun x i ↦ α (x, (clip l r hlr hsep (ω x)).1 i), continuous_pi fun i ↦ α.continuous.comp <|
        continuous_id.prodMk <| (continuous_apply i).comp <|
          continuous_subtype_val.comp <| (clip l r hlr hsep).continuous.comp ω.continuous⟩ where
  toFun z i := α (z.2, (lineMap (ω z.2) (clip l r hlr hsep (ω z.2)) z.1).1 i)
  continuous_toFun := continuous_pi fun i ↦ α.continuous.comp <|
    continuous_snd.prodMk <| (continuous_apply i).comp <| continuous_subtype_val.comp <|
      (ω.continuous.comp continuous_snd).orderedSimplex_lineMap
        ((clip l r hlr hsep).continuous.comp (ω.continuous.comp continuous_snd)) continuous_fst
  map_zero_left x := by simp
  map_one_left x := by simp

@[simp]
lemma clipHomotopy_apply {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (α : C(P × I, X)) (ω : C(P, OrderedSimplex n)) (z : I × P) (i : Fin n) :
    clipHomotopy l r hlr hsep α ω z i =
      α (z.2, unitInterval.lineMap ((ω z.2).1 i) (unitInterval.clip l r hlr (ω z.2).1 i) z.1) :=
  rfl

/-- The clipping homotopy starts at the evaluation `α_x(ω(x))` of the family on the simplex
coordinate. -/
lemma clipHomotopy_zero {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (α : C(P × I, X)) (ω : C(P, OrderedSimplex n)) (x : P) (i : Fin n) :
    clipHomotopy l r hlr hsep α ω (0, x) i = α (x, (ω x).1 i) := by
  rw [ContinuousMap.Homotopy.apply_zero]
  rfl

/-- The clipping homotopy ends at the evaluation `α_x(p(ω(x)))` of the family on the clipping of
the simplex coordinate. -/
lemma clipHomotopy_one {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (α : C(P × I, X)) (ω : C(P, OrderedSimplex n)) (x : P) (i : Fin n) :
    clipHomotopy l r hlr hsep α ω (1, x) i = α (x, (clip l r hlr hsep (ω x)).1 i) := by
  rw [ContinuousMap.Homotopy.apply_one]
  rfl

/-- If `ω(x)` is ready for `α_x` for every parameter `x`, then at positive times the clipping
homotopy of Definition 12.16 is a continuous map into the ordered configuration space. For a
constant family of injective maps this is `clipEvaluation`. -/
def readyEvaluation {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] (α : C(P × I, X))
    (ω : C(P, OrderedSimplex n)) (hα : ∀ x, IsReady l r hlr hsep (fun t ↦ α (x, t)) (ω x)) :
    C({s : I // 0 < s} × P, ConfigurationSpace (Fin n) X) :=
  ConfigurationSpace.lift ((clipHomotopy l r hlr hsep α ω).toContinuousMap.comp
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id P)))
    fun z ↦ hα z.2 z.1.1 z.1.2

@[simp]
lemma coe_readyEvaluation_apply {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (α : C(P × I, X)) (ω : C(P, OrderedSimplex n))
    (hα : ∀ x, IsReady l r hlr hsep (fun t ↦ α (x, t)) (ω x)) (z : {s : I // 0 < s} × P) :
    (readyEvaluation l r hlr hsep α ω hα z : Fin n → X) =
      clipHomotopy l r hlr hsep α ω (z.1.1, z.2) :=
  rfl

variable {j₀ j₁ k₀ k₁ a₃ : I} (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃)

/-- For the clipping `clipThree` of Definition 12.12, the third coordinate of the end of the
clipping homotopy is the image of the point `a₃`: in the source, the projection of `F_1` to the
third factor is the image of `a₃` under the family. -/
lemma clipHomotopy_one_two {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (α : C(P × I, X)) (ω : C(P, OrderedSimplex 3)) (x : P) :
    clipHomotopy ![j₀, k₀, a₃] ![j₁, k₁, a₃] (clipThree_left_le_right hj hk)
      (clipThree_separated hjk hk hka) α ω (1, x) 2 = α (x, a₃) := by
  rw [clipHomotopy_one]
  exact congrArg (fun t ↦ α (x, t)) (clipThree_apply_two hj hjk hk hka (ω x))

/-- Budney and Gabai, Proposition 12.15, Case 2, interval calculation: if every pair `u < v` with
`γ u = γ v` has `v` in the green region `v ≥ g₀`, and every such pair satisfies the condition of
Case 1 on the boundary point `p` (`z ≤ k₂` and `a₃ < v`, or `a₃ ≤ z`, `y ≤ k₂` and `v < a₃`),
then `p` is ready for `γ`. In the source, Case 2 is the case where the family is the identity on
`U₁` or `U₂`, so that only intersections with `U₃` remain, which the argument of Case 1 rules out;
the reduction to the interval calculation of Case 1 is derived here. -/
theorem isReady_clipThree_of_mem_boundary_of_green {M : Type*} {k₂ g₀ : I} (hk₂ : k₁ ≤ k₂)
    (hkg : k₂ < g₀) (hga : g₀ ≤ a₃) (γ : I → M) {p : OrderedSimplex 3} (hp : p ∈ boundary 3)
    (hColored : ∀ x y, x < y → γ x = γ y → g₀ ≤ y)
    (hGreen : ∀ x y, x < y → g₀ ≤ y → γ x = γ y →
      (p.1 2 ≤ k₂ ∧ a₃ < y) ∨ (a₃ ≤ p.1 2 ∧ p.1 1 ≤ k₂ ∧ y < a₃)) :
    IsReady ![j₀, k₀, a₃] ![j₁, k₁, a₃] (clipThree_left_le_right hj hk)
      (clipThree_separated hjk hk hka) γ p := by
  intro s hs
  refine injective_comp_lineMap_clipThree_of_mem_boundary hj hjk hk hka hk₂ hkg hga γ hp hs
    (fun x y hxy he ↦ Or.inr (hColored x y hxy he)) (fun x hx y hy he ↦ ?_) hGreen
  have hxy : x < y := hx.2.trans (hjk.trans hy.1)
  exact absurd (hColored x y hxy he) (not_le.mpr (hy.2.trans_le hk₂ |>.trans hkg))

end OrderedSimplex

end unitInterval
