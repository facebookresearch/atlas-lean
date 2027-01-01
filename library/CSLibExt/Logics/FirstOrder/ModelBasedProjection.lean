/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics

/-!
# Model-based projection

A model-based projection under-approximates the existential quantifier of `∃ x, φ(x, y)` by
finitely many quantifier-free formulas over `y`, one chosen from each model of `φ`.

## Main definitions

* `Cslib.Logic.FOL.IsModelBasedProjection T φ P`: for a theory `T` and a formula `φ` whose free
  variables are among `y = (y_0, …, y_{n-1})` and `x = (x_0, …, x_{m-1})`, the map `P` is a
  model-based projection for `∃ x, φ`. It sends every model `M` of `T` and every valuation `ν` of
  `y` and `x` that satisfies `φ` in `M` to a formula over `y`. The predicate asks that `φ` and
  every value of `P` be quantifier free, that each value hold in its model under the restriction
  of its valuation to `y`, that `P` have finitely many values, and that the disjunction of its
  values be equivalent to `∃ x, φ` in every model of `T` under every valuation of `y`.

## Main results

* `Cslib.Logic.FOL.isModelBasedProjection_const`: if `φ` is quantifier free and a quantifier-free
  formula `ψ` over `y` is equivalent to `∃ x, φ` in every model of `T`, the map with the single
  value `ψ` is a model-based projection for `∃ x, φ`.

## Implementation notes

The variables `y_j` are `Sum.inl j` and the variables `x_i` are `Sum.inr i`, so that `∃ x, φ` is
Mathlib's `φ.iExs (Fin m)`; the two tuples are disjoint and consist of distinct variables by
construction. Models are Mathlib's bundled nonempty models `T.ModelType` with carriers in the
universe `max u v w`, where `u` and `v` are the universes of the symbols of the language and `w` is
a universe parameter, as in Mathlib's semantic consequence `Theory.ModelsBoundedFormula`. The
disjunction of the values of `P` holds
under a valuation `μ` when some value holds under `μ`; for a map with no values it is false.

## References

* [A. Komuravelli, A. Gurfinkel, S. Chaki, *SMT-based Model Checking for Recursive Programs*
  (§5, p. 11)][komuravelli2014smt]
-/

public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {m n : ℕ}

/-- **Model-based projection.** Let `T` be a theory and `φ` a formula whose free variables are among
`y = (y_0, …, y_{n-1})` (the variables `Sum.inl j`) and `x = (x_0, …, x_{m-1})` (the variables
`Sum.inr i`), and let `λ = ∃ x, φ`. A map `P` that sends every model `M` of `T` and every
valuation `ν` of `y` and `x` satisfying `φ` in `M` to a formula `P M ν h` over `y` is a
model-based projection for `λ` when
* `φ` is quantifier free;
* every value `P M ν h` is quantifier free;
* `P M ν h` holds in `M` under the restriction of `ν` to `y`;
* `P` has finitely many values;
* for every model `M` of `T` and every valuation `μ` of `y`, some value of `P` holds in `M` under
  `μ` exactly when `λ` does.

The models are the nonempty models of `T` whose carriers lie in the universe `max u v w`, with `u`
and `v` the universes of the symbols of the language.

Source: [A. Komuravelli, A. Gurfinkel, S. Chaki, *SMT-based Model Checking for Recursive Programs*
(§5, p. 11, the definition of model-based projection)][komuravelli2014smt]; the phrasing follows
the ATLAS roadmap page *Model-based projection*. -/
structure IsModelBasedProjection (T : L.Theory) (φ : L.Formula (Fin n ⊕ Fin m))
    (P : ∀ (M : T.ModelType.{u, v, max u v w}) (ν : Fin n ⊕ Fin m → M), φ.Realize ν →
      L.Formula (Fin n)) : Prop where
  /-- The formula `φ` is quantifier free. -/
  isQF_formula : φ.IsQF
  /-- Every value of `P` is quantifier free. -/
  isQF : ∀ M ν h, (P M ν h).IsQF
  /-- Every value of `P` holds in its model under the restriction of its valuation to `y`. -/
  realize : ∀ M ν h, (P M ν h).Realize (ν ∘ Sum.inl)
  /-- The map `P` has finitely many values. -/
  finite_range : {ψ | ∃ M ν h, P M ν h = ψ}.Finite
  /-- In every model of `T`, under every valuation `μ` of `y`, some value of `P` holds exactly when
  `∃ x, φ` holds. -/
  exists_realize_iff : ∀ (M : T.ModelType.{u, v, max u v w}) (μ : Fin n → M),
    (∃ M' ν h, (P M' ν h).Realize μ) ↔ (φ.iExs (Fin m)).Realize μ

/-- **Quantifier elimination gives a model-based projection.** Let `φ` be a quantifier-free
formula with free variables among `y` (the variables `Sum.inl j`) and `x` (the variables
`Sum.inr i`). If a quantifier-free formula `ψ` over `y` is equivalent to `∃ x, φ` in every model of
`T` (with carrier in the universe `max u v w`) under every valuation of `y`, then the map with the
single value `ψ` is a model-based projection for `∃ x, φ`.

Source: [A. Komuravelli, A. Gurfinkel, S. Chaki, *SMT-based Model Checking for Recursive Programs*
(§5, p. 11, the remark after the definition)][komuravelli2014smt]; the proof is derived here. -/
theorem isModelBasedProjection_const (T : L.Theory) {φ : L.Formula (Fin n ⊕ Fin m)}
    (hφ : φ.IsQF) {ψ : L.Formula (Fin n)} (hψ : ψ.IsQF)
    (h : ∀ (M : T.ModelType.{u, v, max u v w}) (μ : Fin n → M),
      ψ.Realize μ ↔ (φ.iExs (Fin m)).Realize μ) :
    IsModelBasedProjection.{u, v, w} T φ (fun _ _ _ => ψ) where
  isQF_formula := hφ
  isQF _ _ _ := hψ
  realize M ν hν := (h M (ν ∘ Sum.inl)).2 <| Formula.realize_iExs.2
    ⟨ν ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
  finite_range := (Set.finite_singleton ψ).subset fun _ ⟨_, _, _, hψ'⟩ => hψ'.symm
  exists_realize_iff M μ := by
    constructor
    · rintro ⟨_, _, _, hr⟩
      exact (h M μ).1 hr
    · intro hr
      obtain ⟨i, hi⟩ := Formula.realize_iExs.1 hr
      exact ⟨M, Sum.elim μ i, hi, (h M μ).2 hr⟩

end Cslib.Logic.FOL
