/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Finite.List

/-!
# Walks and weights for branching populations under power-law mutation rates

Brouard's model of a supercritical cell population: traits are the vertices of a directed graph
`(V, E)` with wild type `wt`, a cell of trait `v` divides at rate `α(v)` and dies at rate `β(v)`,
and at a division each daughter independently mutates along an edge `(v, u)` with probability
`μ^{(n)}(v, u)`, where `n^{ℓ(v, u)} μ^{(n)}(v, u) → μ(v, u)`. This file holds the walk
combinatorics behind the first-order asymptotics of the mutant subpopulations and the objects
needed to state those asymptotics.

## Walks and weights

* `Landscape`: the trait graph with labels `ℓ`, rates `α`, `β` and limiting mutation
  coefficients `μ`; `Landscape.growth` is `λ = α - β`.
* `Landscape.walksTo v`: the walks `P(v)` from the wild type to `v`, as lists of traits.
* `Landscape.walkLength`, `Landscape.neutralCount`, `Landscape.neutralWeight`,
  `Landscape.deleteriousWeight`, `Landscape.neutralTimes`: the length `t(γ)`, the number
  `θ(γ)` of neutral heads, the weights `w_neut(γ)` and `w_del(γ)`, and the appearance times
  `t_γ(σ_i)` of the neutral heads.
* `iteratedIntegral`, `Landscape.timeFactor`, `Landscape.walkWeight`: the multiple integral
  `I_γ(t)` and the weight `w_γ(t) = w_del(γ) w_neut(γ) I_γ(t)`.
* `Landscape.minLength`, `Landscape.maxNeutral`, `Landscape.admissibleWalks`,
  `Landscape.admissibleWeight`: `t(v)`, `θ(v)`, the admissible walks `A(v)` and the sum
  `∑_{γ ∈ A(v)} w_γ(t)`.

## The process and the limit objects

* `Landscape.eventRate`, `eventSucc`, `Landscape.processLaw`: the branching process with
  mutation as an event jump–hold chain on cell counts `V → ℕ`, started from one wild-type cell.
* `Landscape.wildTypeOnly`, `wLaw`: the one-type landscape of the wild type and the law
  `Ber(p) ⊗ Exp(p)` of the limit `W`.
* `Landscape.timeScale`, `Landscape.stochExponent`, `Landscape.wildTypeHitting`,
  `Landscape.totalHitting`, `Landscape.sizeScale`, `Landscape.exponentLimit`, `pathRateMax`,
  `pathDelay`, `pathExponentLimit`, `pathLandscape`: time scales, stochastic exponents, the
  normalization of the sizes and the deterministic limits of the exponents.
* `Landscape.IsPowerLawModel`: the standing assumptions on the graph, the rates and the
  mutation probabilities.

## Main results

* `Landscape.walkWeight_append_of_lt`, `Landscape.walkWeight_append_of_eq`: for a nonempty list
  `γ` with last trait `v(k)` and a trait `u` with `λ(u) < λ(wt)`, the weight of `γ ++ [u]` is
  `2 α(v(k)) μ(v(k), u) / (λ(wt) - λ(u))` times that of `γ`; when `λ(u) = λ(wt)` it is
  `2 α(v(k)) μ(v(k), u) / λ(wt)` times the integral of the weight of `γ` from the length `T` of
  `γ ++ [u]` to `t ∨ T`.
* `Landscape.minLength_isLeast`: on a finite type of traits whose edges carry positive labels,
  the minimal length `t(v)` of a trait `v` reached by some walk from `wt` is attained.
* `Landscape.admissibleWalks_finite`, `Landscape.admissibleWalks_nonempty`,
  `Landscape.neutralCount_le_maxNeutral`: under the same hypotheses `A(v)` is finite, it is
  nonempty when some walk reaches `v`, and `θ(v)` bounds the neutral heads of every walk from
  `wt` to `v` of length `t(v)`.
* `pathExponentLimit_eq_of_le`: for growth rates `g` with `g 0 > 0` and `g j ≤ g 0` for
  `j ≤ i`, the path limit of the exponents is `g(0) (t - ∑_{j < i} ℓ(j))_+`.

The limit theorems are stated in
`WantedExt.Biology.CancerGenomics.SupercriticalPowerLawMutantsWanted`.

## Conventions

Walks are lists `[v(0), …, v(k)]` of traits, and neutral heads are counted by position. The
clamp `max 0` in `Landscape.eventRate`, the real infimum `sInf ∅ = 0`, the natural supremum
`sSup ∅ = 0`, `Real.log 0 = 0` and `finsum` over an infinite set (`0`) fix the values outside
the standing assumptions.

## References

* V. Brouard, *Genetic composition of supercritical branching populations under power law
  mutation rates*, Ann. Appl. Probab. 35 (2025), 3717–3772,
  <https://doi.org/10.1214/25-aap2160>; numbering of arXiv:2309.12055v3: Section 1 (model and
  transition rates), Definition 2.3 and equation (2.3), Definition 2.5, Theorems 2.7 and 2.9,
  Corollaries 2.10 and 2.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

namespace Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants

variable {V : Type*}

/-- **Mutation landscape.** The parameters of the model on a type of traits `V`: the wild type
`wt` (the trait `0` of the source), the edge relation `adj` of the graph `(V, E)` (`adj v u`
means `(v, u) ∈ E`), the labels `label v u = ℓ(v, u)`, the division rates `birth v = α(v)`,
the death rates `death v = β(v)` and the limiting mutation coefficients
`mutCoeff v u = μ(v, u)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
structure Landscape (V : Type*) where
  /-- The wild type. -/
  wt : V
  /-- The edges of the trait graph. -/
  adj : V → V → Prop
  /-- The edge labels `ℓ(v, u)`. -/
  label : V → V → ℝ
  /-- The division rates `α(v)`. -/
  birth : V → ℝ
  /-- The death rates `β(v)`. -/
  death : V → ℝ
  /-- The limiting mutation coefficients `μ(v, u)`. -/
  mutCoeff : V → V → ℝ

namespace Landscape

/-- **Growth rate.** `λ(v) = α(v) - β(v)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
def growth (L : Landscape V) (v : V) : ℝ :=
  L.birth v - L.death v

/-- **Walks from the wild type.** `P(v)`: the lists `γ = [v(0), …, v(k)]` with `v(0) = wt`,
`v(k) = v` and `adj (v(i)) (v(i + 1))` for every `i < k`; `[wt]` is the walk with no edge.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definitions 2.3 and 2.5. -/
def walksTo (L : Landscape V) (v : V) : Set (List V) :=
  {γ | γ.head? = some L.wt ∧ γ.getLast? = some v ∧ γ.IsChain L.adj}

/-- **Length of a walk.** For `γ = [v(0), …, v(k)]`, `t(γ) = ∑_{i < k} ℓ(v(i), v(i + 1))`;
it is `0` for lists with fewer than two traits.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
def walkLength (L : Landscape V) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => L.label a b + walkLength L (b :: l)

/-- **Number of neutral heads.** For `γ = [v(0), …, v(k)]`, `θ(γ)` is the number of positions
`1 ≤ i ≤ k` with `λ(v(i)) = λ(wt)`, a trait visited twice being counted twice.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def neutralCount (L : Landscape V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | _ :: b :: l => (if L.growth b = L.growth L.wt then 1 else 0) + neutralCount L (b :: l)

/-- **Neutral weight.** For `γ = [v(0), …, v(k)]`,
`w_neut(γ) = ∏ 2 α(v(i - 1)) μ(v(i - 1), v(i)) / λ(wt)` over the positions `1 ≤ i ≤ k` with
`λ(v(i)) = λ(wt)`; the empty product is `1`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def neutralWeight (L : Landscape V) : List V → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: l =>
    (if L.growth b = L.growth L.wt then 2 * L.birth a * L.mutCoeff a b / L.growth L.wt
      else 1) * neutralWeight L (b :: l)

/-- **Deleterious weight.** For `γ = [v(0), …, v(k)]`,
`w_del(γ) = ∏ 2 α(v(i - 1)) μ(v(i - 1), v(i)) / (λ(wt) - λ(v(i)))` over the positions
`1 ≤ i ≤ k` with `λ(v(i)) < λ(wt)`; the empty product is `1`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def deleteriousWeight (L : Landscape V) : List V → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: l =>
    (if L.growth b < L.growth L.wt then
        2 * L.birth a * L.mutCoeff a b / (L.growth L.wt - L.growth b)
      else 1) * deleteriousWeight L (b :: l)

/-- **Appearance times of the neutral heads.** For `γ = [v(0), …, v(k)]` and an offset `s`,
`neutralTimes s γ` lists, in the order of the positions, the numbers `s + t_γ(i)` over the
positions `1 ≤ i ≤ k` with `λ(v(i)) = λ(wt)`, where `t_γ(i) = ∑_{j < i} ℓ(v(j), v(j + 1))`.
With `s = 0` these are the times `t_γ(σ_1), …, t_γ(σ_θ)` of the source.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def neutralTimes (L : Landscape V) : ℝ → List V → List ℝ
  | _, [] => []
  | _, [_] => []
  | s, a :: b :: l =>
    (if L.growth b = L.growth L.wt then [s + L.label a b] else []) ++
      neutralTimes L (s + L.label a b) (b :: l)

end Landscape

/-- **Iterated integral over ordered times.** For a list of reals and a time `t`,
`iteratedIntegral [] t = 1` and, for a list `a :: as`, the value at `t` is
`∫ u in a..max t a, iteratedIntegral as u`. For `[a_m, …, a_1]` this is
`∫_{a_m}^{t ∨ a_m} ∫_{a_{m-1}}^{u_1 ∨ a_{m-1}} ⋯ ∫_{a_1}^{u_{m-1} ∨ a_1} du_m ⋯ du_1`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def iteratedIntegral : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: as, t => ∫ u in a..max t a, iteratedIntegral as u

namespace Landscape

/-- **Time factor of a walk.** `I_γ(t) = iteratedIntegral (neutralTimes 0 γ).reverse t`: with
`a_i = t_γ(σ_i)` the appearance time of the `i`-th neutral head,
`I_γ(t) = ∫_{a_θ}^{t ∨ a_θ} ∫_{a_{θ-1}}^{u_1 ∨ a_{θ-1}} ⋯ ∫_{a_1}^{u_{θ-1} ∨ a_1} du_θ ⋯ du_1`,
and `I_γ(t) = 1` when `γ` has no neutral head.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
noncomputable def timeFactor (L : Landscape V) (γ : List V) (t : ℝ) : ℝ :=
  iteratedIntegral (L.neutralTimes 0 γ).reverse t

/-- **Weight of a walk.** `w_γ(t) = w_del(γ) w_neut(γ) I_γ(t)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3, equation (2.3). -/
noncomputable def walkWeight (L : Landscape V) (γ : List V) (t : ℝ) : ℝ :=
  L.deleteriousWeight γ * L.neutralWeight γ * L.timeFactor γ t

/-- **Minimal length.** `t(v) = sInf {t(γ) | γ ∈ P(v)}`, a real infimum (`0` when no walk
from `wt` reaches `v`, by `sInf ∅ = 0`).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
noncomputable def minLength (L : Landscape V) (v : V) : ℝ :=
  sInf (L.walkLength '' L.walksTo v)

/-- **Maximal number of neutral heads on minimal walks.**
`θ(v) = sSup {θ(γ) | γ ∈ P(v), t(γ) = t(v)}`, a supremum in `ℕ` (`0` when the set is empty or
unbounded).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
noncomputable def maxNeutral (L : Landscape V) (v : V) : ℕ :=
  sSup (L.neutralCount '' {γ | γ ∈ L.walksTo v ∧ L.walkLength γ = L.minLength v})

/-- **Admissible walks.** `A(v) = {γ ∈ P(v) | t(γ) = t(v), θ(γ) = θ(v)}`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
def admissibleWalks (L : Landscape V) (v : V) : Set (List V) :=
  {γ | γ ∈ L.walksTo v ∧ L.walkLength γ = L.minLength v ∧ L.neutralCount γ = L.maxNeutral v}

/-- **First-order constant.** `∑_{γ ∈ A(v)} w_γ(t)`, a `finsum` (`0` when `A(v)` is
infinite).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Theorem 2.7. -/
noncomputable def admissibleWeight (L : Landscape V) (v : V) (t : ℝ) : ℝ :=
  ∑ᶠ γ ∈ L.admissibleWalks v, L.walkWeight γ t

/-! ### Appending a trait to a walk -/

variable (L : Landscape V)

/-- **Length of an extended walk.** For a nonempty list `γ` with last trait `v(k)` and a trait
`u`, `t(γ ++ [u]) = t(γ) + ℓ(v(k), u)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem walkLength_append_singleton {γ : List V} (hγ : γ ≠ []) (u : V) :
    L.walkLength (γ ++ [u]) = L.walkLength γ + L.label (γ.getLast hγ) u := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a l ih =>
    cases l with
    | nil => simp [walkLength]
    | cons b l =>
      have h := ih (List.cons_ne_nil b l)
      simp only [List.cons_append, walkLength, List.getLast_cons_cons] at h ⊢
      rw [h]
      ring

/-- **Neutral heads of an extended walk.** For a nonempty list `γ`, a trait `u` and an offset
`s`, the appearance times of `γ ++ [u]` are those of `γ` followed by `s + t(γ ++ [u])` when
`λ(u) = λ(wt)`, and those of `γ` otherwise.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem neutralTimes_append_singleton {γ : List V} (hγ : γ ≠ []) (u : V) (s : ℝ) :
    L.neutralTimes s (γ ++ [u]) = L.neutralTimes s γ ++
      (if L.growth u = L.growth L.wt then [s + L.walkLength (γ ++ [u])] else []) := by
  induction γ generalizing s with
  | nil => exact absurd rfl hγ
  | cons a l ih =>
    cases l with
    | nil => simp [neutralTimes, walkLength]
    | cons b l =>
      have h := ih (List.cons_ne_nil b l) (s + L.label a b)
      simp only [List.cons_append, neutralTimes, walkLength] at h ⊢
      rw [h, List.append_assoc, add_assoc]

/-- **Neutral weight of an extended walk.** For a nonempty list `γ` with last trait `v(k)` and
a trait `u`, `w_neut(γ ++ [u])` is `w_neut(γ)` times `2 α(v(k)) μ(v(k), u) / λ(wt)` when
`λ(u) = λ(wt)`, and `w_neut(γ)` otherwise.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem neutralWeight_append_singleton {γ : List V} (hγ : γ ≠ []) (u : V) :
    L.neutralWeight (γ ++ [u]) = L.neutralWeight γ *
      (if L.growth u = L.growth L.wt then
        2 * L.birth (γ.getLast hγ) * L.mutCoeff (γ.getLast hγ) u / L.growth L.wt else 1) := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a l ih =>
    cases l with
    | nil => simp [neutralWeight]
    | cons b l =>
      have h := ih (List.cons_ne_nil b l)
      simp only [List.cons_append, neutralWeight, List.getLast_cons_cons] at h ⊢
      rw [h]
      ring

/-- **Deleterious weight of an extended walk.** For a nonempty list `γ` with last trait `v(k)`
and a trait `u`, `w_del(γ ++ [u])` is `w_del(γ)` times
`2 α(v(k)) μ(v(k), u) / (λ(wt) - λ(u))` when `λ(u) < λ(wt)`, and `w_del(γ)` otherwise.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem deleteriousWeight_append_singleton {γ : List V} (hγ : γ ≠ []) (u : V) :
    L.deleteriousWeight (γ ++ [u]) = L.deleteriousWeight γ *
      (if L.growth u < L.growth L.wt then
        2 * L.birth (γ.getLast hγ) * L.mutCoeff (γ.getLast hγ) u /
          (L.growth L.wt - L.growth u) else 1) := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a l ih =>
    cases l with
    | nil => simp [deleteriousWeight]
    | cons b l =>
      have h := ih (List.cons_ne_nil b l)
      simp only [List.cons_append, deleteriousWeight, List.getLast_cons_cons] at h ⊢
      rw [h]
      ring

/-- **Time factor after a neutral trait.** For a nonempty list `γ` and a trait `u` with
`λ(u) = λ(wt)`, writing `T = t(γ ++ [u])`, `I_{γ ++ [u]}(t) = ∫_T^{t ∨ T} I_γ(s) ds`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem timeFactor_append_of_eq {γ : List V} (hγ : γ ≠ []) {u : V}
    (hu : L.growth u = L.growth L.wt) (t : ℝ) :
    L.timeFactor (γ ++ [u]) t =
      ∫ s in L.walkLength (γ ++ [u])..max t (L.walkLength (γ ++ [u])), L.timeFactor γ s := by
  simp only [timeFactor]
  rw [L.neutralTimes_append_singleton hγ u, ite_eq_left hu, zero_add, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  rfl

/-- **Time factor after a non-neutral trait.** For a nonempty list `γ` and a trait `u` with
`λ(u) ≠ λ(wt)`, `I_{γ ++ [u]} = I_γ`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem timeFactor_append_of_ne {γ : List V} (hγ : γ ≠ []) {u : V}
    (hu : L.growth u ≠ L.growth L.wt) (t : ℝ) :
    L.timeFactor (γ ++ [u]) t = L.timeFactor γ t := by
  simp only [timeFactor]
  rw [L.neutralTimes_append_singleton hγ u, ite_eq_right hu, List.append_nil]

/-- **Weight after a deleterious trait.** For a nonempty list `γ` with last trait `v(k)` and a
trait `u` with `λ(u) < λ(wt)`,
`w_{γ ++ [u]}(t) = 2 α(v(k)) μ(v(k), u) w_γ(t) / (λ(wt) - λ(u))`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3, equation (2.3). -/
theorem walkWeight_append_of_lt {γ : List V} (hγ : γ ≠ []) {u : V}
    (hu : L.growth u < L.growth L.wt) (t : ℝ) :
    L.walkWeight (γ ++ [u]) t = 2 * L.birth (γ.getLast hγ) * L.mutCoeff (γ.getLast hγ) u *
      (L.walkWeight γ t / (L.growth L.wt - L.growth u)) := by
  have hne : L.growth u ≠ L.growth L.wt := ne_of_lt hu
  simp only [walkWeight]
  rw [L.deleteriousWeight_append_singleton hγ u, L.neutralWeight_append_singleton hγ u,
    L.timeFactor_append_of_ne hγ hne, ite_eq_left hu, ite_eq_right hne]
  ring

/-- **Weight after a neutral trait.** For a nonempty list `γ` with last trait `v(k)` and a
trait `u` with `λ(u) = λ(wt)`, writing `T = t(γ ++ [u])`,
`w_{γ ++ [u]}(t) = 2 α(v(k)) μ(v(k), u) (∫_T^{t ∨ T} w_γ(s) ds) / λ(wt)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3, equation (2.3). -/
theorem walkWeight_append_of_eq {γ : List V} (hγ : γ ≠ []) {u : V}
    (hu : L.growth u = L.growth L.wt) (t : ℝ) :
    L.walkWeight (γ ++ [u]) t = 2 * L.birth (γ.getLast hγ) * L.mutCoeff (γ.getLast hγ) u *
      ((∫ s in L.walkLength (γ ++ [u])..max t (L.walkLength (γ ++ [u])), L.walkWeight γ s) /
        L.growth L.wt) := by
  have hlt : ¬ L.growth u < L.growth L.wt := by rw [hu]; exact lt_irrefl _
  simp only [walkWeight]
  rw [L.deleteriousWeight_append_singleton hγ u, L.neutralWeight_append_singleton hγ u,
    L.timeFactor_append_of_eq hγ hu, ite_eq_right hlt, ite_eq_left hu,
    intervalIntegral.integral_const_mul]
  ring

/-! ### Minimal walks on a finite graph -/

/-- **A positive lower bound for the labels.** On a finite type of traits whose edges carry
positive labels, some `c > 0` is at most every edge label.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
theorem exists_pos_le_label [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u) :
    ∃ c > 0, ∀ v u, L.adj v u → c ≤ L.label v u := by
  classical
  have := Fintype.ofFinite V
  by_cases h : ∃ q : V × V, L.adj q.1 q.2
  · obtain ⟨q, hq, hmin⟩ :=
      (Finset.univ.filter (fun q : V × V => L.adj q.1 q.2)).exists_min_image
        (fun q => L.label q.1 q.2) (by obtain ⟨q, hq⟩ := h; exact ⟨q, by simpa using hq⟩)
    exact ⟨L.label q.1 q.2, hpos _ _ (by simpa using hq),
      fun v u hvu => hmin (v, u) (by simpa using hvu)⟩
  · simp only [not_exists] at h
    exact ⟨1, one_pos, fun v u hvu => absurd hvu (h (v, u))⟩

/-- **Lengths grow with the number of edges.** If every edge label is at least `c`, a list
`γ` whose consecutive traits are joined by edges has `c (|γ| - 1) ≤ t(γ)`, where `|γ| - 1` is
its number of edges (`0` for the empty list).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.3. -/
theorem mul_length_le_walkLength {c : ℝ} (hc : ∀ v u, L.adj v u → c ≤ L.label v u)
    (γ : List V) (hγ : γ.IsChain L.adj) : c * ((γ.length - 1 : ℕ) : ℝ) ≤ L.walkLength γ := by
  induction γ with
  | nil => simp [walkLength]
  | cons a l ih =>
    cases l with
    | nil => simp [walkLength]
    | cons b l =>
      rw [List.isChain_cons_cons] at hγ
      have h1 := ih hγ.2
      have h2 := hc a b hγ.1
      simp only [walkLength, List.length_cons, Nat.add_sub_cancel] at h1 ⊢
      push_cast at h1 ⊢
      have h3 : c * ((l.length : ℝ) + 1) = c * l.length + c := by ring
      linarith

/-- **Finitely many short walks.** On a finite type of traits whose edges carry positive
labels, for every trait `v` and bound `T` only finitely many walks from `wt` to `v` have length
at most `T`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem finite_walksTo_walkLength_le [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u)
    (v : V) (T : ℝ) : {γ | γ ∈ L.walksTo v ∧ L.walkLength γ ≤ T}.Finite := by
  obtain ⟨c, hc, hcle⟩ := L.exists_pos_le_label hpos
  refine (List.finite_length_le V (⌈T / c⌉₊ + 1)).subset ?_
  rintro γ ⟨⟨-, -, hch⟩, hT⟩
  have h := L.mul_length_le_walkLength hcle γ hch
  have h1 : ((γ.length - 1 : ℕ) : ℝ) ≤ T / c := by
    rw [le_div_iff₀ hc]
    linarith [mul_comm c ((γ.length - 1 : ℕ) : ℝ)]
  have h2 : γ.length - 1 ≤ ⌈T / c⌉₊ := by
    have := h1.trans (Nat.le_ceil (T / c))
    exact_mod_cast this
  change γ.length ≤ ⌈T / c⌉₊ + 1
  omega

/-- **The minimal length is attained.** On a finite type of traits whose edges carry positive
labels, if some walk leads from `wt` to `v`, then `t(v)` is the least length of a walk from
`wt` to `v`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem minLength_isLeast [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u) {v : V}
    (hv : (L.walksTo v).Nonempty) : IsLeast (L.walkLength '' L.walksTo v) (L.minLength v) := by
  obtain ⟨γ₀, hγ₀⟩ := hv
  obtain ⟨γ₁, ⟨hγ₁, hle₁⟩, hmin⟩ :=
    Set.exists_min_image {γ | γ ∈ L.walksTo v ∧ L.walkLength γ ≤ L.walkLength γ₀}
      L.walkLength (L.finite_walksTo_walkLength_le hpos v _) ⟨γ₀, hγ₀, le_rfl⟩
  have hleast : IsLeast (L.walkLength '' L.walksTo v) (L.walkLength γ₁) := by
    refine ⟨⟨γ₁, hγ₁, rfl⟩, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    by_cases h : L.walkLength γ ≤ L.walkLength γ₀
    · exact hmin γ ⟨hγ, h⟩
    · exact hle₁.trans (not_le.mp h).le
  rw [minLength, hleast.csInf_eq]
  exact hleast

/-- **Minimal walks are finitely many.** On a finite type of traits whose edges carry positive
labels, the walks from `wt` to `v` of length `t(v)` form a finite set.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem finite_minimalWalks [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u) (v : V) :
    {γ | γ ∈ L.walksTo v ∧ L.walkLength γ = L.minLength v}.Finite :=
  (L.finite_walksTo_walkLength_le hpos v (L.minLength v)).subset
    fun _ ⟨hγ, h⟩ => ⟨hγ, h.le⟩

/-- **`θ(v)` bounds every minimal walk.** On a finite type of traits whose edges carry positive
labels, every walk from `wt` to `v` of length `t(v)` has at most `θ(v)` neutral heads.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem neutralCount_le_maxNeutral [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u)
    {v : V} {γ : List V} (hγ : γ ∈ L.walksTo v) (hlen : L.walkLength γ = L.minLength v) :
    L.neutralCount γ ≤ L.maxNeutral v :=
  le_csSup ((L.finite_minimalWalks hpos v).image _).bddAbove ⟨γ, ⟨hγ, hlen⟩, rfl⟩

/-- **Admissible walks are finitely many.** On a finite type of traits whose edges carry
positive labels, `A(v)` is finite for every trait `v`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem admissibleWalks_finite [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u)
    (v : V) : (L.admissibleWalks v).Finite :=
  (L.finite_minimalWalks hpos v).subset fun _ ⟨hγ, h, _⟩ => ⟨hγ, h⟩

/-- **Admissible walks exist.** On a finite type of traits whose edges carry positive labels,
if some walk leads from `wt` to `v`, then `A(v)` is nonempty.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 2.5. -/
theorem admissibleWalks_nonempty [Finite V] (hpos : ∀ v u, L.adj v u → 0 < L.label v u)
    {v : V} (hv : (L.walksTo v).Nonempty) : (L.admissibleWalks v).Nonempty := by
  obtain ⟨γ, hγ, hlen⟩ := (L.minLength_isLeast hpos hv).1
  have hne : (L.neutralCount ''
      {γ | γ ∈ L.walksTo v ∧ L.walkLength γ = L.minLength v}).Nonempty :=
    ⟨_, γ, ⟨hγ, hlen⟩, rfl⟩
  obtain ⟨γ', ⟨hγ', hlen'⟩, hθ⟩ :=
    Nat.sSup_mem hne ((L.finite_minimalWalks hpos v).image _).bddAbove
  exact ⟨γ', hγ', hlen', hθ⟩

/-! ### The branching process -/

open Classical in
/-- **Daughter outcome probabilities.** For mutation probabilities `p : V → V → ℝ` (the kernel
`μ^{(n)}` at one value of `n`), a daughter of a trait-`v` cell mutates to `u` (outcome
`some u`) with probability `p v u` when `adj v u` and `0` otherwise, and keeps the trait `v`
(outcome `none`) with probability `1 - ∑_{u : adj v u} p v u`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
noncomputable def daughterProb [Fintype V] (p : V → V → ℝ) (v : V) : Option V → ℝ
  | none => 1 - ∑ u ∈ Finset.univ.filter (fun u => L.adj v u), p v u
  | some u => if L.adj v u then p v u else 0

end Landscape

/-- **Events of the branching process.** `Sum.inl v` is the death of a cell of trait `v`;
`Sum.inr (v, a, b)` is the division of a cell of trait `v` into two daughters with ordered
outcomes `a` and `b`, where `none` keeps the trait `v` and `some u` is a mutation to `u`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
abbrev Event (V : Type*) := V ⊕ (V × Option V × Option V)

/-- **Successor of an event.** On cell counts `z : V → ℕ`, the death of a trait-`v` cell gives
`z - δ_v` and the division of a trait-`v` cell with outcomes `(a, b)` gives
`z - δ_v + δ_{a.getD v} + δ_{b.getD v}`, where `δ_u = Pi.single u 1` and the subtraction is
truncated in `ℕ`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
def eventSucc [DecidableEq V] : Event V → (V → ℕ) → V → ℕ
  | .inl v, z => z - Pi.single v 1
  | .inr (v, a, b), z => z - Pi.single v 1 + Pi.single (a.getD v) 1 + Pi.single (b.getD v) 1

namespace Landscape

variable (L : Landscape V)

/-- **Event rates.** For mutation probabilities `p` and cell counts `z : V → ℕ`, the death of a
trait-`v` cell has rate `max 0 (z v β(v))` and the division of a trait-`v` cell with outcomes
`(a, b)` has rate `max 0 (z v α(v) q(a) q(b))`, where `q = L.daughterProb p v`; `max 0`
replaces a negative product by `0`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1
(transition rates). -/
noncomputable def eventRate [Fintype V] (p : V → V → ℝ) : Event V → (V → ℕ) → ℝ
  | .inl v, z => max 0 ((z v : ℝ) * L.death v)
  | .inr (v, a, b), z =>
    max 0 ((z v : ℝ) * L.birth v * L.daughterProb p v a * L.daughterProb p v b)

/-- **Event rates are nonnegative.** Every event rate `L.eventRate p e z` is at least `0`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
theorem eventRate_nonneg [Fintype V] (p : V → V → ℝ) (e : Event V) (z : V → ℕ) :
    0 ≤ L.eventRate p e z := by
  rcases e with v | ⟨v, a, b⟩ <;> exact le_max_left _ _

/-- **Law of the branching process.** For mutation probabilities `p`, the law on paths
`ℝ → V → ℕ` (product σ-algebra) of the event jump–hold chain with rates `L.eventRate p` and
successors `eventSucc`, started from one wild-type cell `Pi.single wt 1`: the image of
`JumpHold.inputMeasure (EventJumpHold.jumpPMF (L.eventRate p) eventSucc _)` under
`ω ↦ (s ↦ JumpHold.path (EventJumpHold.holdRate (L.eventRate p)) (Pi.single wt 1) ω s)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1. -/
noncomputable def processLaw [Fintype V] [DecidableEq V] (p : V → V → ℝ) :
    Measure (ℝ → V → ℕ) :=
  (JumpHold.inputMeasure
      (EventJumpHold.jumpPMF (L.eventRate p) eventSucc (L.eventRate_nonneg p))).map
    fun ω s => JumpHold.path (EventJumpHold.holdRate (L.eventRate p)) (Pi.single L.wt 1) ω s

/-- **One-type landscape of the wild type.** The landscape on `Unit` with no edge, division
rate `α(wt)`, death rate `β(wt)`, and labels and coefficients `0`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Definition 4.2. -/
def wildTypeOnly : Landscape Unit where
  wt := ()
  adj _ _ := False
  label _ _ := 0
  birth _ := L.birth L.wt
  death _ := L.death L.wt
  mutCoeff _ _ := 0

/-- **Deterministic time scale.** `𝔱^{(n)}_t = t log n / λ(wt)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
equation (1.4). -/
noncomputable def timeScale (n : ℕ) (t : ℝ) : ℝ :=
  t * Real.log n / L.growth L.wt

/-- **Stochastic exponent.** For a path `Z : ℝ → V → ℕ`,
`X^{(n)}_v(t) = λ(wt) log⁺ Z_v(𝔱^{(n)}_t) / log n`, with `log⁺ x = max 0 (log x)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
equation (1.6). -/
noncomputable def stochExponent (n : ℕ) (Z : ℝ → V → ℕ) (v : V) (t : ℝ) : ℝ :=
  L.growth L.wt * max 0 (Real.log (Z (L.timeScale n t) v)) / Real.log n

/-- **Hitting time of the wild type.** For a path `Z`,
`η^{(n)}_t = sInf {u ≥ 0 | n^t ≤ Z_wt(u)}`, a real infimum (`0` when the level is never
reached, by `sInf ∅ = 0`).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1
(stopping times). -/
noncomputable def wildTypeHitting (n : ℕ) (Z : ℝ → V → ℕ) (t : ℝ) : ℝ :=
  sInf {u | 0 ≤ u ∧ (n : ℝ) ^ t ≤ Z u L.wt}

/-- **Size normalization.** `n^{t - t(v)} log^{θ(v)} n e^{λ(wt) s}`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Theorem 2.7, equation (2.4). -/
noncomputable def sizeScale (v : V) (n : ℕ) (t s : ℝ) : ℝ :=
  (n : ℝ) ^ (t - L.minLength v) * Real.log n ^ L.maxNeutral v * Real.exp (L.growth L.wt * s)

/-- **Exponent limit under non-increasing growth rates.** `x_v(t) = λ(wt) (t - t(v))_+`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollary 2.12. -/
noncomputable def exponentLimit (v : V) (t : ℝ) : ℝ :=
  L.growth L.wt * max 0 (t - L.minLength v)

open Classical in
/-- **Standing assumptions.** For a landscape `L` on a finite type of traits and mutation
probabilities `p : ℕ → V → V → ℝ` (`p n = μ^{(n)}`): no edge from a trait to itself, every
trait is the end of a walk from `wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`,
`λ(wt) > 0`, `p n v u ≥ 0` on edges, `∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and
`n^{ℓ(v, u)} p n v u → μ(v, u)` as `n → ∞` for every edge. The source allows `μ(v, u) = 0`; the
condition `μ(v, u) > 0` is added here.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1
and equation (1.1). -/
structure IsPowerLawModel [Fintype V] (p : ℕ → V → V → ℝ) : Prop where
  /-- No edge from a trait to itself. -/
  loopless : ∀ v, ¬ L.adj v v
  /-- Every trait is the end of a walk from the wild type. -/
  reachable : ∀ v, (L.walksTo v).Nonempty
  /-- Edge labels are positive. -/
  label_pos : ∀ v u, L.adj v u → 0 < L.label v u
  /-- Division rates are nonnegative. -/
  birth_nonneg : ∀ v, 0 ≤ L.birth v
  /-- Death rates are nonnegative. -/
  death_nonneg : ∀ v, 0 ≤ L.death v
  /-- The wild type has positive growth rate. -/
  growth_wt_pos : 0 < L.growth L.wt
  /-- Mutation probabilities are nonnegative on edges. -/
  prob_nonneg : ∀ n v u, L.adj v u → 0 ≤ p n v u
  /-- The total mutation probability of a daughter is at most `1`. -/
  prob_sum_le : ∀ n v, ∑ u ∈ Finset.univ.filter (fun u => L.adj v u), p n v u ≤ 1
  /-- The limiting coefficients are positive on edges. -/
  coeff_pos : ∀ v u, L.adj v u → 0 < L.mutCoeff v u
  /-- The power-law regime `n^{ℓ(v, u)} p n v u → μ(v, u)`. -/
  tendsto_scaled : ∀ v u, L.adj v u →
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ L.label v u * p n v u) Filter.atTop
      (nhds (L.mutCoeff v u))

end Landscape

/-- **Hitting time of the total population.** For a path `Z` on a finite type of traits,
`σ^{(n)}_t = sInf {u ≥ 0 | n^t ≤ ∑_v Z_v(u)}`, a real infimum (`0` when the level is never
reached, by `sInf ∅ = 0`).

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1
(stopping times). -/
noncomputable def totalHitting [Fintype V] (n : ℕ) (Z : ℝ → V → ℕ) (t : ℝ) : ℝ :=
  sInf {u | 0 ≤ u ∧ (n : ℝ) ^ t ≤ ∑ v, (Z u v : ℝ)}

/-- **Law of the martingale limit.** `wLaw p = (1 - p) δ_0 + p Exp(p)`, with weights
`ENNReal.ofReal (1 - p)` and `ENNReal.ofReal p`: the law written `Ber(p) ⊗ Exp(p)` in the
source, where `p = λ(wt) / α(wt)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Theorem 2.7. -/
noncomputable def wLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • expMeasure p

/-- **Running maximal growth rate on a path.** For growth rates `g : ℕ → ℝ` of the traits
`0, 1, 2, …`, `λ_max(i) = max_{j ≤ i} g j`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollary 2.10. -/
noncomputable def pathRateMax (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Finset.range (i + 1)).sup' ⟨0, by simp⟩ g

/-- **Birth delay on a path.** For labels `ℓ : ℕ → ℝ` of the edges `(j, j + 1)` and growth
rates `g`, `t̃(i) = ∑_{j < i} ℓ(j) g(0) / λ_max(j)`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollary 2.10. -/
noncomputable def pathDelay (ℓ g : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, ℓ j * g 0 / pathRateMax g j

/-- **Exponent limit on a path.** `x_i(t) = λ_max(i) (t - t̃(i))_+`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollary 2.10. -/
noncomputable def pathExponentLimit (ℓ g : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  pathRateMax g i * max 0 (t - pathDelay ℓ g i)

/-- **Truncated path landscape.** For edge labels `ℓ`, division rates `α`, death rates `β` and
coefficients `μ` indexed by `ℕ`, the landscape on `Fin (N + 2)` with wild type `0`, edges
`i → i + 1`, `label i j = ℓ i`, `birth i = α i`, `death i = β i` and `mutCoeff i j = μ i`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollary 2.10. -/
def pathLandscape (ℓ α β μ : ℕ → ℝ) (N : ℕ) : Landscape (Fin (N + 2)) where
  wt := 0
  adj i j := (j : ℕ) = i + 1
  label i _ := ℓ i
  birth i := α i
  death i := β i
  mutCoeff i _ := μ i

/-- **Path limit under non-increasing growth rates.** For growth rates `g` with `g 0 > 0` and
`g j ≤ g 0` for every `j ≤ i`, the path limit is `x_i(t) = g(0) (t - ∑_{j < i} ℓ(j))_+`.

Source: V. Brouard, "Genetic composition of supercritical branching populations under power
law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3,
Corollaries 2.10 and 2.12. -/
theorem pathExponentLimit_eq_of_le (ℓ g : ℕ → ℝ) {i : ℕ} (hg0 : 0 < g 0)
    (hg : ∀ j ≤ i, g j ≤ g 0) (t : ℝ) :
    pathExponentLimit ℓ g i t = g 0 * max 0 (t - ∑ j ∈ Finset.range i, ℓ j) := by
  have hmax : ∀ k ≤ i, pathRateMax g k = g 0 := fun k hk =>
    le_antisymm
      (Finset.sup'_le _ _ fun j hj => hg j (by simp only [Finset.mem_range] at hj; omega))
      (Finset.le_sup' g (by simp))
  have hdelay : pathDelay ℓ g i = ∑ j ∈ Finset.range i, ℓ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmax j (by simp only [Finset.mem_range] at hj; omega), mul_div_assoc,
      div_self hg0.ne', mul_one]
  rw [pathExponentLimit, hmax i le_rfl, hdelay]

end Domains.Biology.CancerGenomics.SupercriticalPowerLawMutants
