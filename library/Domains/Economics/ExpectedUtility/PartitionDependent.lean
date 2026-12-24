/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Partition-dependent expected utility on a filtration

A decision maker faces acts `f : S → ΔX` from states to lotteries over a finite set of prizes, and
the state space is described to her by finite partitions `π` of `S`: a description makes explicit
the events in `π`, and `ℱ_π` is the set of acts that it can express, those measurable with respect
to the algebra `σ(π)` of unions of its cells. The primitive is a family of preferences `≿_π` on
`ℱ_π`, indexed by the descriptions in a filtration `π_0 = {S} < π_1 < ⋯`. A partition-dependent
expected utility representation has an affine utility `u` on lotteries and a nonnegative support
function `ν` on the described events: under a description `π`, the decision maker computes
expected utility with respect to the probability that weights each cell `E ∈ π` by
`ν(E) / ∑_{F ∈ π} ν(F)`. Because `ν` need not be additive, the probability of an event can depend
on how the state space is described.

## Conventions

* Descriptions are `Finpartition (Set.univ : Set S)`: finite sets of nonempty, pairwise disjoint
  cells covering `S`, so a description's cells are never empty, as with the source's convention
  that `π ∪ {∅}` is `π`.
* A filtration is a sequence `π : ℕ → Finpartition univ` with a horizon `T ∈ ℕ ∪ {∞}`; only the
  indices `t ≤ T` are used. Preferences are a family `R t`, `R t f g` reading `f ≿_{π_t} g`, and
  only their values on `ℱ_{π_t}` are used.
* Lotteries are `StdSimplex ℝ X` with `MathlibExt.Economics.ExpectedUtility.mix`. The integral
  `∫_S u ∘ f dμ_π` of an act `f ∈ ℱ_π`, which is constant on each cell, is written as the finite
  sum over the cells of `π` of `μ_π(E)` times the utility of `f` at a point of `E`.
* A support function is a real-valued `ν` on events; only its values on the cells of the
  filtration are used, as the source's `ν` is defined on those cells.

## Main definitions

* `cellAlgebra`, `IsDescribable`, `IsDescriptionFiltration`, `IsFirstDescription`,
  `filtrationPref`, `actOnEvent`: descriptions, acts and the induced preference `≿`.
* `IsNullEvent`: `π`-null events.
* `IsSupportFunction`, `describedExpectedUtility`, `IsPDEURepresentation`, `AdmitsPDEU`: the
  representation.
* `SatisfiesAnscombeAumannAxioms`, `SatisfiesSureThingPrinciple`: Axioms 1–6.

## References

* [D. S. Ahn and H. Ergin, *Framing contingencies* (§§2–4.2, pp. 658–666)][ahn2010framing]
-/

@[expose] public section

open Set Convexity
open MathlibExt.Economics.ExpectedUtility

namespace Domains.Economics.ExpectedUtility.PartitionDependent

variable {S X : Type*}

/-- **Algebra of a description.** The algebra `σ(π)` induced by a finite partition `π`: the unions
of cells of `π`, the empty set included.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§2, p. 658 and
footnote 6)][ahn2010framing]. -/
def cellAlgebra (π : Finpartition (univ : Set S)) : Set (Set S) :=
  {E | ∃ B ⊆ π.parts, E = ⋃₀ (B : Set (Set S))}

/-- **Acts a description can express.** An act `f : S → ΔX` is in `ℱ_π` when `f⁻¹(p) ∈ σ(π)` for
every lottery `p`, so that `f` is constant on each cell of `π`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§2, p. 659)][ahn2010framing]. -/
def IsDescribable (π : Finpartition (univ : Set S)) (f : S → StdSimplex ℝ X) : Prop :=
  ∀ p, f ⁻¹' {p} ∈ cellAlgebra π

/-- **Filtration of descriptions.** `π_0 = {S}`, and for `0 ≤ t < T` the description `π_{t+1}` is
strictly finer than `π_t`: `σ(π_t) ⊊ σ(π_{t+1})`. The horizon `T` is finite or `∞`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, p. 666, and §2,
p. 658)][ahn2010framing], the indexing `Π = {π_t}_{t=0}^T` with `π_0 = {S}` and `π_{t+1} > π_t`,
where `π' ≥ π` means `σ(π') ⊇ σ(π)`. -/
def IsDescriptionFiltration (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) : Prop :=
  (π 0).parts = {univ} ∧
    ∀ t : ℕ, ((t + 1 : ℕ) : ℕ∞) ≤ T → cellAlgebra (π t) ⊂ cellAlgebra (π (t + 1))

/-- **First description of a pair of acts.** `π_t`, with `t ≤ T`, is the first description in the
filtration that expresses both `f` and `g`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, p. 666)][ahn2010framing], the
partition `π(f, g)`. -/
def IsFirstDescription (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞)
    (f g : S → StdSimplex ℝ X) (t : ℕ) : Prop :=
  (t : ℕ∞) ≤ T ∧ IsDescribable (π t) f ∧ IsDescribable (π t) g ∧
    ∀ s < t, ¬ (IsDescribable (π s) f ∧ IsDescribable (π s) g)

/-- **Induced preference `≿`.** For acts `f` and `g` that some description in the filtration
expresses, `f ≿ g` when `f ≿_{π(f, g)} g`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.1, Definition 5,
p. 665)][ahn2010framing], with `π(f, g)` the first description of the filtration that expresses
both acts (§4.2, p. 666). -/
def filtrationPref (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) (f g : S → StdSimplex ℝ X) : Prop :=
  ∃ t, IsFirstDescription π T f g t ∧ R t f g

/-- **Spliced act.** The act that agrees with `f` on the event `E` and with `h` on its complement,
written `(f on E, h on Eᶜ)`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§2, p. 661)][ahn2010framing], the act
defined from a partition and a list of acts, for the partition `{E, Eᶜ}`. -/
noncomputable def actOnEvent (E : Set S) (f h : S → StdSimplex ℝ X) : S → StdSimplex ℝ X :=
  open Classical in E.piecewise f h

/-- **Null event.** For a description `π_t`, an event `E ∈ σ(π_t)` is `π_t`-null when
`(p on E, f on Eᶜ) ∼_{π_t} (q on E, f on Eᶜ)` for all `f ∈ ℱ_{π_t}` and lotteries `p` and `q`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§2, Definition 1,
p. 661)][ahn2010framing]. -/
def IsNullEvent (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (t : ℕ) (E : Set S) : Prop :=
  E ∈ cellAlgebra (π t) ∧ ∀ f, IsDescribable (π t) f → ∀ p q : StdSimplex ℝ X,
    R t (actOnEvent E (fun _ ↦ p) f) (actOnEvent E (fun _ ↦ q) f) ∧
      R t (actOnEvent E (fun _ ↦ q) f) (actOnEvent E (fun _ ↦ p) f)

/-- **Support function.** A set function `ν` that is nonnegative on every cell of every
description `π_t`, `t ≤ T`, and whose sum over the cells of each such description is positive.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§3, Definition 2,
p. 662)][ahn2010framing], a weakly positive `ν` on the cells `𝒞` of the descriptions. -/
def IsSupportFunction (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) (ν : Set S → ℝ) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T → (∀ E ∈ (π t).parts, 0 ≤ ν E) ∧ 0 < ∑ E ∈ (π t).parts, ν E

/-- **Expected utility under a description.** For a utility `u` on lotteries, a set function `ν`
and a description `π`, the sum over the cells `E` of `π` of `ν(E) / ∑_{F ∈ π} ν(F)` times
`u(f(s_E))`, for a point `s_E` of `E`; when `∑_{F ∈ π} ν(F) = 0` every term is `0` (`x / 0 = 0`).
When `ν` is nonnegative on the cells of `π` with a positive sum, then for an act `f ∈ ℱ_π`, which is
constant on each cell, it is `∫_S u ∘ f dμ_π`, where `μ_π` is the probability on `σ(π)` with
`μ_π(E) = ν(E) / ∑_{F ∈ π} ν(F)` for `E ∈ π`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§3, Definition 3 and (1),
p. 662)][ahn2010framing]. The finite-sum form is derived here. -/
noncomputable def describedExpectedUtility (u : StdSimplex ℝ X → ℝ) (ν : Set S → ℝ)
    (π : Finpartition (univ : Set S)) (f : S → StdSimplex ℝ X) : ℝ :=
  ∑ E ∈ π.parts.attach, ν E / (∑ F ∈ π.parts, ν F) *
    u (f (Set.nonempty_iff_ne_empty.mpr (π.ne_bot E.2)).some)

/-- **Partition-dependent expected utility representation.** A pair `(u, ν)` of a nonconstant
affine utility `u` on lotteries, `u(α p + (1 - α) q) = α u(p) + (1 - α) u(q)`, and a support
function `ν` such that for every `t ≤ T` and all `f, g ∈ ℱ_{π_t}`,
`f ≿_{π_t} g ↔ ∫_S u ∘ f dμ_{π_t} ≥ ∫_S u ∘ g dμ_{π_t}`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§3, Definition 3,
p. 662)][ahn2010framing], with the source's "nonconstant affine vNM utility function". -/
def IsPDEURepresentation (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) (u : StdSimplex ℝ X → ℝ)
    (ν : Set S → ℝ) : Prop :=
  (∀ (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (p q : StdSimplex ℝ X),
      u (mix α h0 h1 p q) = α * u p + (1 - α) * u q) ∧
    (∃ p q : StdSimplex ℝ X, u p ≠ u q) ∧ IsSupportFunction π T ν ∧
    ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ f g, IsDescribable (π t) f → IsDescribable (π t) g →
      (R t f g ↔ describedExpectedUtility u ν (π t) g ≤ describedExpectedUtility u ν (π t) f)

/-- **Admits a PDEU representation.** Some pair `(u, ν)` is a partition-dependent expected
utility representation of the family `{≿_{π_t}}`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§3, Definition 3,
p. 662)][ahn2010framing]. -/
def AdmitsPDEU (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) : Prop :=
  ∃ u ν, IsPDEURepresentation R π T u ν

/-- **The Anscombe–Aumann axioms.** For every description `π_t`, `t ≤ T`, and acts in `ℱ_{π_t}`:
1. weak order: `≿_{π_t}` is complete and transitive;
2. independence: `f ≻_{π_t} g` implies `α f + (1 - α) h ≻_{π_t} α g + (1 - α) h` for
   `α ∈ (0, 1)`;
3. Archimedean continuity: `f ≻_{π_t} g ≻_{π_t} h` gives `α, β ∈ (0, 1)` with
   `α f + (1 - α) h ≻_{π_t} g ≻_{π_t} β f + (1 - β) h`;
4. nondegeneracy: `f ≻_{π_t} g` for some `f` and `g`;
5. state independence: for a `π_t`-nonnull `E ∈ σ(π_t)`, lotteries `p` and `q` and `f`,
   `p ≿_{π_0} q` exactly when `(p on E, f on Eᶜ) ≿_{π_t} (q on E, f on Eᶜ)`.

Mixtures of acts are taken statewise.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.1, Axioms 1–5,
p. 664)][ahn2010framing], with `≿_{{S}}` as `≿_{π_0}`. -/
def SatisfiesAnscombeAumannAxioms (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T →
    (∀ f g, IsDescribable (π t) f → IsDescribable (π t) g → R t f g ∨ R t g f) ∧
    (∀ f g h, IsDescribable (π t) f → IsDescribable (π t) g → IsDescribable (π t) h →
      R t f g → R t g h → R t f h) ∧
    (∀ f g h, IsDescribable (π t) f → IsDescribable (π t) g → IsDescribable (π t) h →
      ∀ (α : ℝ) (h0 : 0 < α) (h1 : α < 1), R t f g ∧ ¬ R t g f →
        R t (fun s ↦ mix α h0.le h1.le (f s) (h s)) (fun s ↦ mix α h0.le h1.le (g s) (h s)) ∧
          ¬ R t (fun s ↦ mix α h0.le h1.le (g s) (h s))
            (fun s ↦ mix α h0.le h1.le (f s) (h s))) ∧
    (∀ f g h, IsDescribable (π t) f → IsDescribable (π t) g → IsDescribable (π t) h →
      R t f g ∧ ¬ R t g f → R t g h ∧ ¬ R t h g →
        ∃ (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1),
          (R t (fun s ↦ mix α hα0.le hα1.le (f s) (h s)) g ∧
            ¬ R t g (fun s ↦ mix α hα0.le hα1.le (f s) (h s))) ∧
          (R t g (fun s ↦ mix β hβ0.le hβ1.le (f s) (h s)) ∧
            ¬ R t (fun s ↦ mix β hβ0.le hβ1.le (f s) (h s)) g)) ∧
    (∃ f g, IsDescribable (π t) f ∧ IsDescribable (π t) g ∧ R t f g ∧ ¬ R t g f) ∧
    ∀ E ∈ cellAlgebra (π t), ¬ IsNullEvent R π t E → ∀ (p q : StdSimplex ℝ X) f,
      IsDescribable (π t) f →
        (R 0 (fun _ ↦ p) (fun _ ↦ q) ↔
          R t (actOnEvent E (fun _ ↦ p) f) (actOnEvent E (fun _ ↦ q) f))

/-- **Sure-thing principle.** For every event `E` in the algebra of some description `π_t`,
`t ≤ T`, and acts `f, g, h, h'` that descriptions in the filtration express,
`(f on E, h on Eᶜ) ≿ (g on E, h on Eᶜ)` exactly when `(f on E, h' on Eᶜ) ≿ (g on E, h' on Eᶜ)`,
for the induced preference `≿`.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.1, Axiom 6,
p. 665)][ahn2010framing]. -/
def SatisfiesSureThingPrinciple (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞) : Prop :=
  ∀ E, (∃ t : ℕ, (t : ℕ∞) ≤ T ∧ E ∈ cellAlgebra (π t)) → ∀ f g h h' : S → StdSimplex ℝ X,
    (∀ k ∈ ({f, g, h, h'} : Set (S → StdSimplex ℝ X)),
      ∃ t : ℕ, (t : ℕ∞) ≤ T ∧ IsDescribable (π t) k) →
    (filtrationPref R π T (actOnEvent E f h) (actOnEvent E g h) ↔
      filtrationPref R π T (actOnEvent E f h') (actOnEvent E g h'))

end Domains.Economics.ExpectedUtility.PartitionDependent
