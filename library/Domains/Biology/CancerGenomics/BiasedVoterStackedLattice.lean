/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Biased voter model on stacked lattices

Foo, Gunnarsson, Leder and Storey model a stratified epithelium by the lattice `ℤ² × ℤ_w` of
`w ≥ 1` stacked copies of `ℤ²`, the layer index taken modulo `w`. A site `(a, b, k)` has the four
same-layer neighbours `(a ± 1, b, k)`, `(a, b ± 1, k)` and, for `w > 1`, the neighbours
`(a, b, k ± 1)` in the adjacent layers. Every site carries a normal (type-0) or a premalignant
(type-1) cell; a configuration is the set `ξ` of type-1 sites. Type-1 cells divide at rate `1 + β`
and type-0 cells at rate `1`, and at a division one daughter stays while the other replaces the
cell at a uniformly chosen neighbour. The source's results on this *biased voter model* are a
gambler's-ruin survival probability `β / (1 + β)` from a single mutant, a Bramson–Griffeath
shape theorem on survival, and the weak-selection speed
`c_w(β) ∼ p_w √(π w β) / √(log (1 / β))` of the asymptotic shape (Theorem 1), where `p_w` is
the probability that a dividing cell replaces a cell of its own layer.

This module sets up the model and proves its elementary properties.

* **Lattice.** Each site has `4` neighbours for `w = 1`, `5` for `w = 2` and `6` otherwise
  (`degree_eq`, `card_neighbors`), the neighbour relation is symmetric
  (`mem_neighbors_comm`), and `p_w` is the fraction of same-layer neighbours
  (`sameLayerProb_eq_card_filter_div`).
* **Generator.** The generator `generator` of the dynamics, written through divisions, equals
  the spin-system form with flip rate `(1 + β) n₁ / d` at a type-0 site with `n₁` type-1
  neighbours and `n₀ / d` at a type-1 site with `n₀` type-0 neighbours, `d` the number of
  neighbours (`generator_eq_sum_flipRate`); it does not depend on the chosen finite set of sites
  beyond `F` for a function `f` of the types at the sites in `F`: the generator over any finite
  `G ⊇ F` is the same (`generator_eq_of_subset`); it vanishes at the configurations `∅` and
  `univ` (`generator_empty`, `generator_univ`).
* **Duality.** With `H(ξ, ζ) = 1` when `ξ ∩ ζ ≠ ∅`, every replacement and every extra type-1
  division acts on `H` as a jump or a branching of a dual particle (`dualityFn_replaceSite`,
  `dualityFn_birthSite`), so the generator applied to `H(·, ζ)` equals the generator of
  branching coalescing random walks applied to `H(ξ, ·)` (`generator_dualityFn`); the dual
  particles jump at rate `1` and branch at rate `β` to uniformly chosen neighbours.
* **Clone size.** For a nonempty finite configuration the total creation rate is
  `(1 + β) B / d` and the total removal rate `B / d`, with `B > 0` the number of ordered boundary
  pairs (`sum_flipRate_outerBoundary`, `sum_flipRate_self`, `boundaryPairs_pos`), so for `β ≥ 0`
  the clone size moves up with probability `(1 + β) / (2 + β)` (`birthFraction_eq`). For `β > 0` the
  sequence `(1 + β)^{-n}` is the minimal nonnegative solution of the ruin equations of that walk,
  whose value at `1` gives the survival probability `1 - (1 + β)^{-1} = β / (1 + β)`
  (`ruin_minimal_solution`, `one_sub_inv_eq`).
* **Speed formula.** `p_w √(π w β) / √(log (1 / β)) = a_w / √(h(β))` with `a_w = p_w √(π w)`
  and `h(β) = (1 / β) log (1 / β)` for `β > 0` (`speedAsymptote_eq`); for `0 < β < 1` the formula
  is positive and its ratio to the single-layer formula is `p_w √w` (`speedAsymptote_pos`,
  `speedAsymptote_div_speedAsymptote_one`), and it tends to `0` as `β → 0⁺`
  (`tendsto_speedAsymptote`).

The process itself is specified through the martingale problem of its generator
(`IsBiasedVoterProcess`), and the shape theorem through the eventual sandwich of a path between
scaled copies of a set (`HasShapeSandwich`) and `IsAsymptoticShape`; the survival
probability, the shape theorem and Theorem 1 are stated in
`WantedExt.Biology.CancerGenomics.BiasedVoterStackedLatticeWanted`.

## References

* J. Foo, E. B. Gunnarsson, K. Leder and K. Storey, "Spread of premalignant mutant clones and
  cancer initiation in multilayered tissue", Ann. Appl. Probab., doi:10.1214/22-AAP1816,
  arXiv:2007.03366v2: Section 2 (the model, Eqs. (1)–(6) and Theorem 1), Section 3.1 (the dual
  process and the duality relation (8)) and Section 6.11 (the shape theorem on `ℤ² × ℤ_w`).
-/

open Filter Topology MeasureTheory
open scoped NNReal Pointwise Real

@[expose] public section

namespace Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

/-! ### The stacked lattice -/

/-- **Sites of the stacked lattice** `ℤ² × ℤ_w`: a site `(a, b, k)` has horizontal coordinates
`a, b ∈ ℤ` and layer `k ∈ ZMod w`. For `w = 0`, `ZMod 0 = ℤ` and the lattice is `ℤ³`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
abbrev Site (w : ℕ) : Type := ℤ × ℤ × ZMod w

/-- **Same-layer unit steps**: `(1, 0, 0)`, `(-1, 0, 0)`, `(0, 1, 0)` and `(0, -1, 0)`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def horizontalSteps (w : ℕ) : Finset (Site w) :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)}

/-- **Between-layer unit steps**: the steps `(0, 0, 1)` and `(0, 0, -1)`, with the layer index in
`ZMod w`, with the zero step removed.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def verticalSteps (w : ℕ) : Finset (Site w) :=
  ({(0, 0, 1), (0, 0, -1)} : Finset (Site w)).erase 0

/-- **Unit steps** of `ℤ² × ℤ_w`: the union of `horizontalSteps w` and `verticalSteps w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def unitSteps (w : ℕ) : Finset (Site w) := horizontalSteps w ∪ verticalSteps w

/-- **Neighbourhood** `𝒩(x) = {x + s : s ∈ unitSteps w}` of a site `x`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def neighbors (w : ℕ) (x : Site w) : Finset (Site w) := (unitSteps w).image (x + ·)

/-- **Number of unit steps** `d`: the cardinality of `unitSteps w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def degree (w : ℕ) : ℕ := (unitSteps w).card

/-- **Same-layer constant** `p_w`: `1` for `w = 1`, `4 / 5` for `w = 2` and `2 / 3` otherwise
(the Lean value at `w = 0` is `2 / 3`).

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eq. (6). -/
noncomputable def sameLayerProb (w : ℕ) : ℝ := if w = 1 then 1 else if w = 2 then 4 / 5 else 2 / 3

/-- **Horizontal part** `(a, b) ∈ ℝ²` of a site `(a, b, k)`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eqs. (2)–(3). -/
noncomputable def horizontalPart {w : ℕ} (z : Site w) : ℝ × ℝ := ((z.1 : ℝ), (z.2.1 : ℝ))

section Lattice

variable {w : ℕ}

/-- **Neighbours are unit steps away.** For sites `x` and `y` of `ℤ² × ℤ_w`, `y` is a neighbour
of `x` exactly when `y - x` is a unit step.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem mem_neighbors {x y : Site w} : y ∈ neighbors w x ↔ y - x ∈ unitSteps w := by
  simp only [neighbors, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro h
    exact ⟨y - x, h, add_sub_cancel x y⟩

/-- **Unit steps are symmetric.** A site `s` of `ℤ² × ℤ_w` is a unit step exactly when `-s` is
one.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem neg_mem_unitSteps {s : Site w} : -s ∈ unitSteps w ↔ s ∈ unitSteps w := by
  obtain ⟨a, b, k⟩ := s
  simp only [unitSteps, horizontalSteps, verticalSteps, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase, Prod.neg_mk, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero,
    neg_eq_iff_eq_neg, neg_zero, neg_neg]
  tauto

/-- **The zero step is no unit step.** The site `0` of `ℤ² × ℤ_w` does not lie in
`unitSteps w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem zero_notMem_unitSteps : (0 : Site w) ∉ unitSteps w := by
  simp [unitSteps, horizontalSteps, verticalSteps, Prod.ext_iff]

/-- **Symmetry of the neighbour relation.** For sites `x` and `y` of `ℤ² × ℤ_w`, `y` is a
neighbour of `x` exactly when `x` is a neighbour of `y`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem mem_neighbors_comm {x y : Site w} : y ∈ neighbors w x ↔ x ∈ neighbors w y := by
  rw [mem_neighbors, mem_neighbors, ← neg_mem_unitSteps, neg_sub]

/-- **No site is its own neighbour.** A site `x` of `ℤ² × ℤ_w` does not lie in its
neighbourhood.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem self_notMem_neighbors (x : Site w) : x ∉ neighbors w x := by
  rw [mem_neighbors, sub_self]
  exact zero_notMem_unitSteps

/-- **Every site has the same number of neighbours.** The neighbourhood of a site `x` of
`ℤ² × ℤ_w` has `degree w` elements.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem card_neighbors (x : Site w) : (neighbors w x).card = degree w :=
  Finset.card_image_of_injective _ (add_right_injective x)

/-- **Four same-layer steps.** `horizontalSteps w` has four elements, for every `w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem card_horizontalSteps (w : ℕ) : (horizontalSteps w).card = 4 := by
  rw [horizontalSteps, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair]
  all_goals simp

/-- **Between-layer steps.** `verticalSteps w` has no element for `w = 1`, one for `w = 2` and
two otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem card_verticalSteps (w : ℕ) :
    (verticalSteps w).card = if w = 1 then 0 else if w = 2 then 1 else 2 := by
  by_cases h1 : w = 1
  · subst h1
    decide
  by_cases h2 : w = 2
  · subst h2
    decide
  simp only [h1, h2, ↓reduceIte]
  have hz : (1 : ZMod w) ≠ 0 := by
    intro h
    apply h1
    have h' : ((1 : ℕ) : ZMod w) = 0 := by simpa using h
    exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 w).1 h')
  have hn : (1 : ZMod w) ≠ -1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod w) = 0 := by
      push_cast
      linear_combination h
    rcases (Nat.dvd_prime Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 w).1 h') with h | h
    · exact h1 h
    · exact h2 h
  rw [verticalSteps, Finset.erase_eq_of_notMem, Finset.card_pair]
  · simp [hn]
  · simp [Prod.ext_iff, hz, hz.symm]

/-- **Steps within a layer keep the layer.** Every `s ∈ horizontalSteps w` has layer
component `0`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem layer_eq_zero_of_mem_horizontalSteps {s : Site w} (hs : s ∈ horizontalSteps w) :
    s.2.2 = 0 := by
  simp only [horizontalSteps, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rfl

/-- **Steps between layers change the layer.** Every `s ∈ verticalSteps w` has a nonzero layer
component.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem layer_ne_zero_of_mem_verticalSteps {s : Site w} (hs : s ∈ verticalSteps w) :
    s.2.2 ≠ 0 := by
  simp only [verticalSteps, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hs
  obtain ⟨hne, rfl | rfl⟩ := hs
  · exact fun h ↦ hne (Prod.ext rfl (Prod.ext rfl h))
  · exact fun h ↦ hne (Prod.ext rfl (Prod.ext rfl h))

/-- **Same-layer and between-layer steps are disjoint.** No step lies in both
`horizontalSteps w` and `verticalSteps w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem disjoint_horizontalSteps_verticalSteps (w : ℕ) :
    Disjoint (horizontalSteps w) (verticalSteps w) :=
  Finset.disjoint_left.2 fun _ hh hv ↦
    layer_ne_zero_of_mem_verticalSteps hv (layer_eq_zero_of_mem_horizontalSteps hh)

/-- **Number of neighbours on the stacked lattice.** Each site of `ℤ² × ℤ_w` has `4` neighbours
for `w = 1`, `5` for `w = 2` and `6` for every other `w` (including `w = 0`, the lattice `ℤ³`).

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem degree_eq (w : ℕ) : degree w = if w = 1 then 4 else if w = 2 then 5 else 6 := by
  rw [degree, unitSteps, Finset.card_union_of_disjoint (disjoint_horizontalSteps_verticalSteps w),
    card_horizontalSteps, card_verticalSteps]
  split_ifs <;> rfl

/-- **Every site has a neighbour.** `degree w` is positive, for every `w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem degree_pos (w : ℕ) : 0 < degree w := by
  rw [degree_eq]
  split_ifs <;> norm_num

/-- **Same-layer neighbours.** The neighbours of a site `x` of `ℤ² × ℤ_w` in the layer of `x`
are the four sites `x + s`, `s ∈ horizontalSteps w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem filter_sameLayer_neighbors (x : Site w) :
    (neighbors w x).filter (fun y ↦ y.2.2 = x.2.2) = (horizontalSteps w).image (x + ·) := by
  ext y
  simp only [Finset.mem_filter, mem_neighbors, Finset.mem_image]
  constructor
  · rintro ⟨hy, hl⟩
    refine ⟨y - x, ?_, add_sub_cancel x y⟩
    rcases Finset.mem_union.1 hy with h | h
    · exact h
    · exact absurd (by simp [hl]) (layer_ne_zero_of_mem_verticalSteps h)
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simpa [unitSteps] using Or.inl hs, ?_⟩
    simp [layer_eq_zero_of_mem_horizontalSteps hs]

/-- **`p_w` is the probability of a same-layer replacement.** For every `w` and every site `x`
of `ℤ² × ℤ_w`, `p_w` (`sameLayerProb w`) equals the number of neighbours of `x` in its own layer
divided by the number of neighbours of `x`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eq. (6) and the
sentence after it. -/
theorem sameLayerProb_eq_card_filter_div (x : Site w) :
    sameLayerProb w =
      ((neighbors w x).filter (fun y ↦ y.2.2 = x.2.2)).card / (neighbors w x).card := by
  rw [filter_sameLayer_neighbors, Finset.card_image_of_injective _ (add_right_injective x),
    card_horizontalSteps, card_neighbors, degree_eq, sameLayerProb]
  split_ifs <;> norm_num

end Lattice

/-! ### Dynamics -/

section Dynamics

variable {w : ℕ}

open Classical in
/-- **Division rate** of the cell at `y` in the configuration `ξ` (the set of type-1 sites):
`1 + β` if `y ∈ ξ` and `1` otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
noncomputable def divisionRate (β : ℝ) (ξ : Set (Site w)) (y : Site w) : ℝ :=
  if y ∈ ξ then 1 + β else 1

open Classical in
/-- **Replacement** of the cell at `x` by a daughter of the cell at `y`: `insert x ξ` if `y ∈ ξ`
and `ξ \ {x}` otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
noncomputable def replaceSite (ξ : Set (Site w)) (y x : Site w) : Set (Site w) :=
  if y ∈ ξ then insert x ξ else ξ \ {x}

open Classical in
/-- **Type-1 birth** from `y` onto `x`: `insert x ξ` if `y ∈ ξ` and `ξ` otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1. -/
noncomputable def birthSite (ξ : Set (Site w)) (y x : Site w) : Set (Site w) :=
  if y ∈ ξ then insert x ξ else ξ

open Classical in
/-- **Flip** of the type at `x`: `ξ \ {x}` if `x ∈ ξ` and `insert x ξ` otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
noncomputable def flipSite (ξ : Set (Site w)) (x : Site w) : Set (Site w) :=
  if x ∈ ξ then ξ \ {x} else insert x ξ

/-- **Functions of finitely many sites**: `f ξ = f η` whenever `ξ ∩ F = η ∩ F`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def DependsOnSites (F : Finset (Site w)) (f : Set (Site w) → ℝ) : Prop :=
  ∀ ξ η : Set (Site w), ξ ∩ ↑F = η ∩ ↑F → f ξ = f η

/-- **Generator of the biased voter model** over a finite set of sites `F`, applied to
`f : Set (Site w) → ℝ`: with `r_ξ(y)` the division rate (`divisionRate`), `d = degree w` and
`ξ^{y→x} = replaceSite ξ y x`,

  `L f(ξ) = ∑_{x ∈ F} ∑_{y ∈ 𝒩(x)} (r_ξ(y) / d) (f(ξ^{y→x}) - f(ξ))`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
noncomputable def generator (w : ℕ) (β : ℝ) (F : Finset (Site w)) (f : Set (Site w) → ℝ)
    (ξ : Set (Site w)) : ℝ :=
  ∑ x ∈ F, ∑ y ∈ neighbors w x, divisionRate β ξ y / degree w * (f (replaceSite ξ y x) - f ξ)

open Classical in
/-- **Flip rate** at `x` in the configuration `ξ`, with `d = degree w`: `n₀ / d` if `x ∈ ξ`, where
`n₀` is the number of neighbours of `x` outside `ξ`, and `(1 + β) n₁ / d` if `x ∉ ξ`, where `n₁`
is the number of neighbours of `x` in `ξ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
noncomputable def flipRate (w : ℕ) (β : ℝ) (ξ : Set (Site w)) (x : Site w) : ℝ :=
  if x ∈ ξ then ((neighbors w x).filter (· ∉ ξ)).card / degree w
  else (1 + β) * ((neighbors w x).filter (· ∈ ξ)).card / degree w

/-- **Spin-system form of the generator.** For every `β`, every finite set of sites `F`, every
`f : Set (Site w) → ℝ` and every configuration `ξ`, the generator is the sum over `x ∈ F` of the
flip rate at `x` times the change of `f` when the type at `x` flips.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem generator_eq_sum_flipRate (β : ℝ) (F : Finset (Site w)) (f : Set (Site w) → ℝ)
    (ξ : Set (Site w)) :
    generator w β F f ξ = ∑ x ∈ F, flipRate w β ξ x * (f (flipSite ξ x) - f ξ) := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ ξ
  · have h : ∀ y ∈ neighbors w x,
        divisionRate β ξ y / degree w * (f (replaceSite ξ y x) - f ξ) =
          if y ∉ ξ then (f (flipSite ξ x) - f ξ) / degree w else 0 := by
      intro y _
      by_cases hy : y ∈ ξ
      · simp [divisionRate, replaceSite, hy, Set.insert_eq_of_mem hx]
      · simp only [divisionRate, replaceSite, flipSite, hy, hx, ↓reduceIte, not_false_eq_true]
        ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [flipRate, hx, ↓reduceIte]
    ring
  · have h : ∀ y ∈ neighbors w x,
        divisionRate β ξ y / degree w * (f (replaceSite ξ y x) - f ξ) =
          if y ∈ ξ then (1 + β) * (f (flipSite ξ x) - f ξ) / degree w else 0 := by
      intro y _
      by_cases hy : y ∈ ξ
      · simp only [divisionRate, replaceSite, flipSite, hy, hx, ↓reduceIte]
        ring
      · have hd : ξ \ {x} = ξ := Set.sdiff_singleton_eq_self hx
        simp [divisionRate, replaceSite, hy, hd]
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [flipRate, hx, ↓reduceIte]
    ring

/-- **Replacements outside `F` leave the sites of `F` unchanged.** If `x ∉ F`, then for every
configuration `ξ` and every site `y`, `ξ^{y→x} ∩ F = ξ ∩ F`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem replaceSite_inter_eq {F : Finset (Site w)} {x : Site w} (hx : x ∉ F)
    (ξ : Set (Site w)) (y : Site w) : replaceSite ξ y x ∩ ↑F = ξ ∩ ↑F := by
  ext z
  by_cases hz : z = x
  · subst hz
    simp [hx]
  · by_cases hy : y ∈ ξ <;> simp [replaceSite, hy, hz]

/-- **The generator does not depend on the choice of `F`.** If `f` depends only on the sites in
a finite set `F` and `F ⊆ G`, then the generator of `f` computed over `G` equals the generator
computed over `F`, at every configuration and for every `β`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem generator_eq_of_subset (β : ℝ) {F G : Finset (Site w)} {f : Set (Site w) → ℝ}
    (hf : DependsOnSites F f) (hFG : F ⊆ G) (ξ : Set (Site w)) :
    generator w β G f ξ = generator w β F f ξ := by
  refine (Finset.sum_subset hFG fun x _ hx ↦ ?_).symm
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [hf _ _ (replaceSite_inter_eq hx ξ y), sub_self, mul_zero]

/-- **The empty configuration is absorbing.** For every `β`, finite `F` and `f`, the generator
vanishes at `ξ = ∅`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem generator_empty (β : ℝ) (F : Finset (Site w)) (f : Set (Site w) → ℝ) :
    generator w β F f ∅ = 0 := by
  simp [generator, replaceSite]

/-- **The full configuration is absorbing.** For every `β`, finite `F` and `f`, the generator
vanishes at `ξ = univ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem generator_univ (β : ℝ) (F : Finset (Site w)) (f : Set (Site w) → ℝ) :
    generator w β F f Set.univ = 0 := by
  simp [generator, replaceSite]

/-- **Divisions split into neutral replacements and type-1 births.** For every `β`, every
configuration `ξ`, sites `y`, `x` and `f`, the rate-weighted change
`r_ξ(y) (f(ξ^{y→x}) - f(ξ))` equals the rate-`1` replacement change plus `β` times the change
under the type-1 birth from `y` onto `x` (`birthSite`).

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1. -/
theorem divisionRate_mul_sub (β : ℝ) (ξ : Set (Site w)) (y x : Site w)
    (f : Set (Site w) → ℝ) :
    divisionRate β ξ y * (f (replaceSite ξ y x) - f ξ) =
      (f (replaceSite ξ y x) - f ξ) + β * (f (birthSite ξ y x) - f ξ) := by
  by_cases hy : y ∈ ξ
  · simp only [divisionRate, replaceSite, birthSite, hy, ↓reduceIte]
    ring
  · simp [divisionRate, birthSite, hy]

open Classical in
/-- **Duality function** `H(ξ, ζ)`: `1` if some site of the finite set `ζ` lies in `ξ`, and `0`
otherwise.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1, Eq. (8). -/
noncomputable def dualityFn (ξ : Set (Site w)) (ζ : Finset (Site w)) : ℝ :=
  if ∃ z ∈ ζ, z ∈ ξ then 1 else 0

/-- **Generator of the dual branching coalescing random walks** on a function `g` of finite sets
of sites, with `d = degree w`:

  `L̃ g(ζ) = ∑_{x ∈ ζ} ∑_{y ∈ 𝒩(x)} (J(x, y) + K(y))`,

with `J(x, y) = (1 / d) (g((ζ \ {x}) ∪ {y}) - g(ζ))` and `K(y) = (β / d) (g(ζ ∪ {y}) - g(ζ))`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1. -/
noncomputable def dualGenerator (w : ℕ) (β : ℝ) (g : Finset (Site w) → ℝ)
    (ζ : Finset (Site w)) : ℝ :=
  ∑ x ∈ ζ, ∑ y ∈ neighbors w x,
    (1 / degree w * (g (insert y (ζ.erase x)) - g ζ) + β / degree w * (g (insert y ζ) - g ζ))

/-- **Replacements are dual jumps.** If `x ∈ ζ`, then for every configuration `ξ` and site `y`,
`H(ξ^{y→x}, ζ) = H(ξ, (ζ \ {x}) ∪ {y})`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1. -/
theorem dualityFn_replaceSite {ξ : Set (Site w)} {ζ : Finset (Site w)} {x : Site w}
    (hx : x ∈ ζ) (y : Site w) :
    dualityFn (replaceSite ξ y x) ζ = dualityFn ξ (insert y (ζ.erase x)) := by
  classical
  have h : (∃ z ∈ ζ, z ∈ replaceSite ξ y x) ↔ ∃ z ∈ insert y (ζ.erase x), z ∈ ξ := by
    by_cases hy : y ∈ ξ
    · simp only [replaceSite, hy, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨y, Finset.mem_insert_self _ _, hy⟩, fun _ ↦ ⟨x, hx, Set.mem_insert _ _⟩⟩
    · simp only [replaceSite, hy, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, Set.mem_sdiff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, hzξ, hzx⟩
        exact ⟨z, Or.inr ⟨hzx, hz⟩, hzξ⟩
      · rintro ⟨z, (rfl | ⟨hzx, hz⟩), hzξ⟩
        · exact absurd hzξ hy
        · exact ⟨z, hz, hzξ, hzx⟩
  simp only [dualityFn, h]

/-- **Type-1 births are dual branchings.** If `x ∈ ζ`, then for every configuration `ξ` and site
`y`, `H(ξ⁺, ζ) = H(ξ, ζ ∪ {y})`, where `ξ⁺` is the configuration after the type-1 birth from `y`
onto `x` (`birthSite`).

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1. -/
theorem dualityFn_birthSite {ξ : Set (Site w)} {ζ : Finset (Site w)} {x : Site w}
    (hx : x ∈ ζ) (y : Site w) :
    dualityFn (birthSite ξ y x) ζ = dualityFn ξ (insert y ζ) := by
  classical
  have h : (∃ z ∈ ζ, z ∈ birthSite ξ y x) ↔ ∃ z ∈ insert y ζ, z ∈ ξ := by
    by_cases hy : y ∈ ξ
    · simp only [birthSite, hy, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨y, Finset.mem_insert_self _ _, hy⟩, fun _ ↦ ⟨x, hx, Set.mem_insert _ _⟩⟩
    · simp only [birthSite, hy, ↓reduceIte, Finset.mem_insert]
      constructor
      · rintro ⟨z, hz, hzξ⟩
        exact ⟨z, Or.inr hz, hzξ⟩
      · rintro ⟨z, (rfl | hz), hzξ⟩
        · exact absurd hzξ hy
        · exact ⟨z, hz, hzξ⟩
  simp only [dualityFn, h]

/-- **Generator duality with branching coalescing random walks.** For every `β`, every
configuration `ξ` and every finite set of sites `ζ`, the generator of the biased voter model
taken over the finite set `ζ` and applied to `H(·, ζ)` at `ξ` equals the generator of the dual
branching coalescing random walks applied to `H(ξ, ·)` at `ζ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 3.1, Eq. (8) and the
description of the dual process after it. -/
theorem generator_dualityFn (β : ℝ) (ξ : Set (Site w)) (ζ : Finset (Site w)) :
    generator w β ζ (fun η ↦ dualityFn η ζ) ξ = dualGenerator w β (dualityFn ξ) ζ := by
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have h := divisionRate_mul_sub β ξ y x (fun η ↦ dualityFn η ζ)
  beta_reduce at h
  rw [div_mul_eq_mul_div, h, dualityFn_replaceSite hx, dualityFn_birthSite hx]
  ring

/-! ### Rates of a finite clone -/

/-- **Ordered boundary pairs** of a finite configuration `ξ`: the number of pairs `(x, y)` with
`x ∈ ξ`, `y ∈ 𝒩(x)` and `y ∉ ξ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def boundaryPairs (ξ : Finset (Site w)) : ℕ :=
  ∑ x ∈ ξ, ((neighbors w x).filter (· ∉ ξ)).card

/-- **Outer boundary** of a finite configuration `ξ`: the sites outside `ξ` that are neighbours
of a site of `ξ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
def outerBoundary (ξ : Finset (Site w)) : Finset (Site w) := ξ.biUnion (neighbors w) \ ξ

/-- **Only the outer boundary can turn type-1.** For a finite configuration `ξ`, every `β` and a
site `x` outside `ξ` and outside the outer boundary of `ξ`, the flip rate at `x` is `0`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem flipRate_eq_zero_of_notMem (β : ℝ) {ξ : Finset (Site w)} {x : Site w} (hx : x ∉ ξ)
    (hb : x ∉ outerBoundary ξ) : flipRate w β ↑ξ x = 0 := by
  have hx' : x ∉ (ξ : Set (Site w)) := by simpa using hx
  have h : ∀ y ∈ neighbors w x, y ∉ (ξ : Set (Site w)) := fun y hy hyξ ↦
    hb (Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨y, hyξ, mem_neighbors_comm.1 hy⟩, hx⟩)
  simp only [flipRate, hx', ↓reduceIte, div_eq_zero_iff, mul_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact Or.inl (Or.inr fun y hy ↦ h y hy)

/-- **Double counting of boundary pairs.** For a finite configuration `ξ`, the numbers of
neighbours in `ξ`, summed over the outer boundary of `ξ`, add up to the number of ordered boundary
pairs of `ξ`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem sum_card_filter_outerBoundary (ξ : Finset (Site w)) :
    ∑ x ∈ outerBoundary ξ, ((neighbors w x).filter (· ∈ ξ)).card = boundaryPairs ξ := by
  have h1 : ∀ x ∈ outerBoundary ξ, ((neighbors w x).filter (· ∈ ξ)).card =
      ∑ y ∈ ξ, if y ∈ neighbors w x then 1 else 0 := by
    intro x _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [and_comm]
  have h2 : ∀ y ∈ ξ, ((neighbors w y).filter (· ∉ ξ)).card =
      ∑ x ∈ outerBoundary ξ, if y ∈ neighbors w x then 1 else 0 := by
    intro y hy
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [Finset.mem_filter, outerBoundary, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxξ⟩
      exact ⟨⟨⟨y, hy, hx⟩, hxξ⟩, mem_neighbors_comm.2 hx⟩
    · rintro ⟨⟨_, hxξ⟩, hx⟩
      exact ⟨mem_neighbors_comm.1 hx, hxξ⟩
  rw [Finset.sum_congr rfl h1, boundaryPairs, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- **Total creation rate of a finite clone.** For every `β` and every finite configuration `ξ`,
the flip rates summed over the outer boundary of `ξ` equal `(1 + β) B / d`, with `B` the number
of ordered boundary pairs and `d = degree w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem sum_flipRate_outerBoundary (β : ℝ) (ξ : Finset (Site w)) :
    ∑ x ∈ outerBoundary ξ, flipRate w β ↑ξ x = (1 + β) * boundaryPairs ξ / degree w := by
  have h : ∀ x ∈ outerBoundary ξ, flipRate w β ↑ξ x =
      (1 + β) * (((neighbors w x).filter (· ∈ ξ)).card : ℝ) / degree w := by
    intro x hx
    have hxξ : x ∉ ξ := (Finset.mem_sdiff.1 hx).2
    simp [flipRate, hxξ]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_card_filter_outerBoundary]

/-- **Total removal rate of a finite clone.** For every `β` and every finite configuration `ξ`,
the flip rates summed over `ξ` equal `B / d`, with `B` the number of ordered boundary pairs and
`d = degree w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem sum_flipRate_self (β : ℝ) (ξ : Finset (Site w)) :
    ∑ x ∈ ξ, flipRate w β ↑ξ x = boundaryPairs ξ / degree w := by
  have h : ∀ x ∈ ξ, flipRate w β ↑ξ x =
      (((neighbors w x).filter (· ∉ ξ)).card : ℝ) / degree w := by
    intro x hx
    simp [flipRate, hx]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, boundaryPairs, Nat.cast_sum]

/-- **A nonempty finite clone has a boundary.** Every nonempty finite configuration `ξ` has at
least one ordered boundary pair.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
theorem boundaryPairs_pos {ξ : Finset (Site w)} (hξ : ξ.Nonempty) : 0 < boundaryPairs ξ := by
  obtain ⟨x, hx, hmax⟩ := ξ.exists_max_image (fun z ↦ z.1) hξ
  have hy : x + (1, 0, 0) ∈ (neighbors w x).filter (· ∉ ξ) := by
    refine Finset.mem_filter.2 ⟨?_, fun h ↦ ?_⟩
    · rw [mem_neighbors, add_sub_cancel_left]
      simp [unitSteps, horizontalSteps]
    · have := hmax _ h
      simp at this
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, hx, Finset.card_pos.2 ⟨_, hy⟩⟩

/-- **Up-step fraction of the clone size of the biased voter model.** For `β ≥ 0` and a
nonempty finite configuration `ξ`, the total creation rate divided by the sum of the total
creation and removal rates equals `(1 + β) / (2 + β)`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, the sentence before
Eq. (1). -/
theorem birthFraction_eq (β : ℝ) (hβ : 0 ≤ β) {ξ : Finset (Site w)} (hξ : ξ.Nonempty) :
    (∑ x ∈ outerBoundary ξ, flipRate w β ↑ξ x) /
        ((∑ x ∈ outerBoundary ξ, flipRate w β ↑ξ x) + ∑ x ∈ ξ, flipRate w β ↑ξ x) =
      (1 + β) / (2 + β) := by
  rw [sum_flipRate_outerBoundary, sum_flipRate_self]
  have hb : (0 : ℝ) < boundaryPairs ξ := by exact_mod_cast boundaryPairs_pos hξ
  have hd : (0 : ℝ) < degree w := by exact_mod_cast degree_pos w
  have h2 : (0 : ℝ) < 2 + β := by linarith
  field_simp
  ring

end Dynamics

/-! ### Ruin equations of the clone-size walk -/

/-- **Minimal nonnegative solution of the ruin equations of the clone-size walk.** Let `β > 0`,
`p = (1 + β) / (2 + β)` and `q = 1 / (2 + β)`. The sequence `ρ ^ n` with `ρ = (1 + β)⁻¹` solves
`u (n + 1) = p u (n + 2) + q u n` for every `n`, and every `u : ℕ → ℝ` with `u 0 = 1`,
`u n ≥ 0` for every `n` and `u (n + 1) = p u (n + 2) + q u n` for every `n` satisfies
`ρ ^ n ≤ u n` for every `n`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eq. (1) and the two
sentences before it. -/
theorem ruin_minimal_solution (β : ℝ) (hβ : 0 < β) :
    (∀ n : ℕ, (1 + β)⁻¹ ^ (n + 1) =
        (1 + β) / (2 + β) * (1 + β)⁻¹ ^ (n + 2) + 1 / (2 + β) * (1 + β)⁻¹ ^ n) ∧
      ∀ u : ℕ → ℝ, u 0 = 1 → (∀ n, 0 ≤ u n) →
        (∀ n, u (n + 1) = (1 + β) / (2 + β) * u (n + 2) + 1 / (2 + β) * u n) →
        ∀ n, (1 + β)⁻¹ ^ n ≤ u n := by
  have h1 : 0 < 1 + β := by linarith
  have h2 : 0 < 2 + β := by linarith
  have hρ0 : 0 < (1 + β)⁻¹ := inv_pos.2 h1
  have hρ1 : (1 + β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have key : ∀ (A B : ℝ) (k : ℕ), (1 + β) / (2 + β) * (A + B * (1 + β)⁻¹ ^ (k + 2)) =
      A + B * (1 + β)⁻¹ ^ (k + 1) - 1 / (2 + β) * (A + B * (1 + β)⁻¹ ^ k) := by
    intro A B k
    have h1' : 1 + β ≠ 0 := h1.ne'
    have h2' : 2 + β ≠ 0 := h2.ne'
    rw [pow_succ, pow_succ]
    field_simp
    ring
  refine ⟨fun n ↦ ?_, fun u hu0 hun hrec n ↦ ?_⟩
  · have := key 0 1 n
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 - u 1) / (1 - (1 + β)⁻¹) := ⟨_, rfl⟩
  have hform : ∀ k, u k = (1 - B) + B * (1 + β)⁻¹ ^ k ∧
      u (k + 1) = (1 - B) + B * (1 + β)⁻¹ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [hu0], ?_⟩
      have hne : 1 - (1 + β)⁻¹ ≠ 0 := (sub_pos.2 hρ1).ne'
      have hB' : B * (1 - (1 + β)⁻¹) = 1 - u 1 := by rw [hB, div_mul_cancel₀ _ hne]
      rw [zero_add, pow_one]
      linear_combination hB'
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec k
      rw [ih.1, ih.2] at h
      have hp : (1 + β) / (2 + β) ≠ 0 := by positivity
      refine mul_left_cancel₀ hp ?_
      change (1 + β) / (2 + β) * u (k + 2) = _
      linear_combination -h - key (1 - B) B k
  have hA : 0 ≤ 1 - B := by
    by_contra hneg
    push Not at hneg
    have ht : Tendsto (fun k : ℕ ↦ (1 - B) + B * (1 + β)⁻¹ ^ k) atTop (𝓝 ((1 - B) + B * 0)) :=
      tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul B)
    rw [mul_zero, add_zero] at ht
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hneg)).exists
    have := hun N
    rw [(hform N).1] at this
    linarith
  rw [(hform n).1]
  have hpow : (1 + β)⁻¹ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  nlinarith [mul_nonneg hA (sub_nonneg.2 hpow)]

/-- **Survival probability from the ruin probability.** For `β > -1`,
`1 - (1 + β)⁻¹ = β / (1 + β)`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eq. (1). -/
theorem one_sub_inv_eq (β : ℝ) (hβ : -1 < β) : 1 - (1 + β)⁻¹ = β / (1 + β) := by
  have h : 1 + β ≠ 0 := by linarith
  field_simp
  ring

/-! ### The speed formula -/

/-- **Weak-selection speed formula** `p_w √(π w β) / √(log (1 / β))`. In Lean, `Real.sqrt` is `0`
on negative numbers and division by `0` gives `0`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1. -/
noncomputable def speedAsymptote (w : ℕ) (β : ℝ) : ℝ :=
  sameLayerProb w * √(π * w * β) / √(Real.log (1 / β))

/-- **Speed constant** `a_w = p_w √(π w)`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1. -/
noncomputable def speedConstant (w : ℕ) : ℝ := sameLayerProb w * √(π * w)

/-- **Selection scale** `h(β) = (1 / β) log (1 / β)`. In Lean, `1 / 0 = 0` and `log 0 = 0`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1. -/
noncomputable def selectionScale (β : ℝ) : ℝ := 1 / β * Real.log (1 / β)

/-- **`p_w` is positive.** `sameLayerProb w > 0` for every `w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eq. (6). -/
theorem sameLayerProb_pos (w : ℕ) : 0 < sameLayerProb w := by
  rw [sameLayerProb]
  split_ifs <;> norm_num

/-- **Two forms of the speed formula.** For every `w` and every `β > 0`,
`p_w √(π w β) / √(log (1 / β)) = a_w / √(h(β))`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1. -/
theorem speedAsymptote_eq (w : ℕ) {β : ℝ} (hβ : 0 < β) :
    speedAsymptote w β = speedConstant w / √(selectionScale β) := by
  have hπw : (0 : ℝ) ≤ π * w := by positivity
  rw [speedAsymptote, speedConstant, selectionScale, Real.sqrt_mul (one_div_nonneg.2 hβ.le),
    Real.sqrt_mul hπw, one_div, Real.sqrt_inv, mul_comm (√β)⁻¹, ← div_eq_mul_inv,
    div_div_eq_mul_div]
  ring

/-- **The speed formula is positive.** For every `w ≥ 1` and `0 < β < 1`,
`p_w √(π w β) / √(log (1 / β)) > 0`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1. -/
theorem speedAsymptote_pos {w : ℕ} (hw : 1 ≤ w) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < speedAsymptote w β := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hlog : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ0).2 hβ1)
  have := sameLayerProb_pos w
  unfold speedAsymptote
  positivity

/-- **Thickness factor of the speed formula.** For every `w` and `0 < β < 1`, the speed formula
for `w` layers divided by the speed formula for one layer equals `p_w √w`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Theorem 1 and the
caption of Fig. 3. -/
theorem speedAsymptote_div_speedAsymptote_one (w : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    speedAsymptote w β / speedAsymptote 1 β = sameLayerProb w * √w := by
  have hL : 0 < √(Real.log (1 / β)) :=
    Real.sqrt_pos.2 (Real.log_pos ((one_lt_div hβ0).2 hβ1))
  have hs : 0 < √(π * β) := Real.sqrt_pos.2 (by positivity)
  have h1 : sameLayerProb 1 = 1 := by simp [sameLayerProb]
  have hw : √(π * (w : ℝ) * β) = √(w : ℝ) * √(π * β) := by
    rw [show π * (w : ℝ) * β = w * (π * β) by ring, Real.sqrt_mul (Nat.cast_nonneg w)]
  simp only [speedAsymptote, h1, Nat.cast_one, mul_one, one_mul, hw]
  field_simp

/-- **The speed formula vanishes in the weak-selection limit.** For every `w`,
`p_w √(π w β) / √(log (1 / β)) → 0` as `β → 0⁺`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, the second sentence
before Theorem 1. -/
theorem tendsto_speedAsymptote (w : ℕ) : Tendsto (speedAsymptote w) (𝓝[>] 0) (𝓝 0) := by
  have hlog : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧ 1 ≤ Real.log (1 / β) := by
    have hlt : ∀ᶠ β in 𝓝[>] (0 : ℝ), β < Real.exp (-1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
    filter_upwards [hlt, self_mem_nhdsWithin] with β hβ hβ0
    refine ⟨hβ0, ?_⟩
    rw [one_div, Real.log_inv, le_neg]
    exact (Real.log_le_iff_le_exp hβ0).2 hβ.le
  have hup : Tendsto (fun β : ℝ ↦ sameLayerProb w * √(π * w * β)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun β : ℝ ↦ sameLayerProb w * √(π * w * β) := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [hlog] with β hβ
  have hnum : 0 ≤ sameLayerProb w * √(π * w * β) :=
    mul_nonneg (sameLayerProb_pos w).le (Real.sqrt_nonneg _)
  have hden : 1 ≤ √(Real.log (1 / β)) := by
    have := Real.sqrt_le_sqrt hβ.2
    rwa [Real.sqrt_one] at this
  rw [Real.norm_eq_abs, speedAsymptote, abs_of_nonneg (div_nonneg hnum (Real.sqrt_nonneg _))]
  exact div_le_self hnum hden

/-! ### The process and its asymptotic shape -/

/-- **Symmetries of `ℤ²` fixing the origin** for a set `X ⊆ ℝ²`: `(a, b) ∈ X` implies
`(-a, b) ∈ X`, `(a, -b) ∈ X` and `(-b, a) ∈ X`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, after Eq. (4). -/
def IsLatticeSymmetric (X : Set (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, (a, b) ∈ X → (-a, b) ∈ X ∧ (a, -b) ∈ X ∧ (-b, a) ∈ X

/-- **Biased voter process** on `ℤ² × ℤ_w` with selective advantage `β`, started from the
configuration `A`: a family `ξ t ω` of sets of type-1 sites, indexed by times `t ≥ 0` and
outcomes `ω` of a probability space `(Ω, P)` with a filtration `ℱ`, such that

* `ξ 0 ω = A` for every `ω`;
* `{ω : x ∈ ξ t ω}` is `ℱ t`-measurable for every `t` and every site `x`;
* for every `ω` and site `x`, the path `t ↦ (x ∈ ξ t ω)` is constant on `[t, t + ε)` for some
  `ε > 0`, for every `t`, and constant on `(t - ε, t)` for some `ε > 0`, for every `t > 0`;
* for every finite set of sites `F` and every `f` depending only on the types at `F`
  (`DependsOnSites`), the process
  `f(ξ t) - ∫₀ᵗ L f(ξ s) ds` is a martingale with respect to `ℱ` and `P`, where `L` is
  `generator w β F`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2. -/
structure IsBiasedVoterProcess (w : ℕ) (β : ℝ) {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (ξ : ℝ≥0 → Ω → Set (Site w))
    (A : Set (Site w)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  initial : ∀ ω, ξ 0 ω = A
  adapted : ∀ t x, MeasurableSet[ℱ t] {ω | x ∈ ξ t ω}
  rightConst : ∀ ω x t, ∀ᶠ s in 𝓝[≥] t, (x ∈ ξ s ω ↔ x ∈ ξ t ω)
  leftConst : ∀ ω x t, 0 < t → ∃ b : Prop, ∀ᶠ s in 𝓝[<] t, (x ∈ ξ s ω ↔ b)
  martingale : ∀ (F : Finset (Site w)) (f : Set (Site w) → ℝ), DependsOnSites F f →
    Martingale (fun t ω ↦ f (ξ t ω) - ∫ s in (0 : ℝ)..t, generator w β F f (ξ s.toNNReal ω))
      ℱ P

/-- **Eventual shape sandwich** of a path `S` of configurations around a set `X ⊆ ℝ²` with
tolerance `ε`: there is a time `t₀` such that, for all `t ≥ t₀`,

* every site whose horizontal part lies in `((1 - ε) t) • X` lies in `S t`, and
* the horizontal part of every site of `S t` lies in `((1 + ε) t) • X`.

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eqs. (2) and (4). -/
def HasShapeSandwich {w : ℕ} (S : ℝ≥0 → Set (Site w)) (X : Set (ℝ × ℝ)) (ε : ℝ) : Prop :=
  ∀ᶠ t : ℝ≥0 in atTop,
    (∀ z : Site w, horizontalPart z ∈ ((1 - ε) * (t : ℝ)) • X → z ∈ S t) ∧
      ∀ z ∈ S t, horizontalPart z ∈ ((1 + ε) * (t : ℝ)) • X

/-- **Asymptotic shape** of the biased voter model on `ℤ² × ℤ_w` with selective advantage `β`: a
convex set `X ⊆ ℝ²` with the symmetries of `ℤ²` fixing the origin (`IsLatticeSymmetric`) such
that, for every biased voter process `ξ` started from `{0}` on a probability space `Ω : Type`
(`IsBiasedVoterProcess`) and every `ε ∈ (0, 1)`, for `P`-almost every `ω` with `ξ t ω ≠ ∅` for
all `t`, the path `t ↦ ξ t ω` has the eventual shape sandwich around `X` with tolerance `ε`
(`HasShapeSandwich`).

Source: Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2, Eqs. (2) and (4), and
Section 6.11. -/
def IsAsymptoticShape (w : ℕ) (β : ℝ) (X : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ X ∧ IsLatticeSymmetric X ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (ξ : ℝ≥0 → Ω → Set (Site w)), IsBiasedVoterProcess w β P ℱ ξ {0} →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ ω ∂P, (∀ t, ξ t ω ≠ ∅) → HasShapeSandwich (fun t ↦ ξ t ω) X ε

end Domains.Biology.CancerGenomics.BiasedVoterStackedLattice
