/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.Basic
import CSLibExt.Computability.Decidability.DominoSnakeGroups
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Basic

namespace CSLibExtTest.DominoSnakeGroups

open Cslib.Decidability.DominoSnake
open scoped Pointwise

/-! ### Shared facts -/

/- The index `0` is the only index of `[0, 0]`. -/
private theorem eq_zero_of_mem_interval_zero (i : (SnakeDomain.interval 0 0).carrier) :
    (i : ℤ) = 0 := by
  obtain ⟨i, hi⟩ := i
  simp only [SnakeDomain.carrier, Set.mem_Icc] at hi
  change i = 0
  omega

/- The indices of `[0, 1]` are `0` and `1`. -/
private theorem eq_zero_or_eq_one_of_mem_interval (i : (SnakeDomain.interval 0 1).carrier) :
    (i : ℤ) = 0 ∨ (i : ℤ) = 1 := by
  obtain ⟨i, hi⟩ := i
  simp only [SnakeDomain.carrier, Set.mem_Icc] at hi
  change i = 0 ∨ i = 1
  omega

/- A tile at a single point is a snake of every tileset graph. -/
private theorem isSnake_point {G : Type*} [Group G] {S : Finset G} {A : Type*} [Finite A]
    (Γ : TilesetGraph S A) (g : G) (a : A) :
    Γ.IsSnake (.interval 0 0) (fun _ ↦ g) (fun _ ↦ a) := by
  refine ⟨fun i j _ ↦ Subtype.ext ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [eq_zero_of_mem_interval_zero i, eq_zero_of_mem_interval_zero j]
  all_goals
    rw [eq_zero_of_mem_interval_zero i, eq_zero_of_mem_interval_zero j] at hij
    omega

/- In `ℤ`, consecutive values of `i ↦ i` differ by `1`. -/
private theorem int_step {a b : ℤ} (h : b = a + 1) :
    (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b = Multiplicative.ofAdd (1 : ℤ) := by
  rw [← ofAdd_neg, ← ofAdd_add, h]
  congr 1
  omega

/- In `ℤ/n`, consecutive values of `i ↦ i mod n` differ by `1`. -/
private theorem zmod_step {n : ℕ} {a b : ℤ} (h : b = a + 1) :
    (Multiplicative.ofAdd (a : ZMod n))⁻¹ * Multiplicative.ofAdd (b : ZMod n) =
      Multiplicative.ofAdd 1 := by
  rw [← ofAdd_neg, ← ofAdd_add, h]
  congr 1
  push_cast
  exact neg_add_cancel_left _ _

/-! ### `ℤ` with the generator `1` -/

private abbrev Z := Multiplicative ℤ

private def oneSet : Finset Z := {Multiplicative.ofAdd 1}

private theorem ofAdd_one_mem :
    Multiplicative.ofAdd (1 : ℤ) ∈ (oneSet : Set Z) ∪ (oneSet : Set Z)⁻¹ :=
  Or.inl (by simp [oneSet])

/- One tile, with a loop at it for each label `1` and `-1`. -/
private def loopGraph : TilesetGraph oneSet Unit where
  edges := {e | e.2.2 ∈ (oneSet : Set Z) ∪ (oneSet : Set Z)⁻¹}
  label_mem _ _ _ h := h
  symm _ _ _ h := inv_mem_of_mem_sides h

-- The identity map of `ℤ` is the skeleton of a bi-infinite snake.
example : InfiniteSnakeProblem loopGraph := by
  refine ⟨fun i ↦ Multiplicative.ofAdd (i : ℤ), fun _ ↦ (),
    ⟨fun i j h ↦ Subtype.ext (Multiplicative.ofAdd.injective h),
      fun i j hij ↦ ⟨_, ofAdd_one_mem, ?_⟩, fun i j hij ↦ ?_⟩⟩
  · rw [← int_step hij, mul_inv_cancel_left]
  · change _ ∈ (oneSet : Set Z) ∪ (oneSet : Set Z)⁻¹
    rw [int_step hij]
    exact ofAdd_one_mem

-- A snake on `[0, 0]` connects every element to itself.
example : SnakeReachabilityProblem loopGraph 1 1 :=
  ⟨0, fun _ ↦ 1, fun _ ↦ (), isSnake_point loopGraph 1 (), rfl, rfl⟩

-- An ouroboros has length at least `3`: the backtrack `1, s, 1` is not one.
example (ω : (SnakeDomain.interval 0 2).carrier → Z) (ζ : _ → Unit) :
    ¬ loopGraph.IsOuroboros 2 ω ζ :=
  fun h ↦ absurd h.three_le (by decide)

/- The graph with one tile and no edge. -/
private def noEdgeGraph : TilesetGraph oneSet Unit where
  edges := ∅
  label_mem _ _ _ h := h.elim
  symm _ _ _ h := h.elim

-- Without edges, no snake goes from `1` to the generator.
example : ¬ SnakeReachabilityProblem noEdgeGraph 1 (Multiplicative.ofAdd 1) := by
  rintro ⟨n, ω, ζ, hs, h₀, hₙ⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (1 : Z) = Multiplicative.ofAdd 1 := h₀.symm.trans hₙ
    exact absurd (congrArg Multiplicative.toAdd h) (by simp)
  · exact Set.notMem_empty _ (hs.edge_mem ⟨0, by simp [SnakeDomain.carrier]⟩
      ⟨1, by simp [SnakeDomain.carrier]; omega⟩ (by simp))

/-! ### Seeded variants on `ℤ` -/

/- Two tiles, with a loop at `true` for each label `1` and `-1`, and no edge at `false`. -/
private def trueLoopGraph : TilesetGraph oneSet Bool where
  edges := {e | e.1 = true ∧ e.2.1 = true ∧ e.2.2 ∈ (oneSet : Set Z) ∪ (oneSet : Set Z)⁻¹}
  label_mem _ _ _ h := h.2.2
  symm _ _ _ h := ⟨h.2.1, h.1, inv_mem_of_mem_sides h.2.2⟩

-- The seed `true`, which has loops, starts a bi-infinite snake; the seed `false` starts none.
example : SeededInfiniteSnakeProblem trueLoopGraph true ∧
    ¬ SeededInfiniteSnakeProblem trueLoopGraph false := by
  refine ⟨⟨fun i ↦ Multiplicative.ofAdd (i : ℤ), fun _ ↦ true,
    ⟨fun i j h ↦ Subtype.ext (Multiplicative.ofAdd.injective h),
      fun i j hij ↦ ⟨_, ofAdd_one_mem, ?_⟩, fun i j hij ↦ ⟨rfl, rfl, ?_⟩⟩, rfl⟩, ?_⟩
  · rw [← int_step hij, mul_inv_cancel_left]
  · rw [int_step hij]
    exact ofAdd_one_mem
  · rintro ⟨ω, ζ, hs, h₀⟩
    obtain ⟨h, -⟩ := hs.edge_mem ⟨0, Set.mem_univ 0⟩ ⟨1, Set.mem_univ 1⟩ (by simp)
    exact absurd (h₀.symm.trans h) (by decide)

-- A one-point snake needs no edge, so from the seed `false` a snake connects `1` to itself; but
-- no snake from the seed `false` takes a step.
example : SeededSnakeReachabilityProblem trueLoopGraph false 1 1 ∧
    ¬ SeededSnakeReachabilityProblem trueLoopGraph false 1 (Multiplicative.ofAdd 1) := by
  refine ⟨⟨0, fun _ ↦ 1, fun _ ↦ false, isSnake_point trueLoopGraph 1 false, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨n, ω, ζ, hs, h₀, hₙ, hζ⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (congrArg Multiplicative.toAdd (h₀.symm.trans hₙ)) (by simp)
  · obtain ⟨h, -⟩ := hs.edge_mem ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩
      ⟨1, by simp [SnakeDomain.carrier]; omega⟩ (by simp)
    exact absurd (hζ.symm.trans h) (by decide)

/-! ### Codes -/

/- The letter standing for the generator `1`. -/
private def gen : Fin oneSet.card × Bool := (⟨0, by simp [oneSet]⟩, true)

private theorem generator_oneSet (i : Fin oneSet.card) :
    generator oneSet i = Multiplicative.ofAdd 1 :=
  Finset.mem_singleton.1 (oneSet.equivFin.symm i).2

private theorem wordValue_gen : wordValue oneSet [gen] = Multiplicative.ofAdd 1 := by
  simp [wordValue, FreeGroup.lift_mk, gen, generator_oneSet]

-- Words over `S ∪ S⁻¹` multiply the elements their letters stand for.
example : wordValue oneSet [gen, gen, (gen.1, false)] = Multiplicative.ofAdd 1 := by
  simp [wordValue, FreeGroup.lift_mk, gen, generator_oneSet]

/- Two tiles `0, 1` and the entry for the edge from `0` to `1` labeled by the generator. -/
private def pathCode : TilesetGraphCode oneSet.card := (2, [(0, 1, gen)])

-- The code has the edge it lists and its mirror edge.
example : (⟨0, by decide⟩, ⟨1, by decide⟩, Multiplicative.ofAdd 1) ∈
      (TilesetGraphCode.toTilesetGraph oneSet pathCode).edges ∧
    (⟨1, by decide⟩, ⟨0, by decide⟩, (Multiplicative.ofAdd 1)⁻¹) ∈
      (TilesetGraphCode.toTilesetGraph oneSet pathCode).edges :=
  ⟨⟨_, List.mem_singleton_self _, Or.inl ⟨rfl, rfl, wordValue_gen.symm⟩⟩,
    ⟨_, List.mem_singleton_self _, Or.inr ⟨rfl, rfl, by rw [wordValue_gen]⟩⟩⟩

-- The code has no loop.
example (a : Fin 2) (s : Z) :
    (a, a, s) ∉ (TilesetGraphCode.toTilesetGraph oneSet pathCode).edges := by
  rintro ⟨x, hx, ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩⟩ <;>
  · rw [List.mem_singleton.1 hx] at h₁ h₂
    simp only at h₁ h₂
    omega

/- The skeleton `0, 1` with the tiles `0, 1` is a snake of the code. -/
private theorem isSnake_path :
    (TilesetGraphCode.toTilesetGraph oneSet pathCode).IsSnake (.interval 0 (1 : ℕ))
      (fun i ↦ Multiplicative.ofAdd (i : ℤ))
      (fun i ↦ if (i : ℤ) = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) := by
  refine ⟨fun i j h ↦ Subtype.ext (Multiplicative.ofAdd.injective h),
    fun i j hij ↦ ⟨_, ofAdd_one_mem, ?_⟩, fun i j hij ↦ ?_⟩
  · rw [← int_step hij, mul_inv_cancel_left]
  · have hi : (i : ℤ) = 0 := by
      rcases eq_zero_or_eq_one_of_mem_interval j with h | h <;>
      rcases eq_zero_or_eq_one_of_mem_interval i with h' | h' <;> omega
    refine ⟨_, List.mem_singleton_self _, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp [hi]
    · simp [hij, hi]
    · rw [wordValue_gen]
      exact int_step hij

-- A snake of the code on `[0, 1]` connects the value of the empty word to that of the word `1`.
example : CodedSnakeReachabilityProblem oneSet (pathCode, [], [gen]) :=
  ⟨1, _, _, isSnake_path, by simp [wordValue], by simp [wordValue_gen]⟩

-- With the seed `0` that snake answers the seeded problem; the seed `2` names no tile of the code,
-- so the same instance with the seed `2` is a no-instance.
example : CodedSeededSnakeReachabilityProblem oneSet (pathCode, 0, [], [gen]) ∧
    ¬ CodedSeededSnakeReachabilityProblem oneSet (pathCode, 2, [], [gen]) :=
  ⟨⟨by decide, 1, _, _, isSnake_path, by simp [wordValue], by simp [wordValue_gen], by simp⟩,
    fun ⟨h, _⟩ ↦ absurd h (by decide)⟩

-- A seed that names no tile gives the answer no to the other seeded problems on codes too.
example : ¬ CodedSeededInfiniteSnakeProblem oneSet (pathCode, 2) ∧
    ¬ CodedSeededOuroborosProblem oneSet (pathCode, 2) :=
  ⟨fun ⟨h, _⟩ ↦ absurd h (by decide), fun ⟨h, _⟩ ↦ absurd h (by decide)⟩

-- The coded problems are predicates on `Primcodable` types, as decidability by multi-stack
-- machines asks.
example {G : Type*} [Group G] (S : Finset G) : Prop :=
  Cslib.Decidability.TM2Decidable (CodedInfiniteSnakeProblem S) ∧
    Cslib.Decidability.TM2Decidable (CodedSeededInfiniteSnakeProblem S) ∧
    Cslib.Decidability.TM2Decidable (CodedOuroborosProblem S) ∧
    Cslib.Decidability.TM2Decidable (CodedSeededOuroborosProblem S) ∧
    Cslib.Decidability.TM2Decidable (CodedSnakeReachabilityProblem S) ∧
    Cslib.Decidability.TM2Decidable (CodedSeededSnakeReachabilityProblem S)

/-! ### `ℤ/3`: ouroboros -/

private abbrev Z3 := Multiplicative (ZMod 3)

private def gen3 : Finset Z3 := {Multiplicative.ofAdd 1}

/- The triangle `0, 1, 2, 0` of `ℤ/3`. -/
private def triangle (i : (SnakeDomain.interval 0 (3 : ℕ)).carrier) : Z3 :=
  Multiplicative.ofAdd ((i : ℤ) : ZMod 3)

/- With the tile `a` at each vertex, the triangle is an ouroboros of length `3` of every tileset
graph with a loop at `a` labeled by the generator. -/
private theorem isOuroboros_triangle {A : Type*} [Finite A] (Γ : TilesetGraph gen3 A) (a : A)
    (h : (a, a, Multiplicative.ofAdd 1) ∈ Γ.edges) : Γ.IsOuroboros 3 triangle (fun _ ↦ a) := by
  show Γ.IsOuroboros 3 (fun i ↦ Multiplicative.ofAdd ((i : ℤ) : ZMod 3)) (fun _ ↦ a)
  refine ⟨le_rfl, ?_, ?_, rfl, fun i j hij ↦ ⟨Multiplicative.ofAdd 1, Or.inl (by simp [gen3]), ?_⟩,
    fun i j hij ↦ ?_⟩
  · rintro ⟨i, hi⟩ hi' ⟨j, hj⟩ hj' h
    replace hi' : i ≤ ((3 : ℕ) : ℤ) - 1 := hi'
    replace hj' : j ≤ ((3 : ℕ) : ℤ) - 1 := hj'
    simp only [SnakeDomain.carrier, Set.mem_Icc] at hi hj
    have hij := (ZMod.intCast_eq_intCast_iff' i j 3).1 (Multiplicative.ofAdd.injective h)
    exact Subtype.ext (show i = j by push_cast at hij hi' hj'; omega)
  · change Multiplicative.ofAdd ((0 : ℤ) : ZMod 3) = Multiplicative.ofAdd (((3 : ℕ) : ℤ) : ZMod 3)
    rw [Int.cast_natCast, ZMod.natCast_self, Int.cast_zero]
  · rw [← zmod_step hij, mul_inv_cancel_left]
  · rw [zmod_step hij]
    exact h

/- One tile, with a loop at it for each label `1` and `-1`. -/
private def triangleGraph : TilesetGraph gen3 Unit where
  edges := {e | e.2.2 ∈ (gen3 : Set Z3) ∪ (gen3 : Set Z3)⁻¹}
  label_mem _ _ _ h := h
  symm _ _ _ h := inv_mem_of_mem_sides h

-- The triangle `0, 1, 2, 0` of `ℤ/3` is an ouroboros of length `3`.
example : OuroborosProblem triangleGraph :=
  ⟨3, _, _, isOuroboros_triangle triangleGraph () (Or.inl (by simp [gen3]))⟩

/- Two tiles, with a loop at `true` for each label `1` and `-1`, and no edge at `false`. -/
private def trueLoopGraph3 : TilesetGraph gen3 Bool where
  edges := {e | e.1 = true ∧ e.2.1 = true ∧ e.2.2 ∈ (gen3 : Set Z3) ∪ (gen3 : Set Z3)⁻¹}
  label_mem _ _ _ h := h.2.2
  symm _ _ _ h := ⟨h.2.1, h.1, inv_mem_of_mem_sides h.2.2⟩

-- The triangle tiled by `true` answers the seeded ouroboros problem for the seed `true`; no
-- ouroboros starts at the seed `false`.
example : SeededOuroborosProblem trueLoopGraph3 true ∧
    ¬ SeededOuroborosProblem trueLoopGraph3 false := by
  refine ⟨⟨3, _, _, isOuroboros_triangle _ true ⟨rfl, rfl, Or.inl (by simp [gen3])⟩, rfl⟩, ?_⟩
  rintro ⟨n, ω, ζ, ho, h₀⟩
  have h3 := ho.three_le
  obtain ⟨h, -⟩ := ho.edge_mem ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩
    ⟨1, by simp [SnakeDomain.carrier]; omega⟩ (by simp)
  exact absurd (h₀.symm.trans h) (by decide)

/-! ### Wang tiles of `ℤ²` -/

/- The Wang tile of `ℤ²` with color `1` on its side `(1, 0)` and `0` on the others. -/
private def eastTile : GroupWangTile standardGenerators ℕ :=
  fun σ ↦ if (σ : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (1, 0) then 1 else 0

/- The Wang tile of `ℤ²` with color `1` on its side `(-1, 0)` and `0` on the others. -/
private def westTile : GroupWangTile standardGenerators ℕ :=
  fun σ ↦ if (σ : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (-1, 0) then 1 else 0

-- The classical Wang tile of `eastTile` has color `1` on its east edge only.
example : eastTile.toClassical = ⟨0, 1, 0, 0⟩ := by
  simp [eastTile, GroupWangTile.toClassical]

-- `eastTile` and then `westTile` match across `(1, 0)`: east edge `1` meets west edge `1`.
example : eastTile.Matches westTile (Multiplicative.ofAdd (1, 0)) :=
  (GroupWangTile.matches_iff_toClassical _ _).1.2
    (by simp [eastTile, westTile, GroupWangTile.toClassical])

-- Across a side that is not its own inverse a tile need not match itself.
example : ¬ eastTile.Matches eastTile (Multiplicative.ofAdd (1, 0)) := fun h ↦ by
  have h' := (GroupWangTile.matches_iff_toClassical _ _).1.1 h
  simp [eastTile, GroupWangTile.toClassical] at h'

/-! ### Wang tiles and tileset graphs

`TilesetGraph.exists_wangTiles_isSnake_iff` assumes that `S` is nonempty and has no element of
order `2`; the source states it for every `(G, S)`. The hypotheses hold for `ℤ` with the
generator `1`, and the last two examples show that neither can be dropped, even for a generating
set: `ℤ/2` with its generator, and the trivial group with the empty set. -/

example : ∃ (τ : Finset (GroupWangTile oneSet ℕ)) (π : τ → Unit), ∀ (I : SnakeDomain)
    (ω : I.carrier → Z) (ζ : I.carrier → Unit),
      loopGraph.IsSnake I ω ζ ↔ ∃ ζ' : I.carrier → τ, IsWangSnake τ I ω ζ' ∧ π ∘ ζ' = ζ := by
  refine TilesetGraph.exists_wangTiles_isSnake_iff ⟨_, Finset.mem_singleton_self _⟩
    (fun s hs h ↦ ?_) loopGraph
  rw [Finset.mem_singleton.1 hs] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by simp)

private abbrev Z2 := Multiplicative (ZMod 2)

private def gen2 : Finset Z2 := {Multiplicative.ofAdd 1}

private def noEdgeGraph2 : TilesetGraph gen2 Unit where
  edges := ∅
  label_mem _ _ _ h := h.elim
  symm _ _ _ h := h.elim

-- In `ℤ/2` the generator has order `2`: every Wang tile matches itself across it, so a nonempty
-- set of Wang tiles has a snake on the skeleton `0, 1`, while the one-tile graph without edges,
-- whose only tile is a snake on `[0, 0]`, has none.
example : ¬ ∃ (τ : Finset (GroupWangTile gen2 ℕ)) (π : τ → Unit), ∀ (I : SnakeDomain)
    (ω : I.carrier → Z2) (ζ : I.carrier → Unit),
      noEdgeGraph2.IsSnake I ω ζ ↔ ∃ ζ' : I.carrier → τ, IsWangSnake τ I ω ζ' ∧ π ∘ ζ' = ζ := by
  rintro ⟨τ, π, h⟩
  obtain ⟨ζ', -, -⟩ := (h _ _ _).1 (isSnake_point noEdgeGraph2 1 ())
  let θ := ζ' ⟨0, by simp [SnakeDomain.carrier]⟩
  let ω : (SnakeDomain.interval 0 1).carrier → Z2 := fun i ↦ Multiplicative.ofAdd (i : ZMod 2)
  have hw : IsWangSnake τ (.interval 0 1) ω (fun _ ↦ θ) := by
    refine ⟨fun i j hij ↦ Subtype.ext ?_,
      fun i j hij ↦ ⟨Multiplicative.ofAdd 1, Or.inl (by simp [gen2]), ?_⟩, fun i j hij ↦ ?_⟩
    · have h' := (ZMod.intCast_eq_intCast_iff' i j 2).1 (Multiplicative.ofAdd.injective hij)
      have := eq_zero_or_eq_one_of_mem_interval i
      have := eq_zero_or_eq_one_of_mem_interval j
      push_cast at h'
      omega
    · rw [← zmod_step hij, mul_inv_cancel_left]
    · change GroupWangTile.Matches (θ : GroupWangTile gen2 ℕ) θ ((ω i)⁻¹ * ω j)
      rw [zmod_step hij]
      exact ⟨Or.inl (by simp [gen2]),
        congrArg (θ : GroupWangTile gen2 ℕ) (Subtype.ext (by decide))⟩
  exact Set.notMem_empty _ (((h _ _ (fun _ ↦ ())).2 ⟨_, hw, rfl⟩).edge_mem
    ⟨0, by simp [SnakeDomain.carrier]⟩ ⟨1, by simp [SnakeDomain.carrier]⟩ (by simp))

/- The empty subset of the trivial group, which generates it. -/
private def noGen : Finset Unit := ∅

example : Subgroup.closure (noGen : Set Unit) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun x ↦ by rw [Subsingleton.elim x 1]; exact one_mem _

private def noEdgeGraphBool : TilesetGraph noGen Bool where
  edges := ∅
  label_mem _ _ _ h := h.elim
  symm _ _ _ h := h.elim

-- For the trivial group with the empty set there is a single Wang tile, so it cannot stand for
-- both tiles of a graph.
example : ¬ ∃ (τ : Finset (GroupWangTile noGen ℕ)) (π : τ → Bool), ∀ (I : SnakeDomain)
    (ω : I.carrier → Unit) (ζ : I.carrier → Bool),
      noEdgeGraphBool.IsSnake I ω ζ ↔ ∃ ζ' : I.carrier → τ, IsWangSnake τ I ω ζ' ∧ π ∘ ζ' = ζ := by
  rintro ⟨τ, π, h⟩
  obtain ⟨ζ₁, -, h₁⟩ := (h _ _ _).1 (isSnake_point noEdgeGraphBool () true)
  obtain ⟨ζ₂, -, h₂⟩ := (h _ _ _).1 (isSnake_point noEdgeGraphBool () false)
  let i₀ : (SnakeDomain.interval 0 0).carrier := ⟨0, by simp [SnakeDomain.carrier]⟩
  have he : ζ₁ i₀ = ζ₂ i₀ := Subtype.ext (funext fun σ ↦ absurd σ.2 (by simp [noGen]))
  have e₁ : π (ζ₁ i₀) = true := congrFun h₁ i₀
  have e₂ : π (ζ₂ i₀) = false := congrFun h₂ i₀
  rw [he] at e₁
  exact absurd (e₁.symm.trans e₂) (by decide)

end CSLibExtTest.DominoSnakeGroups
