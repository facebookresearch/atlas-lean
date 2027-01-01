/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.InstructionSelection.StructuralTilings

/-!
# Tilings of intermediate-code trees

A tiling combines a structural cover of a well-sorted intermediate-code tree
with a finite catalog of semantically valid schematic tiles. Arity-indexed
predicates let one pattern cover many operator symbols, including unbounded
families of literals or labels, and the emitter receives the matched tree.
Validity is relative to abstract IR and target instruction semantics.

## References

* Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 lecture
  notes (2022), “Mapping instructions to tiles”, “Tiles as translations”,
  “Tiling branches”, “Greedy tiling”, and “Optimal tiling”,
  <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>.
-/

public section

namespace Cslib.InstructionSelection

open FirstOrder

variable {L : Language} {Id Instr State Value : Type*}

/-- **Tilings of intermediate-code trees.** For a finite catalog of tile identifiers and
schematic descriptions, `Tiles` requires a structural cover and validity of every catalog entry.
A covered operator must satisfy its pattern node's predicate at the same arity. There need not
be finitely many operators, and an emitter receives the whole matched closed tree. Every operand
must be a well-sorted expression; a statement may occur only at the root. Recursively tile the
root match's holes in the same mode, give hole number `i` the fresh temporary `addr ++ [i]`, and
emit their code left to right before the instantiated root template. Expression roots return
`some addr` and statement roots return `none`. Each use contributes the fixed natural-number
cost of its catalog tile. With no holes their code and cost contributions are empty and zero;
an empty catalog has no tiling.

Validity is relative to the total IR expression evaluator `eval`, IR statement transformer
`effect`, and target instruction step `step` on the source state and temporary store. At every
well-sorted match, when the hole temporaries contain their IR values, executing the template
must preserve the source state and put the expression value into its result temporary, or
perform the statement's state transformation without a result. Both cases preserve temporaries
outside the tile's address prefix. Control effects can be represented in the state; no ISA is fixed.

Greedy mode (`greedy = true`) requires highest priority among all matching catalog entries before
attempting the holes; ties are allowed. Unrestricted mode (`greedy = false`) imposes no priority
comparison. A catalog is complete for a compiler if every well-sorted tree it produces has an
unrestricted tiling.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Mapping
instructions to tiles”, “Tiles as translations”, “Tiling branches”, “Greedy tiling”, and
“Optimal tiling”. -/
inductive Tiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool)
    (eval : L.Term Empty → State → Value) (effect : L.Term Empty → State → State)
    (step : State × (List Nat → Value) → Instr → State × (List Nat → Value)) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Tiling with a valid catalog.** A structural cover is a tiling if every entry in the
  catalog satisfies the template's value or effect specification and temporary frame condition. -/
  | intro {addr tree result code cost}
      (valid : ∀ id ∈ catalog, Tile.Valid returnsValue eval effect step (tile id))
      (cover : StructuralTiles catalog tile returnsValue greedy addr tree result code cost) :
      Tiles catalog tile returnsValue eval effect step greedy addr tree result code cost

/-- **Completeness from valid schematic primitive tiles.** Suppose every member of the finite
catalog is valid for the supplied IR and instruction semantics, and every ranked operator is
accepted by a catalog pattern with a hole at each immediate operand. The same entry can accept
arbitrarily many operators of its arity. Then every well-sorted tree has an unrestricted tiling
from any starting address `addr`: the result is `some addr` for an expression and `none` for a
statement. -/
theorem Tiles.exists_of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    {eval : L.Term Empty → State → Value} {effect : L.Term Empty → State → State}
    {step : State × (List Nat → Value) → Instr → State × (List Nat → Value)}
    (valid : ∀ id ∈ catalog, Tile.Valid returnsValue eval effect step (tile id))
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ accepts : L.Functions n → Prop,
      accepts op ∧ (tile id).pattern = .func accepts (fun _ ↦ .hole))
    {tree : L.Term Empty} {value : Bool} (sorted : WellSorted returnsValue tree value)
    (addr : List Nat) :
    ∃ code cost, Tiles catalog tile returnsValue eval effect step false addr tree
      (if value then some addr else none) code cost := by
  obtain ⟨code, cost, cover⟩ := StructuralTiles.exists_of_primitive_tiles primitive sorted addr
  exact ⟨code, cost, .intro valid cover⟩

/-- **Least-cost semantically valid tiling.** If a finite catalog of valid tiles admits an
unrestricted tiling of a well-sorted intermediate-code tree, then one of those tilings has additive
natural-number cost no larger than every other unrestricted tiling of the same tree.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Optimal
tiling”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>. -/
theorem Tiles.exists_optimal {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    {eval : L.Term Empty → State → Value} {effect : L.Term Empty → State → State}
    {step : State × (List Nat → Value) → Instr → State × (List Nat → Value)}
    {addr : List Nat} {tree : L.Term Empty} {result : Option (List Nat)}
    {code : List Instr} {cost : Nat}
    (tiled : Tiles catalog tile returnsValue eval effect step false addr tree result code cost) :
    ∃ optimalCode optimalCost,
      Tiles catalog tile returnsValue eval effect step false addr tree result optimalCode
        optimalCost ∧
      ∀ otherCode otherCost,
        Tiles catalog tile returnsValue eval effect step false addr tree result otherCode
          otherCost →
          optimalCost ≤ otherCost := by
  cases tiled with
  | intro valid cover =>
      obtain ⟨optimalCode, optimalCost, optimal, least⟩ := cover.exists_optimal
      refine ⟨optimalCode, optimalCost, .intro valid optimal, ?_⟩
      intro otherCode otherCost other
      cases other with
      | intro _ otherCover => exact least otherCode otherCost otherCover

/-- **Optimal tiling by the root-cost recurrence.** An intermediate-code tree has an
unrestricted tiling exactly when every catalog entry is semantically valid, a catalog tile matches
the tree's well-sorted root, and every hole of that match has an unrestricted tiling. When the tree
is tileable, some matching root tile has least-cost tilings at all of its holes; these
assemble into a whole-tree tiling whose cost is the sum of those costs and the root tile's cost,
no larger than the cost of any other whole-tree tiling or than the corresponding sum for any other
matching root tile with tileable holes. Thus no such root match means no tiling, while a successful
root match reconstructs a least-cost tiling from least-cost hole tilings.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Optimal
tiling”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>. -/
theorem Tiles.exists_iff_exists_optimal_root
    {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {k}, L.Functions k → Bool}
    {eval : L.Term Empty → State → Value} {effect : L.Term Empty → State → State}
    {step : State × (List Nat → Value) → Instr → State × (List Nat → Value)}
    {n : Nat} {op : L.Functions n} {args : Fin n → L.Term Empty} {addr : List Nat} :
    ((∃ code cost, Tiles catalog tile returnsValue eval effect step false addr (.func op args)
        (if returnsValue op then some addr else none) code cost) ↔
      ∃ id ∈ catalog, ∃ holes,
        Matches (tile id).pattern (.func op args) holes ∧
        WellSorted returnsValue (.func op args) (returnsValue op) ∧
        (∀ validId ∈ catalog, Tile.Valid returnsValue eval effect step (tile validId)) ∧
        ∀ i, ∃ code cost, Tiles catalog tile returnsValue eval effect step false
          (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) code cost) ∧
    ((∃ code cost, Tiles catalog tile returnsValue eval effect step false addr (.func op args)
        (if returnsValue op then some addr else none) code cost) →
      ∃ (id : Id) (holes : List (L.Term Empty))
        (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat),
        id ∈ catalog ∧
        Matches (tile id).pattern (.func op args) holes ∧
        WellSorted returnsValue (.func op args) (returnsValue op) ∧
        (∀ i, Tiles catalog tile returnsValue eval effect step false
            (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i) ∧
          ∀ otherCode otherCost,
            Tiles catalog tile returnsValue eval effect step false
              (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) otherCode otherCost →
              costs i ≤ otherCost) ∧
        (∀ validId ∈ catalog, Tile.Valid returnsValue eval effect step (tile validId)) ∧
        Tiles catalog tile returnsValue eval effect step false addr (.func op args)
          (if returnsValue op then some addr else none)
          ((List.ofFn codes).flatten ++ (tile id).emit (.func op args)
            (if returnsValue op then some addr else none)
            (List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]))
          ((List.ofFn costs).sum + (tile id).cost) ∧
        (∀ otherCode otherCost,
          Tiles catalog tile returnsValue eval effect step false addr (.func op args)
            (if returnsValue op then some addr else none) otherCode otherCost →
            (List.ofFn costs).sum + (tile id).cost ≤ otherCost) ∧
        ∀ otherId ∈ catalog, ∀ (otherHoles : List (L.Term Empty)),
          Matches (tile otherId).pattern (.func op args) otherHoles →
          ∀ (otherCodes : Fin otherHoles.length → List Instr)
            (otherCosts : Fin otherHoles.length → Nat),
            (∀ i, Tiles catalog tile returnsValue eval effect step false
              (addr ++ [i.val]) (otherHoles.get i) (some (addr ++ [i.val]))
                (otherCodes i) (otherCosts i)) →
            (List.ofFn costs).sum + (tile id).cost ≤
              (List.ofFn otherCosts).sum + (tile otherId).cost) := by
  constructor
  · constructor
    · rintro ⟨code, cost, tiled⟩
      cases tiled with
      | intro valid cover =>
          cases cover with
          | @cover id _ _ _ holes _ mem matched sorted _ codes costs children =>
              refine ⟨id, mem, holes, matched, sorted, valid, ?_⟩
              intro i
              exact ⟨codes i, costs i, .intro valid (children i)⟩
    · rintro ⟨id, mem, holes, matched, sorted, valid, childTiled⟩
      choose codes costs children using childTiled
      have childCovers : ∀ i, StructuralTiles catalog tile returnsValue false
          (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i) := by
        intro i
        cases children i with
        | intro _ cover => exact cover
      exact ⟨_, _, .intro valid (.cover mem matched sorted (by simp) codes costs childCovers)⟩
  · rintro ⟨code, cost, tiled⟩
    cases tiled with
    | intro valid cover =>
        obtain ⟨id, holes, codes, costs, mem, matched, sorted, optimalChildren,
          leastWhole, leastRoot⟩ := cover.exists_optimal_root
        have childCovers : ∀ i, StructuralTiles catalog tile returnsValue false
            (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i) :=
          fun i ↦ (optimalChildren i).1
        refine ⟨id, holes, codes, costs, mem, matched, sorted, ?_, valid,
          .intro valid (.cover mem matched sorted (by simp) codes costs childCovers), ?_, ?_⟩
        · intro i
          refine ⟨.intro valid (optimalChildren i).1, ?_⟩
          intro otherCode otherCost other
          cases other with
          | intro _ otherCover => exact (optimalChildren i).2 otherCode otherCost otherCover
        · intro otherCode otherCost other
          cases other with
          | intro _ otherCover => exact leastWhole otherCode otherCost otherCover
        · intro otherId otherMem otherHoles otherMatched otherCodes otherCosts otherChildren
          apply leastRoot otherId otherMem otherHoles otherMatched otherCodes otherCosts
          intro i
          cases otherChildren i with
          | intro _ otherCover => exact otherCover

end Cslib.InstructionSelection
