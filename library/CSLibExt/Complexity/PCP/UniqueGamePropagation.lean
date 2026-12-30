/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WellFounded

/-!
# Label propagation for unique games

The edge lists have the form used by `IsUniqueGame`. The propagation rule below specifies
which output to compute, not its running time. It selects the least successful label at the
least vertex of each component, or failure if any component has no such label. Reachability
in the graph of vertex-label pairs allows traversal in either direction along an input edge.

Source: ATLAS, *Satisfiable unique games are decidable in polynomial time* (proof sketch).
The tie breaking and machine input and output formats are conventions here.
-/

@[expose] public section

namespace Cslib.Complexity.PCP.UniqueGamePropagation

open Cslib.Computability.Machines.WordRAM

variable {V L : ℕ} (E : List (ℕ × ℕ × List ℕ))

/-- **Connectivity for label propagation.** Two vertices of `Fin V` are joined if one can
walk between them along edges of `E`, ignoring orientations and tables. The empty walk
is allowed. -/
def Joined : Fin V → Fin V → Prop :=
  Relation.EqvGen fun u v => ∃ π, (u.val, v.val, π) ∈ E

/-- **Root for label propagation.** The least vertex in the undirected component of
`v : Fin V` in the edge list `E`. -/
noncomputable def root (v : Fin V) : Fin V :=
  wellFounded_lt.min {u | Joined E v u} ⟨v, .refl _⟩

/-- **Reachability of vertex-label pairs.** Walks on `Fin V × Fin L` use zero or more
table entries of edges in `E`. An entry `π[a] = b` on `u → v` links `(u, a)` to `(v, b)`
in both directions. -/
def Reaches : Fin V × Fin L → Fin V × Fin L → Prop :=
  Relation.EqvGen fun x y => ∃ π, (x.1.val, y.1.val, π) ∈ E ∧ π[x.2.val]? = some y.2.val

/-- **Successful seeds for label propagation.** The labels in `Fin L` at `r : Fin V` from
which propagation along the tables in `E` reaches exactly one label at every vertex whose
component root is `r`. -/
def seeds (L : ℕ) (r : Fin V) : Set (Fin L) :=
  {a | ∀ v : Fin V, root E v = r → ∃! b, Reaches E (r, a) (v, b)}

/-- **Output of label propagation.** For `V` vertices, `L` labels and edge list `E`, failure
means some component has no successful seed. On success, each vertex gets the label reached
from its component root with that root's least successful seed. -/
def Result : Option (Fin V → Fin L) → Prop
  | none => ∃ v : Fin V, ¬(seeds E L (root E v)).Nonempty
  | some f => ∀ v : Fin V, ∃ a, IsLeast (seeds E L (root E v)) a ∧
      Reaches E (root E v, a) (v, f v)

/-- For every edge list `E` and all vertex and label counts `V, L`, exactly one option
satisfies the propagation rule, including when the vertex or label set is empty. -/
theorem existsUnique_result (V L : ℕ) : ∃! out : Option (Fin V → Fin L), Result E out := by
  classical
  by_cases h : ∀ v : Fin V, (seeds E L (root E v)).Nonempty
  · have pick (v : Fin V) : ∃ b, ∃ a, IsLeast (seeds E L (root E v)) a ∧
        Reaches E (root E v, a) (v, b) := by
      have ha := wellFounded_lt.min_mem _ (h v)
      obtain ⟨b, hb, -⟩ := ha v rfl
      exact ⟨b, _, ⟨ha, fun _ hx => le_of_not_gt (wellFounded_lt.not_lt_min _ hx)⟩, hb⟩
    choose f hf using pick
    refine ⟨some f, hf, ?_⟩
    rintro (_ | g) hg
    · obtain ⟨v, hv⟩ := hg
      exact (hv (h v)).elim
    congr 1
    funext v
    obtain ⟨a, ha, hga⟩ := hg v
    obtain ⟨b, hb, hfb⟩ := hf v
    obtain rfl := ha.unique hb
    exact (ha.1 v rfl).unique hga hfb
  · obtain ⟨v, hv⟩ := not_forall.mp h
    refine ⟨none, ⟨v, hv⟩, ?_⟩
    rintro (_ | f) hf
    · rfl
    obtain ⟨a, ha, -⟩ := hf v
    exact (hv ⟨a, ha.1⟩).elim

/-- If propagation on `E` with `L` labels and `V` vertices returns `f`, then for any edge
`(u, v, π)` in `E` whose entry at `f u` is a label `b : Fin L`, the label at `v` is `b`. -/
theorem Result.map_edge {f : Fin V → Fin L} (hf : Result E (some f)) {u v : Fin V}
    {π : List ℕ} {b : Fin L} (he : (u.val, v.val, π) ∈ E) (hb : π[(f u).val]? = some b.val) :
    f v = b := by
  have huv : Joined E u v := .rel _ _ ⟨π, he⟩
  have hr : root E u = root E v := by
    unfold root
    congr 1
    ext w
    exact ⟨fun h => .trans _ _ _ (.symm _ _ huv) h, fun h => .trans _ _ _ huv h⟩
  obtain ⟨a, ha, hu⟩ := hf u
  obtain ⟨c, hc, hv⟩ := hf v
  rw [hr] at ha hu
  obtain rfl := ha.unique hc
  exact (ha.1 v rfl).unique hv (.trans _ _ _ hu (.rel _ _ ⟨π, he, hb⟩))

/-- If each table of `E` has distinct entries and `f : Fin V → Fin L` satisfies every edge
with both endpoints in range (the table maps the tail label to the head label), then
propagation cannot fail. -/
theorem not_result_none_of_labelling (f : Fin V → Fin L) (hπ : ∀ e ∈ E, e.2.2.Nodup)
    (hf : ∀ (u v : Fin V) (π : List ℕ), (u.val, v.val, π) ∈ E →
      π[(f u).val]? = some (f v).val) : ¬Result E (none : Option (Fin V → Fin L)) := by
  have lift (u v : Fin V) (h : Joined E u v) : Reaches E (u, f u) (v, f v) := by
    induction h with
    | rel i j e =>
      obtain ⟨π, he⟩ := e
      exact .rel _ _ ⟨π, he, hf i j π he⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have agree (x y : Fin V × Fin L) (h : Reaches E x y) : f x.1 = x.2 ↔ f y.1 = y.2 := by
    induction h with
    | rel x y e =>
      obtain ⟨π, he, hb⟩ := e
      have ht := hf x.1 y.1 π he
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ht
      rw [Fin.ext_iff, ← List.Nodup.getElem?_inj hi (hπ _ he), ht, hb, Option.some.injEq,
        Fin.ext_iff]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rintro ⟨v, hv⟩
  apply hv
  refine ⟨f (root E v), ?_⟩
  intro u hu
  rw [← hu]
  have h : Joined E u (root E u) := wellFounded_lt.min_mem {w | Joined E u w} ⟨u, .refl _⟩
  exact ⟨f u, lift _ _ (.symm _ _ h), fun b hb => ((agree _ _ hb).mp rfl).symm⟩

/-- The nonzero entries of `f : Fin V → Fin L`, as vertex-label pairs in vertex order.
An omitted vertex has label zero. This avoids listing a long run of isolated zeroes when
`V` is encoded in binary. -/
def sparseLabels (f : Fin V → Fin L) : List (ℕ × ℕ) :=
  ((List.finRange V).filter fun v => (f v).val != 0).map fun v => (v.val, (f v).val)

/-- For any labelling `f` of `V` vertices by `L` labels, a pair with vertex `v : Fin V`
and natural number `a` occurs in its sparse list exactly when `a` is the nonzero label there. -/
theorem mem_sparseLabels (f : Fin V → Fin L) (v : Fin V) (a : ℕ) :
    (v.val, a) ∈ sparseLabels f ↔ (f v).val ≠ 0 ∧ (f v).val = a := by
  simp [sparseLabels, ← Fin.ext_iff]

/-- **Word-RAM input for unique games.** For `L` labels, `V` vertices and edge list `E`,
write the three counts, the two endpoints and table of each edge, then explicit vertex and
label ranges. Thus even isolated vertices and labels of edgeless games contribute to the
input length. -/
def inputWords (L V : ℕ) : List ℕ :=
  L :: V :: E.length :: (E.flatMap (fun e => e.1 :: e.2.1 :: e.2.2) ++ List.range V ++ List.range L)

/-- **Word-RAM time and output for unique games.** Given a program `p`, edge list `E`,
`V` vertices, `L` labels, width offset `k`, time constant `C` and proposed output `out`,
the execution specification on `n` input words uses
`w = ⌊log₂ n⌋ + 1 + k` bits and all `2^w` cells. The input must fit without truncation.
The run must halt within `C * (1 + L * (V + E.length))` instructions, with register zero
holding zero for failure or one for success, and on success the first `V` cells holding the
labels of `out` in vertex order. This specifies the run, not correctness of `out`. -/
def Runs (p : List Instruction) (k C : ℕ) (out : Option (Fin V → Fin L)) : Prop :=
  let input := inputWords E L V
  let w := fun n : ℕ => n.log2 + 1 + k
  let S := fun n => 2 ^ w n
  (∀ a ∈ input, a < S input.length) ∧
  ∃ t, ∃ s : State (w input.length) (S input.length),
    RunsIn p w S (fun i : Fin input.length => BitVec.ofNat _ (input.get i)) t s ∧
    t ≤ C * (1 + L * (V + E.length)) ∧
    match out with
    | none => (s.reg 0).toNat = 0
    | some f => (s.reg 0).toNat = 1 ∧
        ∀ v, ∃ i, i.val = v.val ∧ (s.mem i).toNat = (f v).val

end Cslib.Complexity.PCP.UniqueGamePropagation
