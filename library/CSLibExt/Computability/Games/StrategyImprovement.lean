/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.Attractor
public import CSLibExt.Computability.Games.Encoded
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Order.PiLex
public import Mathlib.Order.WithBot
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Strategy improvement with stopping in parity games

Eve is the even player. As in the parity-game API, each move carries the priority of its
source. We index the coordinates by the actual priorities, including zero: for the book's
priorities `1, …, D`, use `d = D + 1` with coordinate zero always empty. A stop traverses
no edge and therefore contributes no priority. Adam's choices are unrestricted, including
on repeated visits to the same vertex.

The binary words below specify the input and the observable rounds of Algorithm 2.4, not
an implementation. All references follow the numbering of arXiv:2305.10546v2 (2025).

## References

* [J. Fearnley and N. Fijalkow, *Parity Games*, in N. Fijalkow (ed.), *Games on Graphs*,
  Cambridge University Press, 2026 (§2.3, pp. 68–73)][fearnleyFijalkowParityGamesV2].
-/

@[expose] public section

namespace Cslib.Games.ParityGame.StrategyImprovement

open MetaMathlibExt.BitstringEncoding

/-- The number of traversals with priority `p`, indexed by the priority to distinguish
coordinates with opposite preferences.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69)][fearnleyFijalkowParityGamesV2]. -/
structure Count (p : ℕ) where
  /-- Number of occurrences. -/
  val : ℕ

/-- Eve prefers a larger count for even `p` and a smaller count for odd `p`.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69)][fearnleyFijalkowParityGamesV2]. -/
instance instLinearOrderCount (p : ℕ) : LinearOrder (Count p) :=
  if p % 2 = 0 then
    LinearOrder.lift' Count.val (by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Count.mk h)
  else
    LinearOrder.lift' (fun x => OrderDual.toDual x.val)
      (by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Count.mk (OrderDual.toDual.injective h))

/-- A vector of `d` natural counts or a greatest element. Colexicographic order compares
vectors at the largest differing priority, using that coordinate's parity-dependent order.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69)][fearnleyFijalkowParityGamesV2]. -/
abbrev Value (d : ℕ) := WithTop (Colex ((p : Fin d) → Count p.val))

variable {V : Type*} {n d : ℕ}

/-- Extending by priority `p` increments only its count and fixes the top element. Priorities
outside the vector leave it unchanged; the algorithm uses `p < d`.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Fact 2.2)][fearnleyFijalkowParityGamesV2]. -/
def extend (p : ℕ) : Value d → Value d :=
  WithTop.map fun x => toColex fun i =>
    if i.val = p then ⟨(ofColex x i).val + 1⟩ else ofColex x i

variable (G : ParityGame V) (U : Set V) (σ : V → Option V)

/-- A positional strategy with stopping on the subarena `U`. A selected successor must be a
legal move inside `U` from an Eve vertex. `none` means stop there, and is also the unique
padding on Adam vertices and outside `U`.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 68)][fearnleyFijalkowParityGamesV2]. -/
def Legal : Prop :=
  ∀ u v, σ u = some v → u ∈ U ∧ G.owner u = .even ∧ G.Move u v ∧ v ∈ U

/-- The moves inside `U` consistent with `σ`, labelled by the vertex departed. At an Eve
vertex only the selected edge remains, if any. At an Adam vertex every move inside `U` remains.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, pp. 68–70)][fearnleyFijalkowParityGamesV2]. -/
def arena : LTS V V where
  Tr u a v := a = u ∧ u ∈ U ∧ v ∈ U ∧ G.Move u v ∧ (G.owner u = .even → σ u = some v)

/-- A legal stopping strategy is admissible if every consistent infinite play satisfies
max-parity for Eve. Stopped plays impose no parity requirement.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Fact 2.3)][fearnleyFijalkowParityGamesV2]. -/
def Admissible : Prop :=
  Legal G U σ ∧ ∀ π, (arena G U σ).OmegaExecution π π → G.WonBy .even π

/-- Vertices left after removing Adam's attractor to the vertices on Adam-only cycles of
odd maximum priority. The all-stop strategy leaves only Adam moves. The departed vertices
of a simple cycle are distinct; the witness of its maximum rules out the empty walk.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Algorithm 2.4)][fearnleyFijalkowParityGamesV2]. -/
def live : Set V :=
  (G.attractor .odd {v | ∃ w : List V, (arena G Set.univ (fun _ => none)).MTr v w v ∧
    w.Nodup ∧ ∃ u ∈ w, Odd (G.priority u) ∧ ∀ a ∈ w, G.priority a ≤ G.priority u})ᶜ

/-- Evaluations from `v` against arbitrary, possibly history-dependent choices of Adam.
Each finite path ending where Eve stops contributes its priority counts in slots `0, …, d-1`;
each infinite path contributes top. In particular an immediate stop gives the zero vector.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, pp. 68–69)][fearnleyFijalkowParityGamesV2]. -/
def evaluations (d : ℕ) (v : V) : Set (Value d) :=
  {x | (∃ (w : List V) (u : V), (arena G U σ).MTr v w u ∧ u ∈ U ∧ G.owner u = .even ∧
      σ u = none ∧
      x = ↑(toColex fun i : Fin d => (⟨(w.map G.priority).count i.val⟩ : Count i.val))) ∨
    (x = ⊤ ∧ ∃ π, π 0 = v ∧ (arena G U σ).OmegaExecution π π)}

/-- A value table gives the greatest lower bound of all play evaluations at each vertex.
Outside `U` the set is empty, so the table is padded with top. This predicate does not assume
that every strategy has a value.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69)][fearnleyFijalkowParityGamesV2]. -/
def Values (μ : V → Value d) : Prop :=
  ∀ v, IsGLB (evaluations G U σ d v) (μ v)

/-- **Failure of the infimum without admissibility.** On two vertices with priorities below
`2` there is a legal but non-admissible stopping strategy with no infimum at vertex zero in
the original arena. In the example derived here Adam can loop at zero arbitrarily often
before moving to Eve, who stops. Each edge contributes another occurrence of priority one.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69, order and evaluation)][fearnleyFijalkowParityGamesV2]. -/
theorem exists_legal_without_infimum :
    ∃ (G : ParityGame (Fin 2)) (σ : Fin 2 → Option (Fin 2)),
      (∀ v, G.priority v < 2) ∧ Legal G Set.univ σ ∧ ¬ Admissible G Set.univ σ ∧
        ¬ ∃ x, IsGLB (evaluations G Set.univ σ 2 0) x := by
  let G : ParityGame (Fin 2) :=
    { owner := fun v => if v = 0 then .odd else .even
      Move := fun _ _ => True
      priority := fun _ => 1
      serial := fun v => ⟨v, trivial⟩ }
  let σ : Fin 2 → Option (Fin 2) := fun _ => none
  have step (v : Fin 2) : (arena G Set.univ σ).Tr 0 0 v :=
    ⟨rfl, Set.mem_univ _, Set.mem_univ _, trivial, by simp [G]⟩
  refine ⟨G, σ, fun _ => Nat.lt_succ_self 1, (fun _ _ h => nomatch h), ?_, ?_⟩
  · intro h
    obtain ⟨m, hm, hmax⟩ := h.2 ⟨fun _ => 0⟩ (fun _ => step 0)
    obtain ⟨i, hi⟩ := hmax.1.exists
    change 1 = m at hi
    exact Nat.not_even_one (hi.symm ▸ hm)
  · have paths (k : ℕ) : (arena G Set.univ σ).MTr 0 (List.replicate (k + 1) 0) 1 := by
      induction k with
      | zero => exact .stepL (step 1) .refl
      | succ k ih => rw [List.replicate_succ]; exact .stepL (step 0) ih
    rintro ⟨x, hx⟩
    have small (k : ℕ) : x ≤ (↑(toColex fun i : Fin 2 =>
        (⟨(List.replicate (k + 1) 1).count i.val⟩ : Count i.val)) : Value 2) := by
      apply hx.1
      exact Or.inl ⟨_, 1, paths k, Set.mem_univ _, rfl, rfl, by rw [List.map_replicate]⟩
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp ((small 0).trans_lt (WithTop.coe_lt_top _)).ne
    apply not_lt_of_ge (WithTop.coe_le_coe.mp (small (ofColex y 1).val))
    refine ⟨1, fun j hj => False.elim ((by decide : ∀ j : Fin 2, ¬ j > 1) j hj), ?_⟩
    change (ofColex y 1).val < (List.replicate ((ofColex y 1).val + 1) 1).count 1
    rw [List.count_replicate_self]
    exact Nat.lt_succ_self _

/-- An improving edge is a move within `U` from an Eve vertex whose successor value, extended
by the edge priority, is strictly better than the current value at the source.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 70)][fearnleyFijalkowParityGamesV2]. -/
def Improving (μ : V → Value d) (u v : V) : Prop :=
  u ∈ U ∧ G.owner u = .even ∧ G.Move u v ∧ v ∈ U ∧ μ u < extend (G.priority u) (μ v)

/-- Switch simultaneously on a nonempty set of improving edges. Each selected edge must be
the new choice at its source, so two distinct edges cannot be selected there. All other
choices stay unchanged.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Algorithm 2.4)][fearnleyFijalkowParityGamesV2]. -/
def Switch (μ : V → Value d) (σ' : V → Option V) : Prop :=
  ∃ S : Set (V × V), S.Nonempty ∧
    (∀ e ∈ S, Improving G U μ e.1 e.2 ∧ σ' e.1 = some e.2) ∧
    ∀ u, (∀ v, (u, v) ∉ S) → σ' u = σ u

/-- Binary input convention for strategy improvement: one row per vertex, in index order,
with the owner bit (false for Eve, true for Adam), binary priority and adjacency row, using
the standard bitstring encodings of lists and pairs. The number of rows determines the size,
even for the empty game. -/
def gameWord (H : EncodedParityGame n) : List Bool :=
  bitEncode (List.ofFn fun u => (H.owner u, H.priority u, List.ofFn (H.move u)))

open scoped Classical in
/-- Observable round of strategy improvement, encoded here as one row per vertex: membership
in `U`, the chosen successor plus one (zero for no choice), the value (top flag and count list,
empty for top), and the row of the improving-edge matrix. The encoding specifies what must
appear on the tape, not a procedure for computing it. -/
noncomputable def roundWord (G : ParityGame (Fin n)) (U : Set (Fin n))
    (σ : Fin n → Option (Fin n)) (μ : Fin n → Value d) : List Bool :=
  bitEncode (List.ofFn fun u =>
    (decide (u ∈ U), (σ u).elim 0 (fun v => v.val + 1),
      WithTop.recTopCoe (C := fun _ => Bool × List ℕ) (true, [])
        (fun x => (false, List.ofFn fun i => (ofColex x i).val)) (μ u),
      List.ofFn fun v => decide (Improving G U μ u v)))

end Cslib.Games.ParityGame.StrategyImprovement
