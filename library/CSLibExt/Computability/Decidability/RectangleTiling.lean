/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Sort

/-!
# The finite rectangle tiling problem

Tile names come from a fixed countable alphabet, represented by natural numbers. An instance
prescribes two corner tiles and the allowed pairs of neighbours, but neither side length.
The decision predicate is `Cslib.Decidability.RectangleTilingProblem.AdmitsTiling`.
-/

@[expose] public section

namespace Cslib.Decidability

/-- An instance of the finite rectangle tiling problem. Each relation is a finite set of
ordered pairs of tiles, and the two distinguished tiles need not be distinct. -/
structure RectangleTilingProblem where
  /-- The available tile types. -/
  tiles : Finset ℕ
  /-- The tile required at the lower left. -/
  initial : ℕ
  /-- The tile required at the upper right. -/
  final : ℕ
  /-- Allowed pairs from left to right. -/
  horizontal : Finset (ℕ × ℕ)
  /-- Allowed pairs from bottom to top. -/
  vertical : Finset (ℕ × ℕ)
  /-- The initial tile is available. -/
  initial_mem : initial ∈ tiles
  /-- The final tile is available. -/
  final_mem : final ∈ tiles
  /-- Both endpoints of a horizontal match are available. -/
  horizontal_mem : ∀ e ∈ horizontal, e.1 ∈ tiles ∧ e.2 ∈ tiles
  /-- Both endpoints of a vertical match are available. -/
  vertical_mem : ∀ e ∈ vertical, e.1 ∈ tiles ∧ e.2 ∈ tiles

namespace RectangleTilingProblem

/-- A tiling of `[0,n] × [0,m]` places the prescribed tiles at the lower left and upper right,
and respects the horizontal and vertical relations on every internal edge. `Fin.castSucc` and
`Fin.succ` select the two ends of an edge without wrapping around the boundary. -/
def IsTiling (P : RectangleTilingProblem) {n m : ℕ}
    (f : Fin (n + 1) × Fin (m + 1) → P.tiles) : Prop :=
  (f (0, 0)).val = P.initial ∧ (f (Fin.last n, Fin.last m)).val = P.final ∧
    (∀ i : Fin n, ∀ j : Fin (m + 1),
      ((f (i.castSucc, j)).val, (f (i.succ, j)).val) ∈ P.horizontal) ∧
    ∀ i : Fin (n + 1), ∀ j : Fin m,
      ((f (i, j.castSucc)).val, (f (i, j.succ)).val) ∈ P.vertical

/-- **The finite rectangle tiling problem.** Given a finite set of tile names with designated
initial and final tiles and horizontal and vertical matching relations, does some rectangle
admit a tiling? The lower left and upper right must carry the initial and final tiles,
respectively. Each rightward and upward step must be an allowed match in its direction.
Both upper bounds are existentially quantified and may be zero. A single row or column is
allowed, and a single cell works exactly when the designated tiles coincide.

Source: [C. Lutz and F. Wolter, *The data complexity of description logic ontologies*
(§7, p. 37)][lutzwolter2017datacomplexity] (not read; unverified). -/
def AdmitsTiling (P : RectangleTilingProblem) : Prop :=
  ∃ n m : ℕ, ∃ f : Fin (n + 1) × Fin (m + 1) → P.tiles, P.IsTiling f

open Encodable

/-- The table for an instance lists its tiles, the two corner names in order, and its
horizontal and vertical matches. The three lists are strictly increasing in the natural
number codes of their entries, and all names used belong to the first list. -/
def IsTable (t : List ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  let (tiles, initial, final, horizontal, vertical) := t
  tiles.Pairwise (fun x y => encode x < encode y) ∧
    horizontal.Pairwise (fun x y => encode x < encode y) ∧
    vertical.Pairwise (fun x y => encode x < encode y) ∧
    initial ∈ tiles ∧ final ∈ tiles ∧
    (∀ e ∈ horizontal, e.1 ∈ tiles ∧ e.2 ∈ tiles) ∧
    ∀ e ∈ vertical, e.1 ∈ tiles ∧ e.2 ∈ tiles

/-- Instances correspond bijectively to well-formed tables: sorting the three finite sets
chooses a unique presentation, and converting the lists back to finite sets recovers them. -/
def equivTable : RectangleTilingProblem ≃ Subtype IsTable where
  toFun P := by
    have sorted {α : Type} [Encodable α] (s : Finset α) :
        (s.sort (encode' α ⁻¹'o (· ≤ ·))).Pairwise (fun x y => encode x < encode y) :=
      ((s.pairwise_sort _).and (s.sort_nodup _)).imp fun h =>
        lt_of_le_of_ne h.1 (fun he => h.2 (encode_injective he))
    refine ⟨(P.tiles.sort (encode' ℕ ⁻¹'o (· ≤ ·)), P.initial, P.final,
      P.horizontal.sort (encode' _ ⁻¹'o (· ≤ ·)), P.vertical.sort (encode' _ ⁻¹'o (· ≤ ·))),
      sorted _, sorted _, sorted _, ?_⟩
    simpa only [Finset.mem_sort] using
      And.intro P.initial_mem ⟨P.final_mem, P.horizontal_mem, P.vertical_mem⟩
  invFun t := by
    obtain ⟨⟨tiles, i, f, h, v⟩, _, _, _, hi, hf, hh, hv⟩ := t
    exact ⟨tiles.toFinset, i, f, h.toFinset, v.toFinset, by simpa using hi, by simpa using hf,
      by simpa using hh, by simpa using hv⟩
  left_inv P := by simp
  right_inv t := by
    have sorted {α : Type} [Encodable α] [DecidableEq α] {l : List α}
        (hl : l.Pairwise (fun x y => encode x < encode y)) :
        l.toFinset.sort (encode' α ⁻¹'o (· ≤ ·)) = l := by
      have hn : l.Nodup := hl.imp fun h e => (ne_of_lt h) (congrArg encode e)
      exact (List.toFinset_sort _ hn).mpr (hl.imp fun h => le_of_lt h)
    obtain ⟨⟨tiles, i, f, h, v⟩, ht, hh, hv, _⟩ := t
    apply Subtype.ext
    simp only [sorted ht, sorted hh, sorted hv]

open Primrec in
/-- The test for canonical order and membership of all tile names in a rectangle tiling table
is primitive recursive. -/
theorem primrec_isTable : PrimrecPred IsTable := by
  -- Compare each head with every entry of the tail, then check the tail recursively.
  have sorted {α : Type} [Primcodable α] :
      PrimrecPred (fun l : List α => l.Pairwise (fun x y => encode x < encode y)) := by
    have hlt : PrimrecRel (fun x y : α => encode x < encode y) :=
      (nat_lt.comp (Primrec.encode.comp fst) (Primrec.encode.comp snd)).primrecRel
    have hstep : Primrec (fun p : α × List α × Bool =>
        decide (∀ y ∈ p.2.1, encode p.1 < encode y) && p.2.2) :=
      Primrec.and.comp (hlt.swap.forall_mem_list.comp (fst.comp snd) fst).decide (snd.comp snd)
    apply Primrec.primrecPred
    refine (list_rec .id (const true) (hstep.comp₂ .right)).of_eq ?_
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [id_eq] at *
      rw [ih]
      simp
  have mem : PrimrecRel (fun (x : ℕ) (l : List ℕ) => x ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq fun _ _ => by simp
  have edge : PrimrecRel (fun (e : ℕ × ℕ) (l : List ℕ) => e.1 ∈ l ∧ e.2 ∈ l) :=
    ((mem.comp (fst.comp fst) snd).and (mem.comp (snd.comp fst) snd)).primrecRel
  have h : Primrec fun t : List ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) => t.2.2.2 :=
    snd.comp (snd.comp snd)
  exact (sorted.comp fst).and <| (sorted.comp (fst.comp h)).and <|
    (sorted.comp (snd.comp h)).and <| (mem.comp (fst.comp snd) fst).and <|
    (mem.comp (fst.comp (snd.comp snd)) fst).and <|
    (edge.forall_mem_list.comp (fst.comp h) fst).and (edge.forall_mem_list.comp (snd.comp h) fst)

/-- A primitive recursive coding of rectangle tiling instances by natural numbers, via the
canonical table. Decoding checks the table, including both designated tile names. -/
instance instPrimcodable : Primcodable RectangleTilingProblem :=
  letI : DecidablePred IsTable := fun t => by unfold IsTable; infer_instance
  letI := Primcodable.subtype primrec_isTable
  Primcodable.ofEquiv _ equivTable

end RectangleTilingProblem

end Cslib.Decidability
