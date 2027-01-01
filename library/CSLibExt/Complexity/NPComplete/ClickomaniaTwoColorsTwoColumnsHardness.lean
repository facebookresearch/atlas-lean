/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLICKOMANIA with two colors and two columns is NP-complete

Source:
A. Adler, E. D. Demaine, A. Hesterberg, Q. Liu and M. Rudoy, "Clickomania is hard, even with
two colors and columns", in J. Beineke and J. Rosenhouse (eds.), *The Mathematics of Various
Entertaining Subjects, Vol. 2*, Princeton University Press (2017),
doi:10.23943/princeton/9780691171920.003.0018, Theorem 1.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Reduction

/-!
# SAT reduces to CLICKOMANIA with two colors and two columns

INSTANCE: a rectangular board with at most two columns, initially full of square blocks, each
colored one of at most two colors.
QUESTION: can all blocks be removed by Clickomania moves (click a group of at least two blocks;
the group disappears, blocks above fall, empty columns are removed)?

This is CLICKOMANIA (`ClickomaniaWanted`, the rules of Biedl et al.) restricted to the class
`Clickomania(2, 2)` of Adler, Demaine, Hesterberg, Liu and Rudoy (Section 2: "a grid of tiles
with at most `w` columns and `c` different colors"), which they prove NP-complete (Theorem 1);
their construction is "perfectly rectangular in shape" (Section 4.1), so the parent's
rectangular, initially full boards suffice. The board, the moves and the question are the
parent's (`Clickomania.Board`, `Clickomania.Move`, `Clickomania.ClickomaniaFeasible`);
`WellFormed` is the parent's plus the restriction: at most two columns, and every block has
one of two colors `a` and `b`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). The definitions are in
`CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsDefs`, and membership in
`Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsMemNP`.

## Credit
The NP-hardness is the result of Adler, Demaine, Hesterberg, Liu and Rudoy, and the board follows
the plan of theirs. The construction here differs from the published one at the gates and in the
sizes of the gadgets. This formalization makes no claim of independence or priority.

## Map of the proof
- **Source problem.** SAT reduces to 3-PARTITION with polynomially bounded numbers
  (`ThreePartition.satDec_polyManyOneRed_threePartition_bounded`), so the numbers can be written
  in unary. Adding an offset `K = 2|u| + n + 1` to every item (`|u|` the unary bound, `n` the
  number of items) turns 3-PARTITION into `Internal.SumOrd`: some order of the items has the
  prefix sums `T, 2T, …, mT` (`Internal.threePartition_iff_sumOrd`, in `Internal.Reduction`).
  Items and target are then multiplied by `K²`, which changes nothing (`Internal.sumOrd_mul`).
- **The board** (`Internal.board`, in `Internal.Board`): two columns, colors `0` (white) and `1`
  (red). From the bottom: a checkerboard base of height `2m`; an input region with one red stack
  of `4a_i` tiles per item and a balancer; then, for each target `jT`, a verification gadget
  between two red gates and a white separator.
- **Polynomial time** (`Internal.Build`, `Internal.BuildPoly`): the board with run lengths cut at a
  polynomial bound is computed by `Internal.buildBoard`, and equals the board on nonempty valid
  inputs. When there are no items, `Internal.buildBoard` returns `[[0, 0]]`.
- **States of a play** (`Internal.Pieces`, `Internal.Rows`, `Internal.State`): each tile carries
  the name of its piece, and a state is the set of the pieces still there. `Internal.shift`
  compares the heights of the two columns below a gadget.
- **One click** (`Internal.Groups`, `Internal.Base`, `Internal.Geometry`, `Internal.Whole`,
  `Internal.Input`, `Internal.Click`, `Internal.Step`): a connected set of tiles of one color that
  no other tile of its color touches is a group (`Internal.Groups`). In the checkerboard base,
  whose two columns differ in height by at most one, only the top tile of each column can touch a
  tile of its color (`Internal.Base`). So a click takes at most these two, and the heights still
  differ by at most one afterwards. A click removes whole pieces (`Internal.whole`) and leaves a
  valid state (`Internal.val_aft`). A gate keeps two white units apart only when the totals match
  (`Internal.Cert`). As long as only stacks and whites of gadgets have gone, this says that the
  clicked stacks add up to the target of the gadget. A click on a white tile of the left base
  column takes a separator, or the whites of a gadget whose separator has already gone
  (`Internal.step_aft`).
- **Soundness** (`Internal.Plays`, `Internal.Sound`): the left base column has `m` white tiles, so
  `m` such clicks are needed, one for each gadget. Hence none of them takes two separators, and
  for every gadget the totals match at some moment (`Internal.Play.cert`). The balancer is then
  still there (`Internal.Play.cert_b`), and while it is, every separator but possibly the last one
  stays (`Internal.Play.no_waste`, `Internal.Play.sep_stays`). Once the white input unit is gone,
  the stacks that are left go in one click (`Internal.Play.Rst_after`). So this unit is still there
  at that moment, except possibly for the last gadget. It follows that the clicked stacks add up
  to `jT` at some moment, for every `j` (`Internal.sound`).
- **Completeness** (`Internal.TwoRuns`, `Internal.Activate`, `Internal.Finish`,
  `Internal.Complete`): click the stacks block by block, and after each block the whites of the
  next gadget, whose gates are then aligned; then clear the board from the bottom
  (`Internal.complete`).
- **This module** assembles the reduction: `gadget` and the final theorem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyConst polyEncode)
open Clickomania

-- A unary bound on the numbers, and a 3-PARTITION instance.
private abbrev Bounded := List Bool × ThreePartition.ThreePartitionInstance

-- One column of two white tiles: a yes-instance.
private theorem feasible_two_whites : ClickomaniaFeasible [[0, 0]] := by
  have hadj : SameColorAdj [[0, 0]] (0, 0) (0, 1) := by
    unfold SameColorAdj colorAt
    decide
  have hg0 : InGroup [[0, 0]] (0, 0) (0, 0) := .refl
  have hg1 : InGroup [[0, 0]] (0, 0) (0, 1) := .single hadj
  refine .single ?_
  unfold Move
  refine ⟨(0, 0), by unfold colorAt; rfl, ⟨(0, 1), by decide, hg1⟩, ?_⟩
  unfold click
  simp [List.range_succ, hg0, hg1]

-- The board of a bounded instance: built in polynomial time, and, when the bound holds, a solvable
-- two-color two-column instance exactly when the 3-PARTITION instance is a yes-instance.
private theorem gadget : ∃ build : Bounded → Board, PolyRaw build ∧
    ∀ (u : List Bool) (l : List ℕ) (B : ℕ), B ≤ u.length → (∀ a ∈ l, a ≤ u.length) →
      (ThreePartition.WellFormed (l, B) ∧ ThreePartition.ThreePartitionFeasible (l, B) ↔
        WellFormed (build (u, (l, B))) ∧ ClickomaniaFeasible (build (u, (l, B)))) := by
  refine ⟨Internal.buildBoard, Internal.pBuild, fun u l B hB hl => ?_⟩
  set K := Internal.sizeN (u, (l, B)) with hKdef
  set F := Internal.facOf (u, (l, B)) with hFdef
  have hitems : Internal.itemsOf (u, (l, B)) = (l.map (· + K)).map (F * ·) := by
    simp only [Internal.itemsOf, List.map_map]
    exact List.map_congr_left fun v hv => by
      simp only [Function.comp_apply]; rw [min_eq_left (hl v hv)]
  have htgt : Internal.tgtOf (u, (l, B)) = F * (B + 3 * K) := by
    simp only [Internal.tgtOf, min_eq_left hB]; rfl
  have hK : 2 * u.length < K := by simp [hKdef, Internal.sizeN]
  have hFK : F = K * K := rfl
  have hKpos : 0 < K := by omega
  have hF : 0 < F := by rw [hFK]; exact Nat.mul_pos hKpos hKpos
  have hKF : K ≤ F := by rw [hFK]; exact Nat.le_mul_of_pos_left _ hKpos
  by_cases hn0 : l.length = 0
  · have hl0 : l = [] := List.eq_nil_of_length_eq_zero hn0
    subst hl0
    have hb : Internal.buildBoard (u, ([], B)) = [[0, 0]] := by simp [Internal.buildBoard]
    rw [hb]
    have h3p : ThreePartition.WellFormed ([], B) ∧
        ThreePartition.ThreePartitionFeasible ([], B) :=
      ⟨rfl, [], rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun t ht => absurd ht (by simp)⟩
    have hwf : WellFormed [[0, 0]] := by
      refine ⟨⟨by simp, fun col hc => ?_⟩, by simp, 0, 0, fun col hc v hv => ?_⟩
      · simp only [List.mem_singleton] at hc
        subst hc
        simp
      · simp only [List.mem_singleton] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> simp
    exact iff_of_true h3p ⟨hwf, feasible_two_whites⟩
  · by_cases hv : Internal.validOf (u, (l, B)) = true
    · have hv' := hv
      simp only [Internal.validOf, Bool.and_eq_true, decide_eq_true_eq] at hv'
      obtain ⟨hn3, hS⟩ := hv'
      have hm : l.length = 3 * Internal.mOf (u, (l, B)) := by simp only [Internal.mOf]; omega
      have hm1 : 1 ≤ Internal.mOf (u, (l, B)) := by omega
      have hmK : 3 * Internal.mOf (u, (l, B)) + 1 ≤ K := by
        simp only [hKdef, Internal.sizeN]; omega
      have hpos : ∀ v ∈ Internal.itemsOf (u, (l, B)), 1 ≤ v := fun v hv => by
        rw [hitems, List.mem_map] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨w', -, rfl⟩ := List.mem_map.1 hw
        exact Nat.mul_pos hF (by omega)
      have hT3 : 3 * K ≤ Internal.tgtOf (u, (l, B)) := by
        rw [htgt]
        exact (Nat.le_mul_of_pos_left _ hF).trans (Nat.mul_le_mul_left _ (by omega))
      have hM : Internal.mOf (u, (l, B)) * (Internal.mOf (u, (l, B)) + 6) + 1 < 4 * F := by
        have h1 : (3 * Internal.mOf (u, (l, B)) + 1) * (3 * Internal.mOf (u, (l, B)) + 1) ≤ F := by
          rw [hFK]; exact Nat.mul_le_mul hmK hmK
        nlinarith
      have hbig : Internal.mOf (u, (l, B)) + 5 ≤ 4 * (Internal.itemsOf (u, (l, B))).sum := by
        have h1 : Internal.tgtOf (u, (l, B)) ≤ (Internal.itemsOf (u, (l, B))).sum := by
          rw [hS]; exact Nat.le_mul_of_pos_left _ hm1
        omega
      rw [Internal.buildBoard_eq hn0 hv, Internal.board_feasible_iff hm1 (by omega) hpos hS
        (htgt ▸ Dvd.intro _ rfl) (fun v hv => by
          rw [hitems, List.mem_map] at hv
          obtain ⟨w, -, rfl⟩ := hv
          exact Dvd.intro _ rfl) hM hbig, hitems, htgt, Internal.sumOrd_mul hF,
        ← Internal.threePartition_iff_sumOrd hl hB hK hm]
      exact ⟨fun h => ⟨Internal.board_wellFormed hm1, h.2⟩,
        fun h => ⟨by simp only [ThreePartition.WellFormed]; omega, h.2⟩⟩
    · have hb : Internal.buildBoard (u, (l, B)) = [] := by
        simp only [Bool.not_eq_true] at hv
        simp [Internal.buildBoard, hn0, hv]
      rw [hb]
      refine iff_of_false (fun h => hv ?_) (fun h => h.1.1.1 rfl)
      obtain ⟨hwf, hf⟩ := h
      have hsum := Internal.sum_of_threePartition hf
      simp only [ThreePartition.WellFormed] at hwf
      simp only [Internal.validOf, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have e0 : ((l.map (· + K)).map (F * ·)).sum = F * (l.map (· + K)).sum := by
        have := List.sum_map_mul_left (l := l.map (· + K)) (f := fun x => x) (r := F)
        rwa [List.map_id'] at this
      rw [hitems, htgt, e0, List.sum_map_add, List.map_id', hsum]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, Internal.mOf]
      have e : l.length = 3 * (l.length / 3) := by omega
      rw [e, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
      ring

/-- **SAT reduces to CLICKOMANIA with two colors and two columns.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Adler, Demaine, Hesterberg, Liu and Rudoy (2017), Theorem
1. -/
public theorem satDec_polyManyOneRed_clickomaniaTwoColorsTwoColumns :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clickomaniaTwoColorsTwoColumnsDec := by
  obtain ⟨f, hf, hsat, p, hp⟩ :=
    ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  obtain ⟨C, hC, hCe⟩ : PolyCanonical ThreePartition.ThreePartitionInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have hdec : PolyDecodable ThreePartition.ThreePartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  obtain ⟨build, hbuild, hiff⟩ := gadget
  obtain ⟨G, hG, hGe⟩ := hbuild
  -- The bound `p(|x|)`, in unary.
  let u : List Bool → List Bool := fun x => List.replicate (p.eval x.length) true
  have hu : IsPolyTime u := polyReplicate _
  -- A bit string that does not decode goes to the empty board, a no-instance.
  have hdecide : ∀ b : Board, clickomaniaTwoColorsTwoColumnsDec (bitEncode b) = true ↔
      WellFormed b ∧ ClickomaniaFeasible b := fun b => by
    simp [clickomaniaTwoColorsTwoColumnsDec]
  refine ⟨fun x => if (bitDecode (α := ThreePartition.ThreePartitionInstance) (f x)).isSome then
      G (delimit (bitEncode (u x)) ++ C (f x)) else bitEncode ([] : Board),
    polyIte (hdec _ hf) ((polyPack (hu.comp polyEncode) (hf.comp hC)).comp hG) (polyConst _),
    fun x => ?_⟩
  rw [hsat x, Bool.eq_iff_iff]
  simp only [ThreePartition.threePartitionDec]
  cases hi : bitDecode (α := ThreePartition.ThreePartitionInstance) (f x) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdecide]
    simp [WellFormed, Clickomania.WellFormed]
  | some i =>
    obtain ⟨l, B⟩ := i
    obtain ⟨hl, hB⟩ := hp x (l, B) hi
    have hux : (u x).length = p.eval x.length := by simp [u]
    simp only [Option.isSome_some, ↓reduceIte, decide_eq_true_eq]
    rw [hCe _ _ hi, ← PolyRaw.encode_pair, hGe, hdecide]
    exact hiff (u x) l B (by omega) fun a ha => (hl a ha).trans (by omega)

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns
