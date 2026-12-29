/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PairedMinCut

/-!
# Correctness of the MAXIMUM CUT instance map to minimum multiple s-t cut

Give each original edge unit weight, and replace it by the edge between opposite sides of its
endpoint pairs. The weight of the new cut is the complement of the number of original crossing
edges. The decision map rejects malformed inputs and thresholds larger than the edge count.

## References

* W. Pan, D. Gong, D. Sun, and H. Luo, *HICANCER: accurate and complete cancer genome phasing
  with Hi-C reads*, Scientific Reports 11 (2021), 6609, Methods, Definition 1 and Theorem 1.
-/

namespace CSLibExt.Complexity.NPComplete.PairedMinCut

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible maxCutDec)

private abbrev MaxWellFormed := MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed

private def liftMaxCutInstance (i : MaxCutInstance) : Instance :=
  (i.1, liftMaxCutEdges i, i.2.1.length - i.2.2)

private def maxCutChoice (S : Finset ℕ) : ℕ → Bool := fun i => decide (i ∈ S)

private def crossingFilter (choice : ℕ → Bool) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  edges.filter fun e => choice e.1 != choice e.2

private theorem weight_unit_eq_length (choice : ℕ → Bool) (edges : List (ℕ × ℕ)) :
    ordinaryCutWeight choice (edges.map fun e => (e, 1)) =
      (crossingFilter choice edges).length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    change (if choice e.1 != choice e.2 then 1 else 0) +
        ordinaryCutWeight choice (es.map fun e => (e, 1)) =
      ((e :: es).filter fun a => choice a.1 != choice a.2).length
    rw [ih]
    cases h : (choice e.1 != choice e.2) <;> simp [crossingFilter, h, Nat.add_comm]

private theorem lift_wellFormed (i : MaxCutInstance) (hi : MaxWellFormed i) :
    WellFormed (liftMaxCutInstance i) := by
  have hmap : (liftMaxCutEdges i).map Prod.fst =
      i.2.1.map fun e => ((e.1, true), (e.2, false)) := by
    simp [liftMaxCutEdges, liftEdges, List.map_map, Function.comp_def]
  constructor
  · change ((liftMaxCutEdges i).map Prod.fst).Nodup
    rw [hmap]
    exact hi.1.map (fun a b h => Prod.ext (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.2.1) h))
  · intro e he
    change e ∈ liftMaxCutEdges i at he
    simp only [liftMaxCutEdges, liftEdges, List.map_map, List.mem_map, Function.comp_def] at he
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨h₁, h₂, _, _⟩ := hi.2 a ha
    refine ⟨h₁, h₂, ?_, ?_⟩
    · simp
    · change ((a.2, false), (a.1, true)) ∉ (liftMaxCutEdges i).map Prod.fst
      rw [hmap]
      intro h
      obtain ⟨a', _, heq⟩ := List.mem_map.mp h
      exact Bool.noConfusion (congrArg (fun p => p.1.2) heq)

private theorem extendChoice_eq_of_lt {n : ℕ} (f : ℕ → Bool) {v : ℕ} (hv : v < n) :
    extendChoice (fun i : Fin n => f i) v = f v := by
  simp [extendChoice, hv]

private theorem crossing_len_of_maxFeasible {i : MaxCutInstance} (hi : MaxWellFormed i)
    (h : MaxCutFeasible i) :
    ∃ choice : Fin i.1 → Bool,
      i.2.2 ≤ (crossingFilter (extendChoice choice) i.2.1).length := by
  obtain ⟨S, _, cut, cut_sub, cut_len, crossing⟩ := h
  let choice : Fin i.1 → Bool := fun v => maxCutChoice S v
  let p : ℕ × ℕ → Bool := fun e => extendChoice choice e.1 != extendChoice choice e.2
  have hfilter : cut.filter p = cut := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨l, r, _, _⟩ := hi.2 e (cut_sub.subset he)
    change (extendChoice choice e.1 != extendChoice choice e.2) = true
    rw [show extendChoice choice e.1 = maxCutChoice S e.1 from extendChoice_eq_of_lt _ l,
      show extendChoice choice e.2 = maxCutChoice S e.2 from extendChoice_eq_of_lt _ r]
    rcases crossing e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [maxCutChoice, h₁, h₂]
  have hsub : cut.Sublist (crossingFilter (extendChoice choice) i.2.1) := by
    change cut.Sublist (i.2.1.filter p)
    simpa only [hfilter] using cut_sub.filter p
  exact ⟨choice, cut_len.trans hsub.length_le⟩

private theorem maxFeasible_of_crossing_len {i : MaxCutInstance} (hi : MaxWellFormed i)
    {choice : Fin i.1 → Bool} (h : i.2.2 ≤ (crossingFilter (extendChoice choice) i.2.1).length) :
    MaxCutFeasible i := by
  let S := (Finset.range i.1).filter (fun v => extendChoice choice v = true)
  let cut := crossingFilter (extendChoice choice) i.2.1
  have hsub : cut.Sublist i.2.1 := List.filter_sublist
  refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
    cut, hsub, h, ?_⟩
  intro e he
  obtain ⟨l, r, _, _⟩ := hi.2 e (hsub.subset he)
  have hc := (List.mem_filter.mp he).2
  cases h₁ : extendChoice choice e.1 <;> cases h₂ : extendChoice choice e.2 <;>
    simp_all [S, Finset.mem_filter]

private theorem lift_feasible_iff (i : MaxCutInstance) (hi : MaxWellFormed i)
    (hk : i.2.2 ≤ i.2.1.length) : Feasible (liftMaxCutInstance i) ↔ MaxCutFeasible i := by
  have identity (c : Fin i.1 → Bool) :
      cutWeight (extendChoice c) (liftMaxCutEdges i) +
        (crossingFilter (extendChoice c) i.2.1).length = i.2.1.length := by
    rw [← weight_unit_eq_length]
    exact cutWeight_liftMaxCutEdges_add_ordinary _ i
  constructor
  · rintro ⟨c, h⟩
    change cutWeight (extendChoice c) (liftMaxCutEdges i) ≤ i.2.1.length - i.2.2 at h
    apply maxFeasible_of_crossing_len hi (choice := c)
    have hs := Nat.add_le_add_right h i.2.2
    rw [Nat.sub_add_cancel hk, ← identity c] at hs
    exact Nat.le_of_add_le_add_left hs
  · intro h
    obtain ⟨c, hc⟩ := crossing_len_of_maxFeasible hi h
    refine ⟨c, ?_⟩
    change cutWeight (extendChoice c) (liftMaxCutEdges i) ≤ i.2.1.length - i.2.2
    apply Nat.le_sub_of_add_le
    rw [← identity c]
    exact Nat.add_le_add_left hc _

private def noInstance : Instance := (1, [(((0, true), (0, false)), 1)], 0)

private theorem noInstance_rejected : pairedMinCutDec (bitEncode noInstance) = false := by
  have h : ¬ Feasible noInstance := by
    rintro ⟨c, hc⟩
    change cutWeight (extendChoice c) [(((0, true), (0, false)), 1)] ≤ 0 at hc
    cases h : extendChoice c 0 <;> simp [cutWeight, crosses, selected, h] at hc
  cases he : pairedMinCutDec (bitEncode noInstance)
  · rfl
  · exact (h ((pairedMinCutDec_bitEncode_iff noInstance).mp he).2).elim

private theorem infeasible_of_bound_gt (i : MaxCutInstance) (h : i.2.1.length < i.2.2) :
    ¬ MaxCutFeasible i := by
  rintro ⟨_, _, cut, hsub, hcut, _⟩
  exact (not_le_of_gt h) (hcut.trans hsub.length_le)

/-- Map a bit string for MAXIMUM CUT to a bit string for minimum multiple s-t cut. If the
input decodes to a well-formed graph with threshold at most its edge count, form the graph
with one pair per vertex and one unit-weight edge between opposite sides of each endpoint
pair. Use the number of edges minus the input threshold as the new threshold. Otherwise
output the fixed no-instance with one required pair split by a unit edge and threshold zero.

Source: Pan, Gong, Sun and Luo, *Scientific Reports* 11 (2021), 6609, Theorem 1. -/
public def maxCutToPairedMinCut (x : List Bool) : List Bool :=
  match bitDecode (α := MaxCutInstance) x with
  | none => bitEncode noInstance
  | some i =>
    if (i.2.1.Nodup ∧ ∀ e ∈ i.2.1,
        e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧ i.2.2 ≤ i.2.1.length
      then bitEncode (liftMaxCutInstance i) else bitEncode noInstance

/-- The MAXIMUM CUT instance map preserves acceptance on every bit string, including
malformed input and thresholds greater than the edge count.

Source: Pan, Gong, Sun and Luo, *Scientific Reports* 11 (2021), 6609, Theorem 1. -/
public theorem maxCutDec_eq_pairedMinCutDec (x : List Bool) :
    maxCutDec x = pairedMinCutDec (maxCutToPairedMinCut x) := by
  classical
  cases hdecode : bitDecode (α := MaxCutInstance) x with
  | none => simpa only [maxCutDec, maxCutToPairedMinCut, hdecode] using noInstance_rejected.symm
  | some i =>
    simp only [maxCutDec, maxCutToPairedMinCut, hdecode]
    split
    · rename_i hvalid
      have hw : MaxWellFormed i := hvalid.1
      have hk := hvalid.2
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, pairedMinCutDec_bitEncode_iff, lift_feasible_iff i hw hk]
      simp [hw, lift_wellFormed i hw]
    · rename_i hbad
      by_cases hw : MaxWellFormed i
      · have hb : ¬ i.2.2 ≤ i.2.1.length := fun hk => hbad ⟨hw, hk⟩
        simp [hw, noInstance_rejected, infeasible_of_bound_gt i (Nat.lt_of_not_ge hb)]
      · simp [hw, noInstance_rejected]

end CSLibExt.Complexity.NPComplete.PairedMinCut
