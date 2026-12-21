/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to three-colorability of C5-free graphs

The decision problem `threeColorabilityC5FreeDec` asks for a three-coloring of a
`WellFormed` graph with no induced five-cycle. The SAT reduction reuses the polynomial-time
edge-replacement transducer for graph coloring. Its outputs have no five-cycle: original
vertices are independent, each new vertex has at most one original neighbor, and adjacent
new vertices belong to the same group of three.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free.`
  `satDec_polyManyOneRed_threeColorabilityC5Free`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

/-- Well-formedness of an instance: a well-formed CHROMATIC NUMBER OF H-FREE GRAPHS instance for
`H = C_5` (a simple edge list, a positive bound, and no induced `C_5` in the graph) whose bound
is `K = 3`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  ChromaticNumberHFreeGraphs.WellFormed (SimpleGraph.cycleGraph 5) i ∧ i.2.2 = 3

open Classical in
/-- 3-COLORABILITY OF C5-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def threeColorabilityC5FreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

private def oldNeighbor : ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], _ => 0
  | c, (u, v) :: es, z =>
      if z = c ∨ z = c + 1 then u else if z = c + 2 then v
      else oldNeighbor (c + 3) es z

private def cellIndex (n z : ℕ) : ℕ := (z - n) / 3

private theorem gadget_invariants (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (k : ℕ),
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∀ e ∈ GraphColoring.Hardness.gad (n + 3 * k) es,
        (∀ z, z = e.1 ∨ z = e.2 → z < n ∨ n + 3 * k ≤ z) ∧
        ¬ (e.1 < n ∧ e.2 < n) ∧
        (e.1 < n → n ≤ e.2 → oldNeighbor (n + 3 * k) es e.2 = e.1) ∧
        (n ≤ e.1 → e.2 < n → oldNeighbor (n + 3 * k) es e.1 = e.2) ∧
        (n ≤ e.1 → n ≤ e.2 → cellIndex n e.1 = cellIndex n e.2) := by
  intro es
  induction es with
  | nil => simp [GraphColoring.Hardness.gad]
  | cons a es ih =>
    intro k hb e he
    have ha := hb a (by simp)
    have hb' : ∀ b ∈ es, b.1 < n ∧ b.2 < n :=
      fun b h => hb b (List.mem_cons_of_mem _ h)
    rw [GraphColoring.Hardness.gad, List.mem_append] at he
    rcases he with he | he
    · simp only [GraphColoring.Hardness.gadget, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;>
        simp [oldNeighbor, cellIndex] <;> omega
    · have hshift : n + 3 * k + 3 = n + 3 * (k + 1) := by omega
      obtain ⟨hstart, hno, hleft, hright, hcell⟩ := ih (k + 1) hb' e
        (by rwa [hshift] at he)
      have howner (z : ℕ) (hz : n ≤ z) (hedge : z = e.1 ∨ z = e.2) :
          oldNeighbor (n + 3 * k) (a :: es) z =
            oldNeighbor (n + 3 * (k + 1)) es z := by
        have hlarge := hstart z hedge
        have : n + 3 * k + 3 ≤ z := by
          rcases hlarge with h | h <;> omega
        simp only [oldNeighbor]
        have h0 : ¬ (z = n + 3 * k ∨ z = n + 3 * k + 1) := by omega
        have h2 : ¬ z = n + 3 * k + 2 := by omega
        simp only [h0, h2, ite_false, hshift]
      refine ⟨?_, hno, ?_, ?_, hcell⟩
      · intro z hz
        have h := hstart z hz
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · intro h1 h2
        rw [howner e.2 h2 (Or.inr rfl)]
        exact hleft h1 h2
      · intro h1 h2
        rw [howner e.1 h1 (Or.inl rfl)]
        exact hright h1 h2

private theorem four_in_cell {n a b c d : ℕ}
    (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) (hd : n ≤ d)
    (hab : cellIndex n a = cellIndex n b) (hbc : cellIndex n b = cellIndex n c)
    (hcd : cellIndex n c = cellIndex n d) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  simp only [cellIndex] at hab hbc hcd
  omega

private theorem target_no_five_cycle {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ¬ (SimpleGraph.cycleGraph 5).IsIndContained
      (GraphColoring.Graph (GraphColoring.Hardness.target n es)) := by
  rintro ⟨f⟩
  let v (i : Fin 5) : ℕ := (f i).val
  have hedge (i j : Fin 5) (h : (SimpleGraph.cycleGraph 5).Adj i j) :
      ¬ (v i < n ∧ v j < n) ∧
      (v i < n → n ≤ v j → oldNeighbor n es (v j) = v i) ∧
      (n ≤ v i → v j < n → oldNeighbor n es (v i) = v j) ∧
      (n ≤ v i → n ≤ v j → cellIndex n (v i) = cellIndex n (v j)) := by
    have hf := f.map_rel_iff.mpr h
    change f i ≠ f j ∧
      ((v i, v j) ∈ GraphColoring.Hardness.gad n es ∨
       (v j, v i) ∈ GraphColoring.Hardness.gad n es) at hf
    rcases hf.2 with he | he
    · simpa using (gadget_invariants n es 0 hb (v i, v j) he).2
    · obtain ⟨_, hn, hl, hr, hc⟩ := gadget_invariants n es 0 hb (v j, v i) he
      simp only [Nat.mul_zero, Nat.add_zero] at hn hl hr hc
      exact ⟨fun h => hn ⟨h.2, h.1⟩, fun h1 h2 => hr h2 h1,
        fun h1 h2 => hl h2 h1, fun h1 h2 => (hc h2 h1).symm⟩
  have separated (i j : Fin 5) (hi : v i < n) (hj : v j < n) : i = j := by
    have common (k : Fin 5) (hik : (SimpleGraph.cycleGraph 5).Adj i k)
        (hjk : (SimpleGraph.cycleGraph 5).Adj j k) : i = j := by
      have hk : n ≤ v k := by
        have := (hedge i k hik).1
        omega
      apply f.injective
      apply Fin.ext
      exact ((hedge i k hik).2.1 hi hk).symm.trans ((hedge j k hjk).2.1 hj hk)
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim ((hedge _ _ (by decide)).1 ⟨hi, hj⟩)
    | exact common 0 (by decide) (by decide)
    | exact common 1 (by decide) (by decide)
    | exact common 2 (by decide) (by decide)
    | exact common 3 (by decide) (by decide)
    | exact common 4 (by decide) (by decide)
  have crowded (a b c d : Fin 5) (hdist : [a, b, c, d].Nodup)
      (ha : n ≤ v a) (hb : n ≤ v b) (hc : n ≤ v c) (hd : n ≤ v d)
      (hab : (SimpleGraph.cycleGraph 5).Adj a b)
      (hbc : (SimpleGraph.cycleGraph 5).Adj b c)
      (hcd : (SimpleGraph.cycleGraph 5).Adj c d) : False := by
    have hp := four_in_cell ha hb hc hd ((hedge a b hab).2.2.2 ha hb)
      ((hedge b c hbc).2.2.2 hb hc) ((hedge c d hcd).2.2.2 hc hd)
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals
      have heq := f.injective (Fin.ext hp)
      simp [heq] at hdist
  by_cases h : ∃ i, v i < n
  · obtain ⟨i, hi⟩ := h
    have hn (j : Fin 5) (hj : j ≠ i) : n ≤ v j :=
      Nat.le_of_not_gt (fun hj' => hj (separated j i hj' hi))
    fin_cases i
    · exact crowded 1 2 3 4 (by decide) (hn 1 (by decide)) (hn 2 (by decide))
        (hn 3 (by decide)) (hn 4 (by decide)) (by decide) (by decide) (by decide)
    · exact crowded 2 3 4 0 (by decide) (hn 2 (by decide)) (hn 3 (by decide))
        (hn 4 (by decide)) (hn 0 (by decide)) (by decide) (by decide) (by decide)
    · exact crowded 3 4 0 1 (by decide) (hn 3 (by decide)) (hn 4 (by decide))
        (hn 0 (by decide)) (hn 1 (by decide)) (by decide) (by decide) (by decide)
    · exact crowded 4 0 1 2 (by decide) (hn 4 (by decide)) (hn 0 (by decide))
        (hn 1 (by decide)) (hn 2 (by decide)) (by decide) (by decide) (by decide)
    · exact crowded 0 1 2 3 (by decide) (hn 0 (by decide)) (hn 1 (by decide))
        (hn 2 (by decide)) (hn 3 (by decide)) (by decide) (by decide) (by decide)
  · have hn (i : Fin 5) : n ≤ v i := Nat.le_of_not_gt (fun hi => h ⟨i, hi⟩)
    exact crowded 0 1 2 3 (by decide) (hn 0) (hn 1) (hn 2) (hn 3)
      (by decide) (by decide) (by decide)

/-- **SAT reduces to 3-COLORABILITY OF C5-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001); Emden-Weinert, Hougardy and Kreuter (1998). -/
public theorem satDec_polyManyOneRed_threeColorabilityC5Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityC5FreeDec
    := by
  open Cslib.Complexity.Karp GraphColoring.Transducer GraphColoring.Hardness in
    refine ⟨convF ∘ reduceCol,
      MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
        isPolyTime_reduceCol isPolyTime_convF, fun x => ?_⟩
    rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
    obtain ⟨n, es, h, hb⟩ := reduceCol_range x
    rw [h, convF_encodeE]
    have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
      fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
    rw [← graphColoringDec_target hb]
    simp only [GraphColoring.graphColoringDec, threeColorabilityC5FreeDec,
      BitstringEncoding.bitDecode_bitEncode]
    congr 1
    apply propext
    have hw : WellFormed (target n es) :=
      ⟨⟨wellFormed_target hb', by change 0 < 3; decide, target_no_five_cycle hb'⟩, rfl⟩
    exact ⟨fun h => ⟨hw, h.2⟩, fun h => ⟨h.1.1.1, h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free
