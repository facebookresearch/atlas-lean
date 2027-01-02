/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringCFourCFiveFreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-!
# SAT reduces to GRAPH K-COLORABILITY ON (C₄, C₅)-FREE GRAPHS

This module proves
`satDec_polyManyOneRed_graphColoringCFourCFiveFree`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

section Helpers

open GraphColoring.Hardness

private def Rel (es : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x, y) ∈ es ∨ (y, x) ∈ es

private theorem rel_append (a b : List (ℕ × ℕ)) (x y : ℕ) :
    Rel (a ++ b) x y ↔ Rel a x y ∨ Rel b x y := by
  simp only [Rel, List.mem_append]
  tauto

private theorem rel_gadget (u v c x y : ℕ) :
    Rel (gadget u v c) x y ↔
      (x = u ∧ y = c) ∨ (x = u ∧ y = c + 1) ∨
      (x = c ∧ y = c + 1) ∨ (x = c + 2 ∧ y = c) ∨
      (x = c + 2 ∧ y = c + 1) ∨ (x = c + 2 ∧ y = v) ∨
      (y = u ∧ x = c) ∨ (y = u ∧ x = c + 1) ∨
      (y = c ∧ x = c + 1) ∨ (y = c + 2 ∧ x = c) ∨
      (y = c + 2 ∧ x = c + 1) ∨ (y = c + 2 ∧ x = v) := by
  simp only [Rel, gadget, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    or_assoc]

private theorem rel_bounds (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∀ x y, Rel (gad c es) x y →
        (x < n ∨ c ≤ x) ∧ (y < n ∨ c ≤ y) ∧ (c ≤ x ∨ c ≤ y) := by
  intro es
  induction es with
  | nil => simp [Rel, gad]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro c hc hb x y h
    have huv := hb (u, v) (by simp)
    have ht := ih (c + 3) (by omega) (fun e he => hb e (by simp [he]))
    rw [gad, rel_append] at h
    rcases h with h | h
    · rw [rel_gadget] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    · obtain ⟨hx, hy, hxy⟩ := ht x y h
      exact ⟨by omega, by omega, by omega⟩

private theorem rel_old_unique (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∀ x y z, n ≤ x → y < n → z < n →
        Rel (gad c es) x y → Rel (gad c es) x z → y = z := by
  intro es
  induction es with
  | nil => simp [Rel, gad]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro c hc hb x y z hx hy hz hxy hxz
    have huv := hb (u, v) (by simp)
    have hbt : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => hb e (by simp [he])
    have ht := rel_bounds n es (c + 3) (by omega) hbt
    rw [gad, rel_append] at hxy hxz
    rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz
    · rw [rel_gadget] at hxy hxz
      rcases hxy with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
        rcases hxz with hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz <;>
        omega
    · have := ht x z hxz
      rw [rel_gadget] at hxy
      rcases hxy with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
        omega
    · have := ht x y hxy
      rw [rel_gadget] at hxz
      rcases hxz with hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz | hxz <;>
        omega
    · exact ih (c + 3) (by omega) hbt x y z hx hy hz hxy hxz

private theorem rel_fresh_trans (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∀ x y z, n ≤ x → n ≤ y → n ≤ z → x ≠ z →
        Rel (gad c es) x y → Rel (gad c es) y z → Rel (gad c es) x z := by
  intro es
  induction es with
  | nil => simp [Rel, gad]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro c hc hb x y z hx hy hz hne hxy hyz
    have huv := hb (u, v) (by simp)
    have hbt : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => hb e (by simp [he])
    have ht := rel_bounds n es (c + 3) (by omega) hbt
    rw [gad, rel_append] at hxy hyz ⊢
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · left
      rw [rel_gadget] at hxy hyz ⊢
      rcases hxy with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
        rcases hyz with hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz <;>
        omega
    · have := ht y z hyz
      rw [rel_gadget] at hxy
      rcases hxy with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
        omega
    · have := ht x y hxy
      rw [rel_gadget] at hyz
      rcases hyz with hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz | hyz <;>
        omega
    · right
      exact ih (c + 3) (by omega) hbt x y z hx hy hz hne hxy hyz

private theorem cycle_four_facts : ∀ i : Fin 4,
    (SimpleGraph.cycleGraph 4).Adj i (i - 1) ∧
      (SimpleGraph.cycleGraph 4).Adj i (i + 1) ∧
      i - 1 ≠ i + 1 ∧ ¬ (SimpleGraph.cycleGraph 4).Adj (i - 1) (i + 1) := by decide

private theorem boolean_four_impossible : ¬ ∃ b : Fin 4 → Bool, ∀ i,
    (b i = true → b (i - 1) = false ∧ b (i + 1) = false) ∧
    (b i = false → (b (i - 1) = true ↔ b (i + 1) = false)) := by decide

private theorem cycle_five_facts : ∀ i : Fin 5,
    (SimpleGraph.cycleGraph 5).Adj i (i - 1) ∧
      (SimpleGraph.cycleGraph 5).Adj i (i + 1) ∧
      i - 1 ≠ i + 1 ∧ ¬ (SimpleGraph.cycleGraph 5).Adj (i - 1) (i + 1) := by decide

private theorem boolean_five_impossible : ¬ ∃ b : Fin 5 → Bool, ∀ i,
    (b i = true → b (i - 1) = false ∧ b (i + 1) = false) ∧
    (b i = false → (b (i - 1) = true ↔ b (i + 1) = false)) := by decide

private theorem no_short_induced {V : Type*} (G : SimpleGraph V) (old : V → Prop)
    (independent : ∀ {x y}, G.Adj x y → ¬ (old x ∧ old y))
    (unique : ∀ {x y z}, ¬ old x → old y → old z → G.Adj x y → G.Adj x z → y = z)
    (trans : ∀ {x y z}, ¬ old x → ¬ old y → ¬ old z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z)
    (k : ℕ) (hk : k = 4 ∨ k = 5) : ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  classical
  have : NeZero k := ⟨by omega⟩
  rintro ⟨f⟩
  have pattern : ∀ i : Fin k,
      (old (f i) → ¬ old (f (i - 1)) ∧ ¬ old (f (i + 1))) ∧
      (¬ old (f i) → (old (f (i - 1)) ↔ ¬ old (f (i + 1)))) := by
    intro i
    have localFacts : (SimpleGraph.cycleGraph k).Adj i (i - 1) ∧
        (SimpleGraph.cycleGraph k).Adj i (i + 1) ∧
        i - 1 ≠ i + 1 ∧ ¬ (SimpleGraph.cycleGraph k).Adj (i - 1) (i + 1) := by
      rcases hk with rfl | rfl
      · exact cycle_four_facts i
      · exact cycle_five_facts i
    obtain ⟨hl, hr, hne, hna⟩ := localFacts
    have el := f.map_rel_iff.mpr hl
    have er := f.map_rel_iff.mpr hr
    refine ⟨fun ho => ⟨fun h => independent el ⟨ho, h⟩,
      fun h => independent er ⟨ho, h⟩⟩, fun ho => ?_⟩
    constructor
    · intro hol hor
      exact hne (f.injective (unique ho hol hor el er))
    · intro hor
      by_contra hol
      exact hna (f.map_rel_iff.mp (trans hol ho hor (f.injective.ne hne) el.symm er))
  let b : Fin k → Bool := fun i => decide (old (f i))
  have hp : ∀ i, (b i = true → b (i - 1) = false ∧ b (i + 1) = false) ∧
      (b i = false → (b (i - 1) = true ↔ b (i + 1) = false)) := by
    simpa [b] using pattern
  rcases hk with rfl | rfl
  · exact boolean_four_impossible ⟨b, hp⟩
  · exact boolean_five_impossible ⟨b, hp⟩

private theorem target_no_cycles {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k : ℕ) (hk : k = 4 ∨ k = 5) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph (target n es)) := by
  apply no_short_induced (Graph (target n es)) (fun x => x.val < n) ?_ ?_ ?_ k hk
  · intro x y h ho
    have hr : Rel (gad n es) x.val y.val := h.2
    have := (rel_bounds n es n le_rfl hb x.val y.val hr).2.2
    omega
  · intro x y z hx hy hz hxy hxz
    apply Fin.ext
    exact rel_old_unique n es n le_rfl hb x.val y.val z.val (by omega) hy hz hxy.2 hxz.2
  · intro x y z hx hy hz hne hxy hyz
    refine ⟨hne, ?_⟩
    exact rel_fresh_trans n es n le_rfl hb x.val y.val z.val (by omega) (by omega)
      (by omega) (fun h => hne (Fin.ext h)) hxy.2 hyz.2

private theorem target_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 3 ≤ n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (target n es) := by
  refine ⟨wellFormed_target hb, ⟨by change 0 < 3; decide, ?_⟩,
    target_no_cycles hb 4 (Or.inl rfl), target_no_cycles hb 5 (Or.inr rfl)⟩
  change 3 ≤ n + 3 * es.length
  omega

end Helpers

/-- **SAT reduces to GRAPH K-COLORABILITY ON (C₄, C₅)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza,
and Woeginger (2001); Kamiński and Lozin (2007); Golovach, Johnson, Paulusma, and Song (2017),
Theorem 21 (i) 1. -/
public theorem satDec_polyManyOneRed_graphColoringCFourCFiveFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringCFourCFiveFreeDec
    := by
  open GraphColoring.Hardness GraphColoring.Transducer in
  refine ⟨convF ∘ Cslib.Complexity.Karp.reduceCol,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
      Cslib.Complexity.Karp.isPolyTime_reduceCol isPolyTime_convF, ?_⟩
  intro x
  obtain ⟨n, es, hr, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hn : 3 ≤ n := by
    have h := Cslib.Complexity.Karp.colGood_colSt
    unfold Cslib.Complexity.Karp.reduceCol at hr
    split at hr
    · rename_i φ _
      have he := Cslib.Complexity.Karp.encodeE_inj hr
      simpa [Cslib.Complexity.Karp.toCol, he.1] using (h φ).three_le
    · have he := Cslib.Complexity.Karp.encodeE_inj hr
      change 4 = n ∧ _ at he
      omega
  have hw := target_wellFormed hn (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply,
    hr, GraphColoring.Hardness.convF_encodeE]
  rw [← GraphColoring.Hardness.graphColoringDec_target hb]
  simp only [GraphColoring.graphColoringDec, graphColoringCFourCFiveFreeDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp [hw, hw.1]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringCFourCFiveFree
