/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.McMillanLabels

/-!
# Tests for McMillan labels of a resolution refutation

Tests in this file:
1. Degenerate single-vertex refutation with `∅ ∈ A` and `B = ∅`: empty disjunction evaluates to
   `false`, and off-vertex queries return `none`.
2. Degenerate single-vertex refutation with `A = ∅` and `∅ ∈ B`: source not in `A` receives
   `top` and evaluates to `true`.
3. Source belonging to both `A` and `B` (`∅ ∈ A ∩ B`): uses the `C ∈ A` case (empty disjunction,
   evaluates to `false`).
4. Shared-variable resolution (`A = {{x}}`, `B = {{¬x}}`): shared pivot uses conjunction, left
   parent is the positive-pivot clause, and output evaluates to `v 0`.
5. Left-local resolution followed by shared resolution: local pivot uses disjunction, shared
   pivot uses conjunction, local literals are dropped from source labels, and output evaluates
   to `v 1`.
6. Right-local (`B`-only) resolution with DAG gate sharing: a single `A`-source feeds two
   resolution inferences, the `B`-local pivot uses conjunction, and output evaluates to `v 1`.
7. Nonempty clause in `A ∩ B`: `{(0, true)} ∈ A ∩ B` uses the `C ∈ A` literal-disjunction case
   rather than `top`, and output evaluates to `false`.
8. Malformed non-rank-decreasing binary gate in `McMillanLabeling.evalAt`: evaluates to `false`.
9. Circuit variable support (`McMillanLabeling.vars`, `McMillanGate.vars`) on the left-local
   example contains only the shared variable `1`, and `instDecidableEqMcMillanGate` decides gate
   equality and inequality.
-/

namespace MathlibExt.Logic.McMillanLabelsTest

open MathlibExt.Logic.ResolutionRefutationWanted
open MathlibExt.Logic.McMillanLabels

-- Helper: single-vertex refutation consisting solely of `∅`.
private def emptyRefShape : RefutationShape ℕ where
  verts := {∅}
  pred := fun _ => ∅
  rank := fun _ => 0

private theorem emptyRefShape_valid {F : Set (Clause ℕ)} (hF : ∀ C ∈ F, IsNonTautological C)
    (hmem : (∅ : Clause ℕ) ∈ F) :
    (resolutionRefutation ℕ F hF).val emptyRefShape := by
  rw [(resolutionRefutation ℕ F hF).property]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [emptyRefShape, Finset.mem_singleton] at hC
    subst hC
    intro x hx
    simp at hx
  · intro C _ P hP
    simp [emptyRefShape] at hP
  · intro C _ P hP
    simp [emptyRefShape] at hP
  · intro C hC
    simp only [emptyRefShape, Finset.mem_singleton] at hC
    subst hC
    exact Or.inl ⟨rfl, hmem⟩
  · simp [emptyRefShape]
  · intro C hC
    simp only [emptyRefShape, Finset.mem_singleton] at hC
    subst hC
    simp [emptyRefShape]

-- Test 1: Degenerate single-vertex refutation with `∅ ∈ A` and `B = ∅`.
example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {∅}
    let B : Set (Clause ℕ) := ∅
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with rfl | hB
      · intro x hx; simp at hx
      · exact False.elim hB
    have hG := emptyRefShape_valid hAB (Or.inl rfl)
    let L := mcmillanLabels ℕ A B hAB emptyRefShape hG
    L.gate ∅ = some (.literalDisj ∅) ∧
      L.gate {(0, true)} = none ∧
      L.eval emptyRefShape v = false := by
  intro A B hAB hG L
  have h0 : (∅ : Clause ℕ) ∈ emptyRefShape.verts := by simp [emptyRefShape]
  have hgate0 : L.gate ∅ = some (.literalDisj (sharedLiterals A B ∅)) :=
    mcmillanLabels_gate_source_mem_left hG h0 rfl rfl
  have hsl : sharedLiterals A B ∅ = ∅ := by
    ext l
    simp
  rw [hsl] at hgate0
  have hnone : L.gate {(0, true)} = none := by
    apply mcmillanLabels_gate_of_not_mem hG
    simp [emptyRefShape]
  have heval : L.eval emptyRefShape v = false := by
    rw [mcmillanLabels_eval, mcmillanLabels_evalAt_source_mem_left hG v h0 rfl rfl, hsl]
    simp
  exact ⟨hgate0, hnone, heval⟩

-- Test 2: Degenerate single-vertex refutation with `A = ∅` and `∅ ∈ B`.
example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := ∅
    let B : Set (Clause ℕ) := {∅}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with hA | rfl
      · exact False.elim hA
      · intro x hx; simp at hx
    have hG := emptyRefShape_valid hAB (Or.inr rfl)
    let L := mcmillanLabels ℕ A B hAB emptyRefShape hG
    L.gate ∅ = some .top ∧ L.eval emptyRefShape v = true := by
  intro A B hAB hG L
  have h0 : (∅ : Clause ℕ) ∈ emptyRefShape.verts := by simp [emptyRefShape]
  exact ⟨mcmillanLabels_gate_source_not_mem_left hG h0 rfl (by simp [A]),
    by rw [mcmillanLabels_eval, mcmillanLabels_evalAt_source_not_mem_left hG v h0 rfl (by simp [A])]⟩

-- Test 3: Source in both `A` and `B` (`∅ ∈ A ∩ B`) uses the `C ∈ A` case.
example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {∅}
    let B : Set (Clause ℕ) := {∅}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with rfl | rfl <;> (intro x hx; simp at hx)
    have hG := emptyRefShape_valid hAB (Or.inl rfl)
    let L := mcmillanLabels ℕ A B hAB emptyRefShape hG
    L.gate ∅ = some (.literalDisj ∅) ∧ L.eval emptyRefShape v = false := by
  intro A B hAB hG L
  have h0 : (∅ : Clause ℕ) ∈ emptyRefShape.verts := by simp [emptyRefShape]
  have hsl : sharedLiterals A B ∅ = ∅ := by ext l; simp
  refine ⟨?_, ?_⟩
  · simpa [hsl] using mcmillanLabels_gate_source_mem_left hG h0 rfl rfl
  · rw [mcmillanLabels_eval, mcmillanLabels_evalAt_source_mem_left hG v h0 rfl rfl, hsl]
    simp

-- Test 4: Shared-variable resolution (`A = {{x}}`, `B = {{¬x}}`).
private def pos0 : Clause ℕ := {(0, true)}
private def neg0 : Clause ℕ := {(0, false)}

private def sharedRefShape : RefutationShape ℕ where
  verts := {pos0, neg0, ∅}
  pred C := if C = ∅ then {pos0, neg0} else ∅
  rank C := if C = ∅ then 1 else 0

private theorem sharedRefShape_valid {A B : Set (Clause ℕ)}
    (hAB : ∀ C ∈ A ∪ B, IsNonTautological C)
    (hpos : pos0 ∈ A ∪ B) (hneg : neg0 ∈ A ∪ B) :
    (resolutionRefutation ℕ (A ∪ B) hAB).val sharedRefShape := by
  rw [(resolutionRefutation ℕ (A ∪ B) hAB).property]
  have hne_pn : pos0 ≠ neg0 := by decide
  have hne_p0 : pos0 ≠ ∅ := by decide
  have hne_n0 : neg0 ≠ ∅ := by decide
  have hres0 : (∅ : Clause ℕ) = resolvent 0 pos0 neg0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [sharedRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · intro x hx hx'; simp [pos0] at hx hx'
    · intro x hx hx'; simp [neg0] at hx hx'
    · intro x hx; simp at hx
  · intro C hC P hP
    by_cases h0 : C = ∅
    · subst h0; simp [sharedRefShape] at hP ⊢; tauto
    · simp [sharedRefShape, h0] at hP
  · intro C hC P hP
    by_cases h0 : C = ∅
    · subst h0
      simp only [sharedRefShape, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> simp [sharedRefShape, hne_p0, hne_n0]
    · simp [sharedRefShape, h0] at hP
  · intro C hC
    simp only [sharedRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact Or.inl ⟨by simp [sharedRefShape, hne_p0], hpos⟩
    · exact Or.inl ⟨by simp [sharedRefShape, hne_n0], hneg⟩
    · exact Or.inr ⟨0, pos0, neg0, by simp [sharedRefShape], hne_pn,
        by simp [pos0], by simp [neg0], hres0⟩
  · simp [sharedRefShape]
  · intro C hC
    constructor
    · intro hno
      simp only [sharedRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exfalso; exact hno ∅ (by simp [sharedRefShape]) (by simp [sharedRefShape])
      · exfalso; exact hno ∅ (by simp [sharedRefShape]) (by simp [sharedRefShape])
      · rfl
    · rintro rfl D hD hmem
      by_cases hD0 : D = ∅
      · subst hD0
        simp [sharedRefShape, hne_p0.symm, hne_n0.symm] at hmem
      · simp [sharedRefShape, hD0] at hmem

example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {pos0}
    let B : Set (Clause ℕ) := {neg0}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with rfl | rfl
      · intro x hx hx'; simp [pos0] at hx hx'
      · intro x hx hx'; simp [neg0] at hx hx'
    have hG := sharedRefShape_valid hAB (Or.inl rfl) (Or.inr rfl)
    let L := mcmillanLabels ℕ A B hAB sharedRefShape hG
    L.gate pos0 = some (.literalDisj pos0) ∧
      L.gate neg0 = some .top ∧
      L.gate ∅ = some (.conj pos0 neg0) ∧
      L.eval sharedRefShape v = v 0 := by
  intro A B hAB hG L
  have hne_pn : pos0 ≠ neg0 := by decide
  have hne_p0 : pos0 ≠ ∅ := by decide
  have hne_n0 : neg0 ≠ ∅ := by decide
  have h0S : 0 ∈ sharedVars A B :=
    ⟨⟨pos0, rfl, true, by simp [pos0]⟩, ⟨neg0, rfl, false, by simp [neg0]⟩⟩
  have h0notU : 0 ∉ localVars A B := fun h => h.2 h0S.2
  have hsl : sharedLiterals A B pos0 = pos0 := by
    ext l
    simp only [mem_sharedLiterals, pos0, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl, h0S⟩
  have hgp : L.gate pos0 = some (.literalDisj pos0) := by
    simpa [hsl] using mcmillanLabels_gate_source_mem_left hG
      (by simp [sharedRefShape]) (by simp [sharedRefShape, hne_p0]) rfl
  have hgn : L.gate neg0 = some .top :=
    mcmillanLabels_gate_source_not_mem_left hG
      (by simp [sharedRefShape]) (by simp [sharedRefShape, hne_n0]) (by simp [A, hne_pn.symm])
  have hg0 : L.gate ∅ = some (.conj pos0 neg0) :=
    mcmillanLabels_gate_resolve_not_local hG (by simp [sharedRefShape])
      (by simp [sharedRefShape]) hne_pn (by simp [pos0]) (by simp [neg0]) (by decide) h0notU
  have heval : L.eval sharedRefShape v = v 0 := by
    rw [mcmillanLabels_eval,
      mcmillanLabels_evalAt_resolve_not_local hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape]) hne_pn (by simp [pos0]) (by simp [neg0]) (by decide) h0notU,
      mcmillanLabels_evalAt_source_mem_left hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape, hne_p0]) rfl,
      mcmillanLabels_evalAt_source_not_mem_left hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape, hne_n0]) (by simp [A, hne_pn.symm]),
      hsl]
    simp [pos0]
  exact ⟨hgp, hgn, hg0, heval⟩

-- Test 5: Left-local resolution (disjunction) followed by shared resolution (conjunction).
private def c1 : Clause ℕ := {(0, true), (1, true)}
private def c2 : Clause ℕ := {(0, false), (1, true)}
private def c3 : Clause ℕ := {(1, false)}
private def c4 : Clause ℕ := {(1, true)}

private def localRefShape : RefutationShape ℕ where
  verts := {c1, c2, c3, c4, ∅}
  pred C :=
    if C = c4 then {c1, c2}
    else if C = ∅ then {c4, c3}
    else ∅
  rank C :=
    if C = c4 then 1
    else if C = ∅ then 2
    else 0

private theorem localRefShape_valid :
    let A : Set (Clause ℕ) := {c1, c2}
    let B : Set (Clause ℕ) := {c3}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with (rfl | rfl) | rfl
      · intro x hx hx'; simp [c1] at hx hx'
      · intro x hx hx'; simp [c2] at hx hx'; omega
      · intro x hx hx'; simp [c3] at hx hx'
    (resolutionRefutation ℕ (A ∪ B) hAB).val localRefShape := by
  intro A B hAB
  rw [(resolutionRefutation ℕ (A ∪ B) hAB).property]
  have h12 : c1 ≠ c2 := by decide
  have h14 : c1 ≠ c4 := by decide
  have h24 : c2 ≠ c4 := by decide
  have h34 : c3 ≠ c4 := by decide
  have h43 : c4 ≠ c3 := by decide
  have h10 : c1 ≠ ∅ := by decide
  have h20 : c2 ≠ ∅ := by decide
  have h30 : c3 ≠ ∅ := by decide
  have h40 : c4 ≠ ∅ := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [localRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · intro x hx hx'; simp [c1] at hx hx'
    · intro x hx hx'; simp [c2] at hx hx'; omega
    · intro x hx hx'; simp [c3] at hx hx'
    · intro x hx hx'; simp [c4] at hx hx'
    · intro x hx; simp at hx
  · intro C _ P hP
    by_cases hC4 : C = c4
    · subst hC4; simp [localRefShape] at hP ⊢; tauto
    · by_cases hC0 : C = ∅
      · subst hC0; simp [localRefShape, h40.symm] at hP ⊢; tauto
      · simp [localRefShape, hC4, hC0] at hP
  · intro C _ P hP
    by_cases hC4 : C = c4
    · subst hC4
      simp only [localRefShape, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> simp [localRefShape, h14, h24, h10, h20]
    · by_cases hC0 : C = ∅
      · subst hC0
        simp only [localRefShape, h40.symm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;> simp [localRefShape, h34, h30, h40.symm]
      · simp [localRefShape, hC4, hC0] at hP
  · intro C hC
    simp only [localRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by simp [localRefShape, h14, h10], Or.inl (Or.inl rfl)⟩
    · exact Or.inl ⟨by simp [localRefShape, h24, h20], Or.inl (Or.inr rfl)⟩
    · exact Or.inl ⟨by simp [localRefShape, h34, h30], Or.inr rfl⟩
    · exact Or.inr ⟨0, c1, c2, by simp [localRefShape], h12,
        by simp [c1], by simp [c2], by decide⟩
    · exact Or.inr ⟨1, c4, c3, by simp [localRefShape, h40.symm], h43,
        by simp [c4], by simp [c3], by decide⟩
  · simp [localRefShape]
  · intro C hC
    constructor
    · intro hno
      simp only [localRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl
      · exfalso; exact hno c4 (by simp [localRefShape]) (by simp [localRefShape])
      · exfalso; exact hno c4 (by simp [localRefShape]) (by simp [localRefShape])
      · exfalso; exact hno ∅ (by simp [localRefShape]) (by simp [localRefShape, h40.symm])
      · exfalso; exact hno ∅ (by simp [localRefShape]) (by simp [localRefShape, h40.symm])
      · rfl
    · rintro rfl D _ hmem
      by_cases hD4 : D = c4
      · subst hD4; simp [localRefShape, h10.symm, h20.symm] at hmem
      · by_cases hD0 : D = ∅
        · subst hD0; simp [localRefShape, h40.symm, h30.symm] at hmem
        · simp [localRefShape, hD4, hD0] at hmem

example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {c1, c2}
    let B : Set (Clause ℕ) := {c3}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with (rfl | rfl) | rfl
      · intro x hx hx'; simp [c1] at hx hx'
      · intro x hx hx'; simp [c2] at hx hx'; omega
      · intro x hx hx'; simp [c3] at hx hx'
    have hG : (resolutionRefutation ℕ (A ∪ B) hAB).val localRefShape := localRefShape_valid
    let L := mcmillanLabels ℕ A B hAB localRefShape hG
    L.gate c1 = some (.literalDisj c4) ∧
      L.gate c2 = some (.literalDisj c4) ∧
      L.gate c3 = some .top ∧
      L.gate c4 = some (.disj c1 c2) ∧
      L.gate ∅ = some (.conj c4 c3) ∧
      L.eval localRefShape v = v 1 := by
  intro A B hAB hG L
  have h12 : c1 ≠ c2 := by decide
  have h14 : c1 ≠ c4 := by decide
  have h24 : c2 ≠ c4 := by decide
  have h34 : c3 ≠ c4 := by decide
  have h43 : c4 ≠ c3 := by decide
  have h10 : c1 ≠ ∅ := by decide
  have h20 : c2 ≠ ∅ := by decide
  have h30 : c3 ≠ ∅ := by decide
  have h40 : c4 ≠ ∅ := by decide
  have h3notA : c3 ∉ A := by
    rintro (h | h) <;> exact absurd h (by decide)
  have h0notB : 0 ∉ clauseSetVars B := by
    rintro ⟨C, hC, b, hb⟩
    rcases hC with rfl
    simp [c3] at hb
  have h0U : 0 ∈ localVars A B := ⟨⟨c1, Or.inl rfl, true, by simp [c1]⟩, h0notB⟩
  have h1S : 1 ∈ sharedVars A B :=
    ⟨⟨c1, Or.inl rfl, true, by simp [c1]⟩, ⟨c3, rfl, false, by simp [c3]⟩⟩
  have h1notU : 1 ∉ localVars A B := fun h => h.2 h1S.2
  have hsl1 : sharedLiterals A B c1 = c4 := by
    ext l
    simp only [mem_sharedLiterals, c1, c4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hS⟩
      · exact absurd hS.2 h0notB
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, h1S⟩
  have hsl2 : sharedLiterals A B c2 = c4 := by
    ext l
    simp only [mem_sharedLiterals, c2, c4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hS⟩
      · exact absurd hS.2 h0notB
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, h1S⟩
  have hg1 : L.gate c1 = some (.literalDisj c4) := by
    simpa [hsl1] using mcmillanLabels_gate_source_mem_left hG
      (by simp [localRefShape]) (by simp [localRefShape, h14, h10]) (Or.inl rfl)
  have hg2 : L.gate c2 = some (.literalDisj c4) := by
    simpa [hsl2] using mcmillanLabels_gate_source_mem_left hG
      (by simp [localRefShape]) (by simp [localRefShape, h24, h20]) (Or.inr rfl)
  have hg3 : L.gate c3 = some .top :=
    mcmillanLabels_gate_source_not_mem_left hG
      (by simp [localRefShape]) (by simp [localRefShape, h34, h30]) h3notA
  have hg4 : L.gate c4 = some (.disj c1 c2) :=
    mcmillanLabels_gate_resolve_local hG (by simp [localRefShape])
      (by simp [localRefShape]) h12 (by simp [c1]) (by simp [c2]) (by decide) h0U
  have hg0 : L.gate ∅ = some (.conj c4 c3) :=
    mcmillanLabels_gate_resolve_not_local hG (by simp [localRefShape])
      (by simp [localRefShape, h40.symm]) h43 (by simp [c4]) (by simp [c3]) (by decide) h1notU
  have heval : L.eval localRefShape v = v 1 := by
    rw [mcmillanLabels_eval,
      mcmillanLabels_evalAt_resolve_not_local hG v (by simp [localRefShape])
        (by simp [localRefShape, h40.symm]) h43 (by simp [c4]) (by simp [c3]) (by decide) h1notU,
      mcmillanLabels_evalAt_resolve_local hG v (by simp [localRefShape])
        (by simp [localRefShape]) h12 (by simp [c1]) (by simp [c2]) (by decide) h0U,
      mcmillanLabels_evalAt_source_mem_left hG v (by simp [localRefShape])
        (by simp [localRefShape, h14, h10]) (Or.inl rfl),
      mcmillanLabels_evalAt_source_mem_left hG v (by simp [localRefShape])
        (by simp [localRefShape, h24, h20]) (Or.inr rfl),
      mcmillanLabels_evalAt_source_not_mem_left hG v (by simp [localRefShape])
        (by simp [localRefShape, h34, h30]) h3notA,
      hsl1, hsl2]
    simp [c4]
  exact ⟨hg1, hg2, hg3, hg4, hg0, heval⟩

-- Test 6: `B`-local resolution with DAG gate sharing (`c4` feeds two inferences).
private def d2 : Clause ℕ := {(0, true), (1, false)}
private def d3 : Clause ℕ := {(0, false), (1, false)}

private def dagRefShape : RefutationShape ℕ where
  verts := {c4, d2, d3, pos0, neg0, ∅}
  pred C :=
    if C = pos0 then {c4, d2}
    else if C = neg0 then {c4, d3}
    else if C = ∅ then {pos0, neg0}
    else ∅
  rank C :=
    if C = pos0 ∨ C = neg0 then 1
    else if C = ∅ then 2
    else 0

private theorem dagRefShape_valid :
    let A : Set (Clause ℕ) := {c4}
    let B : Set (Clause ℕ) := {d2, d3}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with rfl | rfl | rfl
      · intro x hx hx'; simp [c4] at hx hx'
      · intro x hx hx'; simp [d2] at hx hx'; omega
      · intro x hx hx'; simp [d3] at hx hx'
    (resolutionRefutation ℕ (A ∪ B) hAB).val dagRefShape := by
  intro A B hAB
  rw [(resolutionRefutation ℕ (A ∪ B) hAB).property]
  have hp_n : pos0 ≠ neg0 := by decide
  have hp_0 : pos0 ≠ ∅ := by decide
  have hn_0 : neg0 ≠ ∅ := by decide
  have hc4_p : c4 ≠ pos0 := by decide
  have hc4_n : c4 ≠ neg0 := by decide
  have hc4_0 : c4 ≠ ∅ := by decide
  have hd2_p : d2 ≠ pos0 := by decide
  have hd2_n : d2 ≠ neg0 := by decide
  have hd2_0 : d2 ≠ ∅ := by decide
  have hd3_p : d3 ≠ pos0 := by decide
  have hd3_n : d3 ≠ neg0 := by decide
  have hd3_0 : d3 ≠ ∅ := by decide
  have hc4_d2 : c4 ≠ d2 := by decide
  have hc4_d3 : c4 ≠ d3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [dagRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · intro x hx hx'; simp [c4] at hx hx'
    · intro x hx hx'; simp [d2] at hx hx'; omega
    · intro x hx hx'; simp [d3] at hx hx'
    · intro x hx hx'; simp [pos0] at hx hx'
    · intro x hx hx'; simp [neg0] at hx hx'
    · intro x hx; simp at hx
  · intro C _ P hP
    by_cases hCp : C = pos0
    · subst hCp; simp [dagRefShape] at hP ⊢; tauto
    · by_cases hCn : C = neg0
      · subst hCn; simp [dagRefShape, hp_n.symm] at hP ⊢; tauto
      · by_cases hC0 : C = ∅
        · subst hC0; simp [dagRefShape, hp_0.symm, hn_0.symm] at hP ⊢; tauto
        · simp [dagRefShape, hCp, hCn, hC0] at hP
  · intro C _ P hP
    by_cases hCp : C = pos0
    · subst hCp
      simp only [dagRefShape, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;>
        simp [dagRefShape, hc4_p, hc4_n, hc4_0, hd2_p, hd2_n, hd2_0]
    · by_cases hCn : C = neg0
      · subst hCn
        simp only [dagRefShape, hp_n.symm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;>
          simp [dagRefShape, hc4_p, hc4_n, hc4_0, hd3_p, hd3_n, hd3_0]
      · by_cases hC0 : C = ∅
        · subst hC0
          simp only [dagRefShape, hp_0.symm, hn_0.symm, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl <;> simp [dagRefShape, hp_0.symm, hn_0.symm]
        · simp [dagRefShape, hCp, hCn, hC0] at hP
  · intro C hC
    simp only [dagRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by simp [dagRefShape, hc4_p, hc4_n, hc4_0], Or.inl rfl⟩
    · exact Or.inl ⟨by simp [dagRefShape, hd2_p, hd2_n, hd2_0], Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨by simp [dagRefShape, hd3_p, hd3_n, hd3_0], Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨1, c4, d2, by simp [dagRefShape], hc4_d2,
        by simp [c4], by simp [d2], by decide⟩
    · exact Or.inr ⟨1, c4, d3, by simp [dagRefShape, hp_n.symm], hc4_d3,
        by simp [c4], by simp [d3], by decide⟩
    · exact Or.inr ⟨0, pos0, neg0, by simp [dagRefShape, hp_0.symm, hn_0.symm], hp_n,
        by simp [pos0], by simp [neg0], by decide⟩
  · simp [dagRefShape]
  · intro C hC
    constructor
    · intro hno
      simp only [dagRefShape, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact hno pos0 (by simp [dagRefShape]) (by simp [dagRefShape])
      · exfalso; exact hno pos0 (by simp [dagRefShape]) (by simp [dagRefShape])
      · exfalso; exact hno neg0 (by simp [dagRefShape]) (by simp [dagRefShape, hp_n.symm])
      · exfalso; exact hno ∅ (by simp [dagRefShape]) (by simp [dagRefShape, hp_0.symm, hn_0.symm])
      · exfalso; exact hno ∅ (by simp [dagRefShape]) (by simp [dagRefShape, hp_0.symm, hn_0.symm])
      · rfl
    · rintro rfl D _ hmem
      by_cases hDp : D = pos0
      · subst hDp; simp [dagRefShape, hc4_0.symm, hd2_0.symm] at hmem
      · by_cases hDn : D = neg0
        · subst hDn; simp [dagRefShape, hp_n.symm, hc4_0.symm, hd3_0.symm] at hmem
        · by_cases hD0 : D = ∅
          · subst hD0; simp [dagRefShape, hp_0.symm, hn_0.symm] at hmem
          · simp [dagRefShape, hDp, hDn, hD0] at hmem

example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {c4}
    let B : Set (Clause ℕ) := {d2, d3}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with rfl | rfl | rfl
      · intro x hx hx'; simp [c4] at hx hx'
      · intro x hx hx'; simp [d2] at hx hx'; omega
      · intro x hx hx'; simp [d3] at hx hx'
    have hG : (resolutionRefutation ℕ (A ∪ B) hAB).val dagRefShape := dagRefShape_valid
    let L := mcmillanLabels ℕ A B hAB dagRefShape hG
    L.gate pos0 = some (.conj c4 d2) ∧
      L.gate neg0 = some (.conj c4 d3) ∧
      L.gate ∅ = some (.conj pos0 neg0) ∧
      L.eval dagRefShape v = v 1 := by
  intro A B hAB hG L
  have hp_n : pos0 ≠ neg0 := by decide
  have hp_0 : pos0 ≠ ∅ := by decide
  have hn_0 : neg0 ≠ ∅ := by decide
  have hc4_p : c4 ≠ pos0 := by decide
  have hc4_n : c4 ≠ neg0 := by decide
  have hc4_0 : c4 ≠ ∅ := by decide
  have hd2_p : d2 ≠ pos0 := by decide
  have hd2_n : d2 ≠ neg0 := by decide
  have hd2_0 : d2 ≠ ∅ := by decide
  have hd3_p : d3 ≠ pos0 := by decide
  have hd3_n : d3 ≠ neg0 := by decide
  have hd3_0 : d3 ≠ ∅ := by decide
  have hc4_d2 : c4 ≠ d2 := by decide
  have hc4_d3 : c4 ≠ d3 := by decide
  have h1S : 1 ∈ sharedVars A B :=
    ⟨⟨c4, rfl, true, by simp [c4]⟩, ⟨d2, Or.inl rfl, false, by simp [d2]⟩⟩
  have h1notU : 1 ∉ localVars A B := fun h => h.2 h1S.2
  have h0notU : 0 ∉ localVars A B := by
    intro h
    exact h.2 ⟨d2, Or.inl rfl, true, by simp [d2]⟩
  have hsl : sharedLiterals A B c4 = c4 := by
    ext l
    simp only [mem_sharedLiterals, c4, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl, h1S⟩
  have hgp : L.gate pos0 = some (.conj c4 d2) :=
    mcmillanLabels_gate_resolve_not_local hG (by simp [dagRefShape])
      (by simp [dagRefShape]) hc4_d2 (by simp [c4]) (by simp [d2]) (by decide) h1notU
  have hgn : L.gate neg0 = some (.conj c4 d3) :=
    mcmillanLabels_gate_resolve_not_local hG (by simp [dagRefShape])
      (by simp [dagRefShape, hp_n.symm]) hc4_d3 (by simp [c4]) (by simp [d3]) (by decide) h1notU
  have hg0 : L.gate ∅ = some (.conj pos0 neg0) :=
    mcmillanLabels_gate_resolve_not_local hG (by simp [dagRefShape])
      (by simp [dagRefShape, hp_0.symm, hn_0.symm]) hp_n (by simp [pos0]) (by simp [neg0])
      (by decide) h0notU
  have heval : L.eval dagRefShape v = v 1 := by
    have he0 := mcmillanLabels_evalAt_resolve_not_local hG v (C := ∅) (by simp [dagRefShape])
      (by simp [dagRefShape, hp_0.symm, hn_0.symm]) hp_n (by simp [pos0]) (by simp [neg0])
      (by decide) h0notU
    have hep := mcmillanLabels_evalAt_resolve_not_local hG v (C := pos0) (by simp [dagRefShape])
      (by simp [dagRefShape]) hc4_d2 (by simp [c4]) (by simp [d2]) (by decide) h1notU
    have hen := mcmillanLabels_evalAt_resolve_not_local hG v (C := neg0) (by simp [dagRefShape])
      (by simp [dagRefShape, hp_n.symm]) hc4_d3 (by simp [c4]) (by simp [d3]) (by decide) h1notU
    have hec4 := mcmillanLabels_evalAt_source_mem_left hG v (C := c4) (by simp [dagRefShape])
      (by simp [dagRefShape, hc4_p, hc4_n, hc4_0]) rfl
    have hed2 := mcmillanLabels_evalAt_source_not_mem_left hG v (C := d2) (by simp [dagRefShape])
      (by simp [dagRefShape, hd2_p, hd2_n, hd2_0]) (by simp [A, hc4_d2.symm])
    have hed3 := mcmillanLabels_evalAt_source_not_mem_left hG v (C := d3) (by simp [dagRefShape])
      (by simp [dagRefShape, hd3_p, hd3_n, hd3_0]) (by simp [A, hc4_d3.symm])
    rw [mcmillanLabels_eval, he0, hep, hen, hec4, hed2, hed3, hsl]
    simp [c4]
  exact ⟨hgp, hgn, hg0, heval⟩

-- Test 7: Nonempty clause in `A ∩ B` uses the `C ∈ A` literal-disjunction case rather than `top`.
example (v : ℕ → Bool) :
    let A : Set (Clause ℕ) := {pos0, neg0}
    let B : Set (Clause ℕ) := {pos0}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with (rfl | rfl) | rfl
      · intro x hx hx'; simp [pos0] at hx hx'
      · intro x hx hx'; simp [neg0] at hx hx'
      · intro x hx hx'; simp [pos0] at hx hx'
    have hG := sharedRefShape_valid hAB (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
    let L := mcmillanLabels ℕ A B hAB sharedRefShape hG
    L.gate pos0 = some (.literalDisj pos0) ∧
      L.gate neg0 = some (.literalDisj neg0) ∧
      L.eval sharedRefShape v = false := by
  intro A B hAB hG L
  have hne_pn : pos0 ≠ neg0 := by decide
  have hne_p0 : pos0 ≠ ∅ := by decide
  have hne_n0 : neg0 ≠ ∅ := by decide
  have h0S : 0 ∈ sharedVars A B :=
    ⟨⟨pos0, Or.inl rfl, true, by simp [pos0]⟩, ⟨pos0, rfl, true, by simp [pos0]⟩⟩
  have h0notU : 0 ∉ localVars A B := fun h => h.2 h0S.2
  have hslp : sharedLiterals A B pos0 = pos0 := by
    ext l; simp only [mem_sharedLiterals, pos0, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ h0S⟩⟩
  have hsln : sharedLiterals A B neg0 = neg0 := by
    ext l; simp only [mem_sharedLiterals, neg0, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ h0S⟩⟩
  have hgp : L.gate pos0 = some (.literalDisj pos0) := by
    simpa [hslp] using mcmillanLabels_gate_source_mem_left hG
      (by simp [sharedRefShape]) (by simp [sharedRefShape, hne_p0]) (Or.inl rfl)
  have hgn : L.gate neg0 = some (.literalDisj neg0) := by
    simpa [hsln] using mcmillanLabels_gate_source_mem_left hG
      (by simp [sharedRefShape]) (by simp [sharedRefShape, hne_n0]) (Or.inr rfl)
  have heval : L.eval sharedRefShape v = false := by
    rw [mcmillanLabels_eval,
      mcmillanLabels_evalAt_resolve_not_local hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape]) hne_pn (by simp [pos0]) (by simp [neg0]) (by decide) h0notU,
      mcmillanLabels_evalAt_source_mem_left hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape, hne_p0]) (Or.inl rfl),
      mcmillanLabels_evalAt_source_mem_left hG v (by simp [sharedRefShape])
        (by simp [sharedRefShape, hne_n0]) (Or.inr rfl),
      hslp, hsln]
    cases hv : v 0 <;> simp [pos0, neg0, hv]
  exact ⟨hgp, hgn, heval⟩

-- Test 8: Malformed non-rank-decreasing binary gate in `McMillanLabeling.evalAt` gives `false`.
private def cyclicLabeling : McMillanLabeling ℕ where
  gate := fun _ => some (.disj ∅ ∅)
  output := ∅

example (v : ℕ → Bool) : cyclicLabeling.eval emptyRefShape v = false := by
  rw [McMillanLabeling.eval, McMillanLabeling.evalAt_eq]
  simp [cyclicLabeling, emptyRefShape]

-- Test 9: Circuit variable support contains only shared variables, and gate equality is decidable.
example :
    (McMillanGate.top : McMillanGate ℕ) ≠ .conj ∅ ∅ ∧
      (McMillanGate.literalDisj c1 : McMillanGate ℕ).vars = {0, 1} ∧
      (McMillanGate.disj c1 c2 : McMillanGate ℕ).vars = ∅ := by
  refine ⟨by decide, ?_, rfl⟩
  decide

example :
    let A : Set (Clause ℕ) := {c1, c2}
    let B : Set (Clause ℕ) := {c3}
    have hAB : ∀ C ∈ A ∪ B, IsNonTautological C := by
      intro C hC
      rcases hC with (rfl | rfl) | rfl
      · intro x hx hx'; simp [c1] at hx hx'
      · intro x hx hx'; simp [c2] at hx hx'; omega
      · intro x hx hx'; simp [c3] at hx hx'
    have hG : (resolutionRefutation ℕ (A ∪ B) hAB).val localRefShape := localRefShape_valid
    (mcmillanLabels ℕ A B hAB localRefShape hG).vars localRefShape = {1} := by
  intro A B hAB hG
  have h12 : c1 ≠ c2 := by decide
  have h14 : c1 ≠ c4 := by decide
  have h24 : c2 ≠ c4 := by decide
  have h34 : c3 ≠ c4 := by decide
  have h43 : c4 ≠ c3 := by decide
  have h10 : c1 ≠ ∅ := by decide
  have h20 : c2 ≠ ∅ := by decide
  have h30 : c3 ≠ ∅ := by decide
  have h40 : c4 ≠ ∅ := by decide
  have h3notA : c3 ∉ A := by
    rintro (h | h) <;> exact absurd h (by decide)
  have h0notB : 0 ∉ clauseSetVars B := by
    rintro ⟨C, hC, b, hb⟩
    rcases hC with rfl
    simp [c3] at hb
  have h0U : 0 ∈ localVars A B := ⟨⟨c1, Or.inl rfl, true, by simp [c1]⟩, h0notB⟩
  have h1S : 1 ∈ sharedVars A B :=
    ⟨⟨c1, Or.inl rfl, true, by simp [c1]⟩, ⟨c3, rfl, false, by simp [c3]⟩⟩
  have h1notU : 1 ∉ localVars A B := fun h => h.2 h1S.2
  have hsl1 : sharedLiterals A B c1 = c4 := by
    ext l
    simp only [mem_sharedLiterals, c1, c4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hS⟩
      · exact absurd hS.2 h0notB
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, h1S⟩
  have hsl2 : sharedLiterals A B c2 = c4 := by
    ext l
    simp only [mem_sharedLiterals, c2, c4, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hS⟩
      · exact absurd hS.2 h0notB
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, h1S⟩
  have hg1 := mcmillanLabels_gate_source_mem_left hG
    (by simp [localRefShape]) (by simp [localRefShape, h14, h10]) (Or.inl rfl)
  have hg2 := mcmillanLabels_gate_source_mem_left hG
    (by simp [localRefShape]) (by simp [localRefShape, h24, h20]) (Or.inr rfl)
  have hg3 := mcmillanLabels_gate_source_not_mem_left hG
    (by simp [localRefShape]) (by simp [localRefShape, h34, h30]) h3notA
  have hg4 := mcmillanLabels_gate_resolve_local hG (C := c4) (by simp [localRefShape])
    (by simp [localRefShape]) h12 (by simp [c1]) (by simp [c2]) (by decide) h0U
  have hg0 := mcmillanLabels_gate_resolve_not_local hG (C := ∅) (by simp [localRefShape])
    (by simp [localRefShape, h40.symm]) h43 (by simp [c4]) (by simp [c3]) (by decide) h1notU
  have hv : localRefShape.verts = {c1, c2, c3, c4, ∅} := rfl
  rw [McMillanLabeling.vars, hv]
  simp [hg1, hg2, hg3, hg4, hg0, hsl1, hsl2, McMillanGate.vars]
  decide

end MathlibExt.Logic.McMillanLabelsTest
