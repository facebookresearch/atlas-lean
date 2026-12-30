/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Immerman-Vardi: FO + least fixed point is P on ordered structures

Source:
N. Immerman, "Relational queries definable in polynomial time", Information and Control 68
(1986), 193-243 (STOC 1983); M. Y. Vardi, "The complexity of relational query languages",
Proceedings of the Fourteenth Annual ACM Symposium on Theory of Computing (STOC 1982),
137-146.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Decode
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval
public import MathlibExt.Computability.TuringMachine.Composition

/-!
# Immerman-Vardi: FO + least fixed point is P on ordered structures

A class of finite ordered graphs is decidable in polynomial time exactly when it is definable in
first-order logic with least fixed points.

* FO + LFP definable classes are in P: decode the input into the unary layout `1^n 0 t`
  (`isPolyTime_layoutOf`), then evaluate the defining formula (`exists_isPolyTime_eval`).
* Classes in P are FO + LFP definable: on large graphs the run of a polynomial-time machine is a
  positive least fixed point (`exists_isDef_of_isPolyTime`); each of the finitely many small
  sizes is a finite disjunction of explicit graphs (`isDef_small`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

open Classical in
theorem ogEncodings_of_bitDecode (K : Set OrderedGraph) {x : List Bool} {n : ℕ} {t : List Bool}
    (hx : bitDecode (α := ℕ × List Bool) x = some (n, t)) :
    ogEncodings K x = decide ((n, t) ∈ K ∧ t.length = n * n) := by
  unfold ogEncodings
  refine decide_eq_decide.mpr ⟨?_, fun ⟨hG, hl⟩ => ⟨_, hG, hx, hl⟩⟩
  rintro ⟨G', hG', hdec, hl'⟩
  rw [hx, Option.some_inj] at hdec
  subst hdec
  exact ⟨hG', hl'⟩

theorem ogEncodings_of_bitDecode_none (K : Set OrderedGraph) {x : List Bool}
    (hx : bitDecode (α := ℕ × List Bool) x = none) : ogEncodings K x = false := by
  unfold ogEncodings
  simp [hx]

open Classical in
theorem ogEncodings_bitEncode (K : Set OrderedGraph) (G : OrderedGraph)
    (h : G.2.length = G.1 * G.1) : ogEncodings K (bitEncode G) = decide (G ∈ K) := by
  rw [ogEncodings_of_bitDecode K (bitDecode_bitEncode G)]
  exact decide_eq_decide.mpr ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩

theorem mem_P_of_ogLFPDefinable {K : Set OrderedGraph} (hK : ogLFPDefinable K) :
    ogEncodings K ∈ P := by
  obtain ⟨φ, b, hK⟩ := hK
  obtain ⟨g, hg, hg0, hgl⟩ := exists_isPolyTime_eval φ b
  have heq : ogEncodings K = g ∘ layoutOf := by
    funext x
    simp only [Function.comp, layoutOf]
    cases hx : bitDecode (α := ℕ × List Bool) x with
    | none => simp [ogEncodings_of_bitDecode_none K hx, hg0]
    | some p =>
      obtain ⟨n, t⟩ := p
      rw [ogEncodings_of_bitDecode K hx]
      by_cases hl : t.length = n * n
      · simp only [hl, ite_true, hgl n t hl]
        have hmem := hK (n, t) hl
        by_cases hn : 0 < n
        · simp only [hn, dite_true] at hmem ⊢
          exact decide_eq_decide.mpr ⟨fun h => hmem.mp h.1, fun h => ⟨hmem.mpr h, hl⟩⟩
        · simp only [hn, dite_false] at hmem ⊢
          cases b <;> simp_all
      · simp [hl, hg0]
  rw [heq]
  exact IsPolyTime.comp isPolyTime_layoutOf hg

open Classical in
theorem ogLFPDefinable_of_mem_P {K : Set OrderedGraph} (hP : ogEncodings K ∈ P) :
    ogLFPDefinable K := by
  obtain ⟨N, hN⟩ := exists_isDef_of_isPolyTime (ogEncodings K) hP
  have hQ : IsDef 0 fun G _ => (N ≤ G.1 ∧ (N ≤ G.1 → ogEncodings K (encodedGraph G) = true)) ∨
      ∃ c ∈ List.range N, G.1 = c ∧ (c, canonTable G) ∈ K :=
    ((isDef_card_ge N).and hN).or
      (isDef_list_or (List.range N) fun c _ => isDef_small c fun T => (c, T) ∈ K)
  obtain ⟨φ, hφ⟩ := hQ.lfpSat
  refine ⟨φ, decide ((0, []) ∈ K), fun G hl => ?_⟩
  obtain ⟨n, t⟩ := G
  by_cases hn : 0 < n
  · rw [dite_eq_left_of_eq_true (eq_true hn), hφ (n, t) hn, encodedGraph_eq hl, canonTable_eq hl,
      ogEncodings_bitEncode K (n, t) hl]
    constructor
    · intro hG
      by_cases hNn : N ≤ n
      · exact Or.inl ⟨hNn, fun _ => by simpa using hG⟩
      · exact Or.inr ⟨n, List.mem_range.mpr (by omega), rfl, hG⟩
    · rintro (⟨hNn, h⟩ | ⟨c, _, hc, hG⟩)
      · simpa using h hNn
      · simp only at hc
        exact hc ▸ hG
  · rw [dite_eq_right_of_eq_false (eq_false hn)]
    have hn0 : n = 0 := by omega
    subst hn0
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst ht
    simp

/-- **Immerman-Vardi: FO + least fixed point is P on ordered structures.** Source: N.
Immerman, "Relational queries definable in polynomial time", Information and Control 68
(1986), 193-243 (STOC 1983); M. Y. Vardi, "The complexity of relational query languages",
Proceedings of the Fourteenth Annual ACM Symposium on Theory of Computing (STOC 1982),
137-146. -/
public theorem immerman_vardi :
    ∀ K : Set OrderedGraph,
      (ogEncodings K ∈ MetaMathlibExt.ComplexityTheory.P ↔ ogLFPDefinable K) :=
  fun _ => ⟨ogLFPDefinable_of_mem_P, mem_P_of_ogLFPDefinable⟩

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
