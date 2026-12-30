/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.Consequences
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete

/-!
# Tests for the NP-completeness of the double distance at the unbounded cutoff

Each layout gets a concrete pair of genomes at twice-distance two. The language accepts the pair
with bound two and rejects it with bound one, and the theorem supplies a verifier that tells the
two encodings apart. A circular pair is rejected by the linear layout, and a linear pair by the
circular layout.
-/

namespace DomainsTest.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete

open Cslib.Bioinformatics.SigmaKDoubleDistance
open Cslib.Complexity (P NP PolyManyOneRed)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome DCJWithin)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted (dcj_distance)

/-- One family, on a circular chromosome. Its two copies are joined head to head and tail to
tail, so neither resolution of the lifted adjacency is the duplicated genome. -/
def ring : InstanceData := ([true], [(0, 1)], [(0, 2), (1, 3)])

/-- Two families on one linear chromosome. The duplicated genome has two linear chromosomes, each
joining the two copies of one family. -/
def line : InstanceData := ([true, true], [(1, 2)], [(1, 3), (4, 6)])

/-- Adjacency in the graph of an edge list, spelled out so that it can be decided. -/
def Joined {N : ℕ} (es : List (ℕ × ℕ)) (u v : Fin N) : Prop :=
  u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)

instance {N : ℕ} (es : List (ℕ × ℕ)) (u v : Fin N) : Decidable (Joined es u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)))

theorem ring_wellFormed : WellFormed .circular ring := by
  have h₂ : ∀ u v w : Fin 2, Joined [(0, 1)] u v → Joined [(0, 1)] u w → v = w := by decide
  have h₄ : ∀ u v w : Fin 4, Joined [(0, 2), (1, 3)] u v → Joined [(0, 2), (1, 3)] u w →
      v = w := by decide
  have t₂ : ∀ u : Fin 2, ∃ v, Joined [(0, 1)] u v := by decide
  have t₄ : ∀ u : Fin 4, ∃ v, Joined [(0, 2), (1, 3)] u v := by decide
  exact ⟨by decide, by unfold IsAdjacencyList; decide, by unfold IsAdjacencyList; decide,
    h₂, h₄, fun u hu => hu (t₂ u), fun u hu => hu (t₄ u)⟩

theorem line_wellFormed : WellFormed .linear line := by
  have h₄ : ∀ u v w : Fin 4, Joined [(1, 2)] u v → Joined [(1, 2)] u w → v = w := by decide
  have h₈ : ∀ u v w : Fin 8, Joined [(1, 3), (4, 6)] u v → Joined [(1, 3), (4, 6)] u w →
      v = w := by decide
  have t₄ : ∀ u : Fin 4, ∃ v, (∀ w, ¬ Joined [(1, 2)] v w) ∧
      (u = v ∨ u ≠ v ∧ u.val / 2 = v.val / 2) := by decide
  have t₈ : ∀ u : Fin 8, ∃ v, (∀ w, ¬ Joined [(1, 3), (4, 6)] v w) ∧
      (u = v ∨ u ≠ v ∧ u.val / 2 = v.val / 2) := by decide
  have go {n : ℕ} {G : SimpleGraph (Fin (2 * n))} {u v : Fin (2 * n)}
      (h : u = v ∨ u ≠ v ∧ u.val / 2 = v.val / 2) : (G ⊔ geneLinks n).Reachable u v := by
    rcases h with rfl | ⟨hne, h⟩
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨hne, Or.inl h⟩)
  refine ⟨by decide, by unfold IsAdjacencyList; decide, by unfold IsAdjacencyList; decide,
    h₄, h₈, fun u => ?_, fun u => ?_⟩
  · obtain ⟨v, hv, h⟩ := t₄ u
    exact ⟨v, fun ⟨w, hw⟩ => hv w hw, go h⟩
  · obtain ⟨v, hv, h⟩ := t₈ u
    exact ⟨v, fun ⟨w, hw⟩ => hv w hw, go h⟩

/-- For genomes, half the cost of a resolution is its double-cut-and-join distance to the
duplicated genome. -/
theorem cost_le_iff {i : InstanceData} (hB : IsGenome (duplicated i))
    {choose : Resolution (familyCount i)} (hA : IsGenome (resolved (singular i) choose)) (k : ℕ) :
    (resolutionCost .unbounded i choose ≤ ((2 * k : ℕ) : ℤ) ↔
      DCJWithin (resolved (singular i) choose) (duplicated i) k) := by
  obtain ⟨d, hd, hw, hmin⟩ := dcj_distance _ _ hA hB
  have hc : resolutionCost .unbounded i choose = 2 * d := by
    change 4 * (familyCount i : ℤ) - ((2 * _ + _ : ℕ) : ℤ) = _
    rw [hd]
    push_cast
    ring
  rw [hc]
  constructor
  · intro h
    obtain ⟨l, hl, h⟩ := hw
    exact ⟨l, by omega, h⟩
  · intro h
    have := hmin k h
    omega

/-- Resolving a genome gives a genome on the doubled alphabet. -/
theorem isGenome_resolved {n : ℕ} {G : SimpleGraph (Fin (2 * n))} (hG : IsGenome G)
    (choose : Resolution n) : IsGenome (resolved G choose) := by
  intro u v w hv hw
  have he := hG _ _ _ hv.1 hw.1
  have hc := hv.2.trans (Eq.trans (by rw [he]) hw.2.symm)
  have hs : copyLabel v = copyLabel w := by
    revert hc
    cases copyLabel u <;> cases copyLabel v <;> cases copyLabel w <;> decide
  have h₁ := congrArg Fin.val he
  simp only [forgetCopy, forgetCopyIndex] at h₁
  rw [copyLabel, copyLabel, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hs
  exact Fin.ext (by omega)

/-- If the duplicated genome joins two copies of one extremity, every resolution differs from it,
so the cost of each is positive, hence at least two. -/
theorem two_le_cost {i : InstanceData} (hA : IsGenome (singular i))
    (hB : IsGenome (duplicated i)) {u v : Fin (2 * (2 * familyCount i))}
    (h : (duplicated i).Adj u v) (hf : forgetCopy u = forgetCopy v)
    (choose : Resolution (familyCount i)) : ¬ resolutionCost .unbounded i choose ≤ (1 : ℕ) := by
  intro hc
  obtain ⟨d, hd, -⟩ := dcj_distance _ _ (isGenome_resolved hA choose) hB
  have hz : resolutionCost .unbounded i choose = 2 * d := by
    change 4 * (familyCount i : ℤ) - ((2 * _ + _ : ℕ) : ℤ) = _
    rw [hd]
    push_cast
    ring
  obtain ⟨l, hl, hh, ht, _⟩ := (cost_le_iff hB (isGenome_resolved hA choose) 0).mp (by omega)
  have he : resolved (singular i) choose = duplicated i := by
    match l, hl with
    | [], _ => simp at hh
    | [_], _ => exact (Option.some.inj hh).symm.trans (Option.some.inj ht)
  rw [← he] at h
  exact h.1.ne hf

/-- Edge-update adjacency formula used in the two-edge DCJ case; legality is checked by callers. -/
theorem swap_eq {N : ℕ} {A B : SimpleGraph (Fin N)} {p q r s : Fin N}
    (h : ∀ u v, B.Adj u v ↔ (A.Adj u v ∧ ¬ (s(u, v) = s(p, q) ∨ s(u, v) = s(r, s)) ∨
      (u = p ∧ v = r ∨ u = r ∧ v = p) ∧ u ≠ v) ∨ (u = q ∧ v = s ∨ u = s ∧ v = q) ∧ u ≠ v) :
    B = A.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r ⊔ SimpleGraph.edge q s := by
  ext u v
  rw [h, SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    SimpleGraph.edge_adj, SimpleGraph.edge_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The parallel resolution of `ring` is one double cut and join away from the duplicate. -/
theorem ring_cost : resolutionCost .unbounded ring (fun _ => false) ≤ (2 : ℕ) := by
  have hw : DCJWithin (resolved (singular ring) fun _ => false) (duplicated ring) 1 := by
    refine ⟨[_, _], le_rfl, rfl, rfl, List.isChain_pair.mpr (Or.inr (Or.inr (Or.inr
      ⟨(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4), ?_, ?_, by decide, swap_eq ?_⟩)))⟩
    · exact ⟨⟨by decide, Or.inl (by decide)⟩, rfl⟩
    · exact ⟨⟨by decide, Or.inl (by decide)⟩, rfl⟩
    · have h : ∀ u v : Fin 4, Joined [(0, 2), (1, 3)] u v ↔
          ((Joined [(0, 1)] (forgetCopy (n := 1) u) (forgetCopy (n := 1) v) ∧
              (copyLabel (n := 1) u != copyLabel (n := 1) v) = false) ∧
            ¬ (s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3)) ∨
          (u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) ∧ u ≠ v) ∨
          (u = 1 ∧ v = 3 ∨ u = 3 ∧ v = 1) ∧ u ≠ v := by decide
      exact h
  have h := (cost_le_iff ring_wellFormed.2.2.2.2.1
    (isGenome_resolved ring_wellFormed.2.2.2.1 fun _ => false) 1).mpr hw
  exact h

/-- The parallel resolution of `line` is one double cut and join away from the duplicate. -/
theorem line_cost : resolutionCost .unbounded line (fun _ => false) ≤ (2 : ℕ) := by
  have hw : DCJWithin (resolved (singular line) fun _ => false) (duplicated line) 1 := by
    refine ⟨[_, _], le_rfl, rfl, rfl, List.isChain_pair.mpr (Or.inr (Or.inr (Or.inr
      ⟨(1 : Fin 8), (4 : Fin 8), (3 : Fin 8), (6 : Fin 8), ?_, ?_, by decide, swap_eq ?_⟩)))⟩
    · exact ⟨⟨by decide, Or.inl (by decide)⟩, rfl⟩
    · exact ⟨⟨by decide, Or.inl (by decide)⟩, rfl⟩
    · have h : ∀ u v : Fin 8, Joined [(1, 3), (4, 6)] u v ↔
          ((Joined [(1, 2)] (forgetCopy (n := 2) u) (forgetCopy (n := 2) v) ∧
              (copyLabel (n := 2) u != copyLabel (n := 2) v) = false) ∧
            ¬ (s(u, v) = s(1, 4) ∨ s(u, v) = s(3, 6)) ∨
          (u = 1 ∧ v = 3 ∨ u = 3 ∧ v = 1) ∧ u ≠ v) ∨
          (u = 4 ∧ v = 6 ∨ u = 6 ∧ v = 4) ∧ u ≠ v := by decide
      exact h
  have h := (cost_le_iff line_wellFormed.2.2.2.2.1
    (isGenome_resolved line_wellFormed.2.2.2.1 fun _ => false) 1).mpr hw
  exact h

/-- On a well-formed instance the language asks only for a cheap enough resolution. -/
theorem mem_language_iff {layout : Layout} {i : InstanceData} (h : WellFormed layout i)
    (bound : ℕ) : language layout .unbounded (bitEncode (i, bound)) = true ↔
      ∃ choose, resolutionCost .unbounded i choose ≤ (bound : ℤ) := by
  simp only [language, bitDecode_bitEncode, decide_eq_true_eq, h, true_and]

/-- With bound two the language accepts `ring`, and with bound one it rejects it. -/
theorem ring_threshold {layout : Layout} (h : WellFormed layout ring) :
    language layout .unbounded (bitEncode (ring, 2)) = true ∧
      language layout .unbounded (bitEncode (ring, 1)) = false := by
  refine ⟨(mem_language_iff h 2).mpr ⟨_, ring_cost⟩, ?_⟩
  rw [← Bool.not_eq_true, mem_language_iff h]
  rintro ⟨choose, hc⟩
  have hj : Joined [(0, 2), (1, 3)] (0 : Fin 4) (2 : Fin 4) := by decide
  exact two_le_cost ring_wellFormed.2.2.2.1 ring_wellFormed.2.2.2.2.1 hj rfl choose hc

/-- With bound two the language accepts `line`, and with bound one it rejects it. -/
theorem line_threshold {layout : Layout} (h : WellFormed layout line) :
    language layout .unbounded (bitEncode (line, 2)) = true ∧
      language layout .unbounded (bitEncode (line, 1)) = false := by
  refine ⟨(mem_language_iff h 2).mpr ⟨_, line_cost⟩, ?_⟩
  rw [← Bool.not_eq_true, mem_language_iff h]
  rintro ⟨choose, hc⟩
  have hj : Joined [(1, 3), (4, 6)] (1 : Fin 8) (3 : Fin 8) := by decide
  exact two_le_cost line_wellFormed.2.2.2.1 line_wellFormed.2.2.2.2.1 hj rfl choose hc

/-- An instance of either pure layout is an instance without a layout restriction. -/
theorem WellFormed.unrestricted {layout : Layout} {i : InstanceData} (h : WellFormed layout i) :
    WellFormed .unrestricted i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, trivial, trivial⟩

/-- The theorem supplies a polynomial-time verifier which has a short certificate for an accepted
string and none for a rejected one. -/
theorem exists_verifier {layout : Layout} {x y : List Bool}
    (h : language layout .unbounded x = true ∧ language layout .unbounded y = false) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
        ∀ w, w.length ≤ p.eval y.length → R (y, w) = false := by
  obtain ⟨p, R, hR, hL⟩ := (unbounded_npComplete layout).1
  refine ⟨p, R, hR, (hL x).mp h.1, fun w hw => ?_⟩
  rw [← Bool.not_eq_true]
  intro hr
  simpa [h.2] using (hL y).mpr ⟨w, hw, hr⟩

-- Circular genomes.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (ring, 2)).length ∧ R (bitEncode (ring, 2), w) = true) ∧
      ∀ w, w.length ≤ p.eval (bitEncode (ring, 1)).length → R (bitEncode (ring, 1), w) = false :=
  exists_verifier (ring_threshold ring_wellFormed)

-- Linear genomes.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (line, 2)).length ∧ R (bitEncode (line, 2), w) = true) ∧
      ∀ w, w.length ≤ p.eval (bitEncode (line, 1)).length → R (bitEncode (line, 1), w) = false :=
  exists_verifier (line_threshold line_wellFormed)

-- Without a layout restriction one verifier handles both pairs.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (ring, 2)).length ∧ R (bitEncode (ring, 2), w) = true) ∧
      ∀ w, w.length ≤ p.eval (bitEncode (line, 1)).length → R (bitEncode (line, 1), w) = false :=
  exists_verifier ⟨(ring_threshold (WellFormed.unrestricted ring_wellFormed)).1,
    (line_threshold (WellFormed.unrestricted line_wellFormed)).2⟩

-- The layouts give different languages: a circular pair is not linear, and conversely.
example : language .linear .unbounded (bitEncode (ring, 2)) = false ∧
    language .circular .unbounded (bitEncode (line, 2)) = false := by
  simp only [language, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, _⟩ := h.2.2.2.2.2.1 (0 : Fin 2)
    exact (ring_wellFormed.2.2.2.2.2.1 v hv).elim
  · have hv : ∀ w : Fin 4, ¬ Joined [(1, 2)] (0 : Fin 4) w := by decide
    exact (h.2.2.2.2.2.1 (0 : Fin 4) fun ⟨w, hw⟩ => hv w hw).elim

-- Hardness of the circular problem and membership of the linear one give a reduction between them.
example : PolyManyOneRed (language .linear .unbounded) (language .circular .unbounded) :=
  (unbounded_npComplete .circular).2 _ (unbounded_npComplete .linear).1

-- A polynomial-time algorithm for any of the three problems would put NP inside P.
example (layout : Layout) (h : language layout .unbounded ∈ P) : NP ⊆ P :=
  Cslib.Complexity.NPHard.NP_subset_P (unbounded_npComplete layout).2 h

end DomainsTest.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete
