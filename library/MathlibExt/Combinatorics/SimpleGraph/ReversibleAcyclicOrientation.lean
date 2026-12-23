/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0), as stated in the
header of the source file.
Authors: Aristotle, Boris Alexeev
-/

/-
Source: `src/latest/ErdosProblems/Erdos1006.lean` in plby/lean-proofs
(commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e). The source names Jaroslav Nešetřil and
Vojtěch Rödl as the informal authors, and Codex and GPT-5.6 Sol as the formal authors, of its
solution to Erdős Problem 1006.

The definitions and the statement of the problem are those already in this library. The proofs of
`exists_isStrictTotalOrder_of_isAcyclicRel`, `PathN.toTransGen` and `forwardArcs_eq` are from
`Erdos1006/Core.lean` in the same folder, with `Erdos1006` as their namespace there.

Changes: the `module` header; those proofs restated with this library's `IsOrientation`,
`IsAcyclicRel` and `reverseArc`; the parts of the source that the final theorem does not use,
removed; and the docstrings.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.SimpleGraph.ReversibleAcyclicOrientation.MonotoneFiveCycle

/-!
# Acyclic orientations robust under one reversal (Erdős Problem 1006)

Erdős Problem 1006: let `G` be a graph of girth greater than `4`. Can the edges of `G` always be
directed so that there is no directed cycle, and reversing the direction of any one edge also
creates no directed cycle?

The answer is no (Nešetřil and Rödl). An acyclic orientation extends to a strict total order of the
vertices. In the graph of `exists_four_lt_egirth_everyOrderHasMonotoneCycle` that order has a
monotone cycle: a directed path from `a` to `b` together with the arc `a → b`. Reversing that arc
closes the path into a directed cycle.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1006, https://www.erdosproblems.com/1006 (status
DISPROVED). UnsolvedMath record UM-30007120 (`EP-1006`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Graphs are finite (restricting the claim to finite graphs makes its refutation stronger). An
orientation is a relation directing each edge exactly one way; a directed cycle is a nonempty
directed walk from a vertex to itself (`Relation.TransGen`). Girth greater than `4` is `4 <
G.egirth`, which also holds for forests.
-/

/-- `o` is an orientation of `G`: it directs only edges of `G`, and each edge exactly one way. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (o : V → V → Prop) : Prop :=
  (∀ u v, o u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (o u v ↔ ¬ o v u)

/-- `o` has no directed cycle: no vertex reaches itself along a nonempty directed walk. -/
def IsAcyclicRel {V : Type*} (o : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen o v v

/-- The orientation obtained from `o` by reversing the arc `u → v`. -/
def reverseArc {V : Type*} (o : V → V → Prop) (u v : V) : V → V → Prop :=
  fun a b => (o a b ∧ ¬ (a = u ∧ b = v)) ∨ (a = v ∧ b = u)

/-- Erdős Problem 1006: every finite graph of girth greater than `4` has an acyclic orientation
that stays acyclic after reversing any single arc. -/
def girthFiveReversibleAcyclicOrientation : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 4 < G.egirth →
    ∃ o : V → V → Prop, IsOrientation G o ∧ IsAcyclicRel o ∧
      ∀ u v, o u v → IsAcyclicRel (reverseArc o u v)

end MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted

namespace MathlibExt.GraphTheory.ReversibleAcyclicOrientation

open MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted

/-- Every acyclic relation extends to a strict total order. -/
theorem exists_isStrictTotalOrder_of_isAcyclicRel {V : Type*} (D : V → V → Prop)
    (hacyc : IsAcyclicRel D) :
    ∃ lt : V → V → Prop, IsStrictTotalOrder V lt ∧ ∀ ⦃a b⦄, D a b → lt a b := by
  let tc : V → V → Prop := Relation.TransGen D
  let : IsStrictOrder V tc := {
    irrefl := hacyc
    trans := fun _ _ _ ↦ Relation.TransGen.trans
  }
  let : PartialOrder V := partialOrderOfSO tc
  obtain ⟨le, hle, hext⟩ := extend_partialOrder ((· ≤ ·) : V → V → Prop)
  let lt : V → V → Prop := fun a b ↦ le a b ∧ a ≠ b
  refine ⟨lt, ?_, ?_⟩
  · have hirr : ∀ a, ¬lt a a := by
      intro a ha
      exact ha.2 rfl
    have htrans : ∀ a b c, lt a b → lt b c → lt a c := by
      rintro a b c ⟨hab, habne⟩ ⟨hbc, _⟩
      refine ⟨hle.trans a b c hab hbc, ?_⟩
      intro hac
      subst c
      exact habne (hle.antisymm a b hab hbc)
    have htri : ∀ a b, ¬lt a b → ¬lt b a → a = b := by
      intro a b hnab hnba
      rcases hle.total a b with hab | hba
      · by_contra hne
        exact hnab ⟨hab, hne⟩
      · by_contra hne
        exact hnba ⟨hba, Ne.symm hne⟩
    exact { trichotomous := htri, irrefl := hirr, trans := htrans }
  · intro a b hab
    refine ⟨hext a b (Or.inr (Relation.TransGen.single hab)), ?_⟩
    intro heq
    subst b
    exact hacyc a (Relation.TransGen.single hab)

lemma PathN.toTransGen {V : Type*} {R : V → V → Prop} {n : ℕ} {a b : V} (h : PathN R n a b) :
    Relation.TransGen R a b := by
  induction h with
  | single hab => exact .single hab
  | tail _ hbc ih => exact ih.tail hbc

/-- If the arcs of an orientation increase in a strict total order, they are exactly the edges
directed upwards. -/
lemma forwardArcs_eq {V : Type*} {G : SimpleGraph V} {D lt : V → V → Prop}
    (hD : IsOrientation G D) (hlt : IsStrictTotalOrder V lt) (hinc : ∀ ⦃a b⦄, D a b → lt a b) :
    forwardArcs G.Adj lt = D := by
  funext x y
  apply propext
  constructor
  · rintro ⟨hG, hxy⟩
    by_contra hDxy
    have hDyx : D y x := by
      by_contra hDyx
      exact hDxy ((hD.2 x y hG).2 hDyx)
    exact hlt.irrefl y (hlt.trans y x y (hinc hDyx) hxy)
  · intro hDxy
    exact ⟨hD.1 x y hDxy, hinc hDxy⟩

/-- If every strict total order of the vertices of `G` has a monotone cycle, then every acyclic
orientation of `G` has an arc whose reversal creates a directed cycle. -/
theorem exists_not_isAcyclicRel_reverseArc {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hmono : EveryOrderHasMonotoneCycle G s) {D : V → V → Prop} (hD : IsOrientation G D)
    (hacyc : IsAcyclicRel D) : ∃ a b, D a b ∧ ¬IsAcyclicRel (reverseArc D a b) := by
  obtain ⟨lt, hlt, hinc⟩ := exists_isStrictTotalOrder_of_isAcyclicRel D hacyc
  obtain ⟨a, b, hab, hpath⟩ := hmono lt hlt
  rw [forwardArcs_eq hD hlt hinc] at hab hpath
  refine ⟨a, b, hab, fun hrev ↦ hrev b ?_⟩
  have hup : Relation.TransGen (reverseArc D a b) a b :=
    Relation.TransGen.mono (fun x y hxy ↦ Or.inl hxy) a b hpath.toTransGen
  have hdown : reverseArc D a b b a := Or.inr ⟨rfl, rfl⟩
  exact Relation.TransGen.head hdown hup

end MathlibExt.GraphTheory.ReversibleAcyclicOrientation

namespace MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted

/--
Resolved false: Nešetřil and Rödl constructed, for every `g`, a finite graph of girth `g` in which
every orientation contains a directed cycle or a cycle that becomes directed after reversing one
arc; for an acyclic orientation, reversing that arc creates a directed cycle. erdosproblems.com/1006
lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem #1006,
https://www.erdosproblems.com/1006 (status DISPROVED); resolution: J. Nešetřil and V. Rödl, On a
probabilistic graph-theoretical method, Proc. Amer. Math. Soc. (1978), 417-421, for every g there is
a graph of girth g every orientation of which contains a directed cycle or a cycle obtained from a
directed cycle by reversing one arc (erdosproblems.com/1006), https://www.erdosproblems.com/1006.
-/
theorem girthFiveReversibleAcyclicOrientation_refuted :
    ¬ girthFiveReversibleAcyclicOrientation := by
  intro h
  obtain ⟨G, hgirth, hmono⟩ :=
    ReversibleAcyclicOrientation.exists_four_lt_egirth_everyOrderHasMonotoneCycle
  obtain ⟨o, ho, hacyc, hrev⟩ := h _ G hgirth
  obtain ⟨a, b, hab, hcyc⟩ :=
    ReversibleAcyclicOrientation.exists_not_isAcyclicRel_reverseArc hmono ho hacyc
  exact hcyc (hrev a b hab)

end MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted
