/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.PortGraph
import Mathlib.Tactic.FinCases

/-!
# Counting the cliques in the expansion
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- The allowance for centers, caps, extra components and surviving port triangles,
with a saving of `k` triangles. -/
def allowance (N c b d k : ℕ) := c + 2 * b + d + (N - k)

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c b d k : ℕ}

private abbrev Tags (s : Finset V) (c b d : ℕ) :=
  Fin c ⊕ (Fin b × Bool) ⊕ Fin d ⊕ {v // v ∉ s}

open Classical in
private theorem tag_count (s : Finset V) :
    Fintype.card (Tags s c b d) = allowance (Fintype.card V) c b d s.card := by
  simp only [Tags, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, allowance]
  omega

-- If every port of a triangle has its own center's color, call that triangle absorbed.
-- For each other triangle, a nonabsorbed port supplies a distinct additional color.
private theorem lower (a : Wiring G c b) {q : ℕ} (t : Full V c b d → Fin q)
    (ht : ∀ u v, t u = t v → u = v ∨ (full a d).Adj u v) :
    ∃ s : Finset V, G.IsIndepSet s ∧ allowance (Fintype.card V) c b d s.card ≤ q := by
  classical
  let port (v : V) (i : Fin 3) : Full V c b d := .inl (.inl (v, i))
  let center (j : Fin c) : Full V c b d := .inl (.inr j)
  let s := Finset.univ.filter fun v => ∀ i, t (port v i) = t (center (a.hub (v, i)))
  refine ⟨s, ?_, ?_⟩
  · intro v hv w hw hne he
    obtain ⟨_, i, j, h⟩ := (a.edge v w).mp he
    have ht' := ht (port v i) (port w j) (by
      rw [(Finset.mem_filter.mp hv).2 i, (Finset.mem_filter.mp hw).2 j, h])
    simp [port, full, core, SimpleGraph.fromRel_adj, hne, Ne.symm hne] at ht'
  have pick (v : {u // u ∉ s}) : ∃ i, t (port v i) ≠ t (center (a.hub (v, i))) := by
    apply not_forall.mp
    exact fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  choose i hi using pick
  let rep : Tags s c b d → Full V c b d
    | .inl j => center j
    | .inr (.inl (j, b)) => .inr (.inl (j, if b then 1 else 2))
    | .inr (.inr (.inl j)) => .inr (.inr (j, 0))
    | .inr (.inr (.inr v)) => port v (i v)
  have inj : Function.Injective (t ∘ rep) := by
    rintro (j | (⟨j, f⟩ | (j | v))) (l | (⟨l, g⟩ | (l | w))) h
    all_goals
      have he := ht _ _ h
      simp only [Function.comp_apply] at h
      simp only [rep, port, center, full, core, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq, Prod.mk.injEq, or_self, and_false, or_false, reduceCtorEq, not_false_eq_true,
        true_and, false_or, not_and, and_true] at he h ⊢
    all_goals try assumption
    all_goals try (cases f <;> cases g <;> simp [cap, SimpleGraph.fromRel_adj] at he ⊢ <;> grind)
    all_goals grind
  have bound := Fintype.card_le_of_injective _ inj
  rwa [tag_count, Fintype.card_fin] at bound

-- The two colors of each cap are {0, 2} and {1, 3, 4}.
omit [Fintype V] in
private theorem upper (a : Wiring G c b) (d : ℕ) (s : Finset V) (hs : G.IsIndepSet s) :
    ∃ t : Full V c b d → Tags s c b d, ∀ u v, t u = t v → u ≠ v → (full a d).Adj u v := by
  classical
  let t : Full V c b d → Tags s c b d
    | .inl (.inl (v, i)) => if h : v ∈ s then .inl (a.hub (v, i))
      else .inr (.inr (.inr ⟨v, h⟩))
    | .inl (.inr j) => .inl j
    | .inr (.inl (j, i)) => .inr (.inl (j, decide (i = 0 ∨ i = 2)))
    | .inr (.inr (j, _)) => .inr (.inr (.inl j))
  refine ⟨t, ?_⟩
  have capGood (i j : Fin 5) (h : decide (i = 0 ∨ i = 2) = decide (j = 0 ∨ j = 2))
      (hne : i ≠ j) : cap.Adj i j := by
    fin_cases i <;> fin_cases j <;> simp [cap, SimpleGraph.fromRel_adj] at h hne ⊢
  have lone (v w : V) (i j : Fin 3) (hv : v ∈ s) (hw : w ∈ s)
      (he : a.hub (v, i) = a.hub (w, j)) : v = w := by
    by_contra hne
    exact hs hv hw hne ((a.edge v w).mpr ⟨hne, i, j, he⟩)
  rintro ((⟨v, i⟩ | z) | (⟨k, i⟩ | ⟨k, i⟩)) ((⟨w, j⟩ | y) | (⟨l, j⟩ | ⟨l, j⟩)) h hn
  all_goals
    simp only [t] at h
    try split_ifs at h
  all_goals simp [full, core, SimpleGraph.fromRel_adj] at h hn ⊢
  all_goals grind

end

/-- When the original independent set target is at most the order, any numbering of
the expanded finite graph with this allowance admits a clique partition exactly when
the target is attained. -/
theorem feasible_iff {V : Type} [Fintype V] {G : SimpleGraph V} {c b d k : ℕ}
    (a : Wiring G c b) (hk : k ≤ Fintype.card V) {i : PartitionIntoCliquesInstance}
    (e : SimpleGraph.Iso (Graph i) (full a d))
    (hi : i.2.2 = allowance (Fintype.card V) c b d k) :
    PartitionIntoCliquesFeasible i ↔ ∃ s : Finset V, G.IsIndepSet s ∧ k ≤ s.card := by
  classical
  constructor
  · rintro ⟨q, hq, C, hC⟩
    obtain ⟨s, hs, h⟩ := lower a (d := d) (q := q) (fun u => C (e.symm u)) (by
      intro u v he
      by_cases h : u = v
      · exact .inl h
      exact .inr (e.symm.map_adj_iff.mp (hC _ (show C (e.symm u) = C (e.symm v) from he)
        (show C (e.symm v) = C (e.symm v) from rfl) (e.symm.injective.ne h))))
    refine ⟨s, hs, ?_⟩
    unfold allowance at hi h
    omega
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, ht⟩ := upper a d s hs
    let r := Fintype.equivFin (Tags s c b d)
    refine ⟨Fintype.card (Tags s c b d), ?_, fun u => r (t (e u)), ?_⟩
    · rw [hi, tag_count]; unfold allowance; omega
    · intro z u hu v hv hn
      change r (t (e u)) = z at hu
      change r (t (e v)) = z at hv
      exact e.map_adj_iff.mp (ht _ _ (r.injective (hu.trans hv.symm)) (e.injective.ne hn))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
