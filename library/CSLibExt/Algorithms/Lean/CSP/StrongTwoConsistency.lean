/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.StrongConsistency

/-!
# Arc consistency from strong 2-consistency, and two counterexamples to the converse

For a binary constraint satisfaction problem with node-consistent domains, strong $2$-consistency
implies that every listed arc is consistent, self-arcs included, without symmetry and without
reverse arcs. The converse needs both: two problems on two variables with domains $\{0, 1\}$ have
every listed arc consistent and fail $2$-consistency, one symmetric with a missing reverse arc, one
with both arcs listed and asymmetric constraints.

**Setting.** Binary problems, arc consistency and symmetry are those of `AC3`; partial
solutions, $k$-consistency, strong $k$-consistency and node consistency are those of
`StrongConsistency`. Domains are finite sets of values. Under symmetry and reverse arcs, the
converse is `arcConsistent_iff_stronglyKConsistent_two`.

* `arcConsistent_of_stronglyKConsistent_two`: in node-consistent domains, strong $2$-consistency
  makes every listed arc consistent; `KConsistent.arcConsistent` is the same with $2$-consistency
  alone.
* `exists_symmetric_arcConsistent_not_kConsistent_two`: the symmetric problem with only the arc
  $(x, y)$ listed.
* `exists_asymmetric_arcConsistent_not_kConsistent_two`: both arcs listed, with asymmetric
  constraints.

## References

* V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992),
  p. 36, for the definitions of node, arc and strong $2$-consistency, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ArcConsistency

/-- **Arc consistency from strong $2$-consistency in node-consistent finite domains.** Let $P$ be a
binary constraint satisfaction problem with decidable equality on its variables, and let the finite
domains $\mathrm{dom}$ be node consistent for $P$. If $P$ is strongly $2$-consistent within
$\mathrm{dom}$, then every listed arc $(x, y)$ is consistent: each $a \in \mathrm{dom}(x)$ has some
$b \in \mathrm{dom}(y)$ such that the constraint on $(x, y)$ allows $(a, b)$. This includes
self-arcs, and holds vacuously for an empty list of arcs.

Source: derived here, with the definitions of V. Kumar, *Algorithms for constraint-satisfaction
problems: a survey*, AI Magazine 13(1) (1992), p. 36, in substance. -/
theorem arcConsistent_of_stronglyKConsistent_two {X D : Type*} [DecidableEq X]
    {P : BinaryCSP X D} {dom : X → Finset D} (hnode : NodeConsistent P dom)
    (h : StronglyKConsistent P dom 2) : ∀ e ∈ P.arcs, ArcConsistent P dom e :=
  (h 2 le_rfl).arcConsistent hnode

/-! ### Two counterexamples to the converse -/

-- Two variables `x = 0` and `y = 1` and one listed arc `(x, y)`, which allows `y = 0` only;
-- the reverse constraint allows `y = 0` only, and the self-constraints allow everything.
private def missingReverse : BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1)]
  allowed x y a b :=
    if x = 0 ∧ y = 1 then decide (b = 0) else if x = 1 ∧ y = 0 then decide (a = 0) else true

-- The domains `{0, 1}`.
private def fullDom : Fin 2 → Finset (Fin 2) := fun _ => Finset.univ

/-- **Arc consistency with a missing reverse arc.** There is a binary problem on two distinct
variables $x = 0$, $y = 1$ with value set $\{0, 1\}$ and
$\mathrm{dom}(x) = \mathrm{dom}(y) = \{0, 1\}$, listing only the arc $(x, y)$, whose constraint
allows exactly $(0, 0)$ and $(1, 0)$, with the reverse constraint allowing exactly $(0, 0)$ and
$(0, 1)$ in the order $(y, x)$ and both self-constraints allowing all pairs. It is symmetric, its
domains are node consistent and its listed arc is consistent, yet it fails $2$-consistency and
strong $2$-consistency: $y = 1$ has no extension to $x$.

Source: derived here. -/
theorem exists_symmetric_arcConsistent_not_kConsistent_two :
    ∃ (P : BinaryCSP (Fin 2) (Fin 2)) (dom : Fin 2 → Finset (Fin 2)),
      P.arcs = [(0, 1)] ∧ (∀ a b, P.allowed 0 1 a b = true ↔ b = 0) ∧
      (∀ a b, P.allowed 1 0 a b = true ↔ a = 0) ∧ (∀ x a b, P.allowed x x a b = true) ∧
      (∀ x, dom x = Finset.univ) ∧ Symmetric P ∧ NodeConsistent P dom ∧
      (∀ e ∈ P.arcs, ArcConsistent P dom e) ∧ ¬ KConsistent P dom 2 ∧
      ¬ StronglyKConsistent P dom 2 := by
  have hK : ¬ KConsistent missingReverse fullDom 2 := by
    intro hK
    -- the assignment `y = 1` alone has no extension to `x`
    have hsing : IsPartialSolution missingReverse fullDom
        (Function.update (fun _ => none) 1 (some 1)) := by
      refine ⟨fun _ _ _ => Finset.mem_univ _, fun e he a ha b hb => ?_⟩
      simp only [missingReverse, List.mem_singleton] at he
      subst he
      simp at ha
    obtain ⟨b, -, hb⟩ := hK {1} _ (by simp) (fun z => by fin_cases z <;> simp) hsing 0 (by simp)
    have := hb.2 (0, 1) (by simp [missingReverse]) b (by simp) 1 (by simp)
    simp [missingReverse] at this
  refine ⟨missingReverse, fullDom, rfl, fun a b => by simp [missingReverse],
    fun a b => by simp [missingReverse], fun x a b => by fin_cases x <;> simp [missingReverse],
    fun _ => rfl, ?_, fun x a _ _ => by fin_cases x <;> simp [missingReverse], ?_, hK,
    fun h => hK (h 2 le_rfl)⟩
  · intro x y a b
    fin_cases x <;> fin_cases y <;> simp [missingReverse]
  · intro e he a _
    simp only [missingReverse, List.mem_singleton] at he
    subst he
    exact ⟨0, Finset.mem_univ _, by simp [missingReverse]⟩

-- Two variables `x = 0` and `y = 1`, both arcs listed: `(x, y)` allows equal values and
-- `(y, x)` allows different values; the self-constraints allow everything.
private def asymmetric : BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1), (1, 0)]
  allowed x y a b :=
    if x = 0 ∧ y = 1 then decide (a = b) else if x = 1 ∧ y = 0 then decide (a ≠ b) else true

/-- **Arc consistency with asymmetric constraints.** There is a binary problem on two distinct
variables $x = 0$, $y = 1$ with value set $\{0, 1\}$ and
$\mathrm{dom}(x) = \mathrm{dom}(y) = \{0, 1\}$, listing exactly the arcs $(x, y)$ and $(y, x)$,
where $(x, y)$ allows exactly the pairs of equal values, $(y, x)$ exactly the pairs of different
values, and both self-constraints all pairs. Every listed arc has its reverse listed and the problem
is not symmetric; its domains are node consistent and both arcs are consistent, yet it fails
$2$-consistency and strong $2$-consistency: $x = 0$ has no extension to $y$.

Source: derived here. -/
theorem exists_asymmetric_arcConsistent_not_kConsistent_two :
    ∃ (P : BinaryCSP (Fin 2) (Fin 2)) (dom : Fin 2 → Finset (Fin 2)),
      P.arcs = [(0, 1), (1, 0)] ∧ (∀ a b, P.allowed 0 1 a b = true ↔ a = b) ∧
      (∀ a b, P.allowed 1 0 a b = true ↔ a ≠ b) ∧ (∀ x a b, P.allowed x x a b = true) ∧
      (∀ x, dom x = Finset.univ) ∧ (∀ e ∈ P.arcs, e.swap ∈ P.arcs) ∧ ¬ Symmetric P ∧
      NodeConsistent P dom ∧ (∀ e ∈ P.arcs, ArcConsistent P dom e) ∧
      ¬ KConsistent P dom 2 ∧ ¬ StronglyKConsistent P dom 2 := by
  have hK : ¬ KConsistent asymmetric fullDom 2 := by
    intro hK
    -- the assignment `x = 0` alone has no extension to `y`
    have hsing : IsPartialSolution asymmetric fullDom
        (Function.update (fun _ => none) 0 (some 0)) := by
      refine ⟨fun _ _ _ => Finset.mem_univ _, fun e he a ha b hb => ?_⟩
      simp only [asymmetric, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp at ha hb
    obtain ⟨b, -, hb⟩ := hK {0} _ (by simp) (fun z => by fin_cases z <;> simp) hsing 1 (by simp)
    have h1 : (0 : Fin 2) = b := by
      simpa [asymmetric] using hb.2 (0, 1) (by simp [asymmetric]) 0 (by simp) b (by simp)
    have h2 : ¬ b = 0 := by
      simpa [asymmetric] using hb.2 (1, 0) (by simp [asymmetric]) b (by simp) 0 (by simp)
    exact h2 h1.symm
  refine ⟨asymmetric, fullDom, rfl, fun a b => by simp [asymmetric],
    fun a b => by simp [asymmetric], fun x a b => by fin_cases x <;> simp [asymmetric],
    fun _ => rfl, ?_, fun h => ?_, fun x a _ _ => by fin_cases x <;> simp [asymmetric], ?_, hK,
    fun h => hK (h 2 le_rfl)⟩
  · intro e he
    simp only [asymmetric, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl <;> simp
  · have := h 0 1 0 0
    simp [asymmetric] at this
  · intro e he a _
    simp only [asymmetric, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨a, Finset.mem_univ _, by simp [asymmetric]⟩
    · refine ⟨a + 1, Finset.mem_univ _, ?_⟩
      fin_cases a <;> simp [asymmetric]

end Cslib.Algorithms.Lean.ArcConsistency
