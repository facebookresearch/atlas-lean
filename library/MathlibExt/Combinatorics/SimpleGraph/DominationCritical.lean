/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Domination

/-!
# Vertex membership in minimum dominating sets

Two local rules fix vertices in or out of every optimum. For any other vertex, one can
check whether an optimum with the opposite membership exists, retaining all the fixed choices.
We treat the feasible sets directly, without a particular integer programming solver.

## References

* [M. Ishitsuka, T. Akutsu and J. C. Nacher, *Critical controllability in proteome-wide protein
  interaction network integrating transcriptome* (Methods, Propositions 2.2 and 1 and the
  algorithm description)][ishitsuka2016critical] (not read; unverified).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A minimum dominating set dominates the graph and has size equal to its domination number. -/
def IsMinimumDominating (M : Finset V) : Prop :=
  G.IsDominating ↑M ∧ M.card = G.dominationNumber

/-- A vertex is critical for domination if it lies in every minimum dominating set. -/
def IsDominationCritical (v : V) : Prop :=
  ∀ M : Finset V, G.IsMinimumDominating M → v ∈ M

/-- A vertex is redundant for domination if it lies in no minimum dominating set. -/
def IsDominationRedundant (v : V) : Prop :=
  ∀ M : Finset V, G.IsMinimumDominating M → v ∉ M

/-- A vertex is intermittent for domination if it is neither critical nor redundant. -/
def IsDominationIntermittent (v : V) : Prop :=
  ¬ G.IsDominationCritical v ∧ ¬ G.IsDominationRedundant v

variable {G} {v : V}

/-- In a finite simple graph, a vertex with two distinct neighbors of degree one belongs
to every minimum dominating set.

Source: [M. Ishitsuka, T. Akutsu and J. C. Nacher, *Critical controllability in proteome-wide
protein interaction network integrating transcriptome* (Methods, Proposition 2.2, attributed
there to Nacher and Akutsu)][ishitsuka2016critical] (not read; unverified). -/
theorem isDominationCritical_of_two_leaves {a b : V}
    [Fintype (G.neighborSet a)] [Fintype (G.neighborSet b)]
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) (da : G.degree a = 1)
    (db : G.degree b = 1) : G.IsDominationCritical v := by
  classical
  intro M hM
  by_contra hv
  have ua : ∀ x, G.Adj a x → x = v :=
    fun _ hx => (degree_eq_one_iff_existsUnique_adj.mp da).unique hx ha.symm
  have ub : ∀ x, G.Adj b x → x = v :=
    fun _ hx => (degree_eq_one_iff_existsUnique_adj.mp db).unique hx hb.symm
  have leafMem (x : V) (hu : ∀ y, G.Adj x y → y = v) : x ∈ M := by
    rcases hM.1 x with hx | ⟨y, hy, hyx⟩
    · exact hx
    · exact (hv (hu y hyx.symm ▸ hy)).elim
  -- Replace both leaves by their common neighbor.
  let T := insert v ((M.erase a).erase b)
  have hvT : v ∈ T := Finset.mem_insert_self _ _
  have hT : G.IsDominating ↑T := by
    intro x
    by_cases hx : x = v
    · exact Or.inl (hx ▸ hvT)
    by_cases hxa : x = a
    · exact Or.inr ⟨v, hvT, hxa ▸ ha⟩
    by_cases hxb : x = b
    · exact Or.inr ⟨v, hvT, hxb ▸ hb⟩
    rcases hM.1 x with hm | ⟨y, hy, hyx⟩
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hm⟩⟩))
    · have hya : y ≠ a := fun e => hx (ua x (e ▸ hyx))
      have hyb : y ≠ b := fun e => hx (ub x (e ▸ hyx))
      exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hyb, Finset.mem_erase.mpr ⟨hya, hy⟩⟩), hyx⟩
  have hbM : b ∈ M.erase a := Finset.mem_erase.mpr ⟨hab.symm, leafMem b ub⟩
  have hlt : T.card < M.card := calc
    T.card ≤ ((M.erase a).erase b).card + 1 := Finset.card_insert_le _ _
    _ = (M.erase a).card := Finset.card_erase_add_one hbM
    _ < M.card := Finset.card_erase_lt_of_mem (leafMem a ua)
  exact hlt.not_ge (hM.2.trans_le (G.dominationNumber_le_card hT))

/-- In a finite simple graph, a vertex with a nonempty neighborhood consisting entirely
of critical vertices lies in no minimum dominating set.

Source: [M. Ishitsuka, T. Akutsu and J. C. Nacher, *Critical controllability in proteome-wide
protein interaction network integrating transcriptome* (Methods,
Proposition 1)][ishitsuka2016critical] (not read; unverified). -/
theorem isDominationRedundant_of_forall_adj_critical (hne : (G.neighborSet v).Nonempty)
    (hc : ∀ w, G.Adj v w → G.IsDominationCritical w) : G.IsDominationRedundant v := by
  classical
  intro M hM hv
  have keep (w : V) (hw : G.Adj v w) : w ∈ M.erase v :=
    Finset.mem_erase.mpr ⟨hw.ne.symm, hc w hw M hM⟩
  have hT : G.IsDominating ↑(M.erase v) := by
    intro x
    by_cases hx : x = v
    · subst x
      obtain ⟨w, hw⟩ := hne
      exact Or.inr ⟨w, keep w hw, (show G.Adj v w from hw).symm⟩
    rcases hM.1 x with hm | ⟨y, hy, hyx⟩
    · exact Or.inl (Finset.mem_erase.mpr ⟨hx, hm⟩)
    · by_cases hyv : y = v
      · exact Or.inl (keep x (hyv ▸ hyx))
      · exact Or.inr ⟨y, Finset.mem_erase.mpr ⟨hyv, hy⟩, hyx⟩
  exact (Finset.card_erase_lt_of_mem hv).not_ge (hM.2.trans_le (G.dominationNumber_le_card hT))

/-- **One constrained test for intermittency.** Given a minimum dominating set `M` of a finite
simple graph, keep any known critical vertices `I` in and any known redundant vertices `O` out.
A vertex is intermittent exactly when reversing its membership in `M` is feasible for a
dominating set of at most the same size, subject to these fixed choices.

Source: Derived here from the test in [M. Ishitsuka, T. Akutsu and J. C. Nacher, *Critical
controllability in proteome-wide protein interaction network integrating transcriptome*
(Methods, algorithm description)][ishitsuka2016critical] (not read; unverified). -/
theorem IsMinimumDominating.isDominationIntermittent_iff {M : Finset V}
    (hM : G.IsMinimumDominating M) {I O : Set V} (hi : ∀ x ∈ I, G.IsDominationCritical x)
    (ho : ∀ x ∈ O, G.IsDominationRedundant x) (v : V) :
    G.IsDominationIntermittent v ↔ ∃ T : Finset V, G.IsDominating ↑T ∧ T.card ≤ M.card ∧
      I ⊆ ↑T ∧ Disjoint O ↑T ∧ (v ∈ T ↔ v ∉ M) := by
  classical
  constructor
  · rintro ⟨hnc, hnr⟩
    obtain ⟨T, ht, hflip⟩ : ∃ T : Finset V, G.IsMinimumDominating T ∧ (v ∈ T ↔ v ∉ M) := by
      by_cases hv : v ∈ M
      · unfold IsDominationCritical at hnc
        push Not at hnc
        obtain ⟨T, ht, hvT⟩ := hnc
        exact ⟨T, ht, by simp [hv, hvT]⟩
      · unfold IsDominationRedundant at hnr
        push Not at hnr
        obtain ⟨T, ht, hvT⟩ := hnr
        exact ⟨T, ht, by simp [hv, hvT]⟩
    exact ⟨T, ht.1, (ht.2.trans hM.2.symm).le, fun x hx => hi x hx T ht,
      Set.disjoint_left.mpr fun x hx => ho x hx T ht, hflip⟩
  · rintro ⟨T, hd, hle, -, -, hflip⟩
    have ht : G.IsMinimumDominating T :=
      ⟨hd, le_antisymm (hle.trans_eq hM.2) (G.dominationNumber_le_card hd)⟩
    exact ⟨fun hc => hflip.mp (hc T ht) (hc M hM), fun hr => hr T ht (hflip.mpr (hr M hM))⟩

end SimpleGraph
