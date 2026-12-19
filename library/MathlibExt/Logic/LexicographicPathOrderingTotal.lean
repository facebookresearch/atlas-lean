/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.LexicographicPathOrdering

/-!
# Totality of the lexicographic path ordering on ground terms

For a precedence that is total on the function symbols, the lexicographic path ordering
`lexicographicPathOrdering` compares any two ground terms, the terms without variables
(`lexicographicPathOrdering_total_of_varFinset_eq_empty`). The proof uses only the defining
clauses, by induction on the first term and then on the second.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, Theorem 4.30, p. 120 (not read;
unverified).
-/

@[expose] public section

namespace MathlibExt.Logic.LexicographicPathOrderingWanted

open FirstOrder FirstOrder.Language

universe u v u'

/-- **The lexicographic path ordering is total on ground terms.** Let $\succ_{\mathrm{lpo}}$ be the
lexicographic path ordering on the terms over a finite signature with countably infinite variables,
induced by a precedence $\succ$ on the function symbols that is total: for any two function symbols
$f$ and $g$, $f \prec g$, $g \prec f$ or $f = g$. Then $\succ_{\mathrm{lpo}}$ is total on ground
terms: for all terms $s$ and $t$ without variables, $s \succ_{\mathrm{lpo}} t$,
$t \succ_{\mathrm{lpo}} s$ or $s = t$. The precedence is the strict order of a partial order on the
function symbols `Σ n, L.Functions n`, and `htotal` says that it is total. Terms with variables
need not be comparable.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, Theorem 4.30, p. 120 (not read;
unverified). -/
theorem lexicographicPathOrdering_total_of_varFinset_eq_empty {L : Language.{u, v}} {α : Type u'}
    [DecidableEq α] [Countable α] [Infinite α] [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] [PartialOrder (Σ n, L.Functions n)]
    (htotal : ∀ a b : Σ n, L.Functions n, a < b ∨ b < a ∨ a = b) {s t : L.Term α}
    (hs : s.varFinset = ∅) (ht : t.varFinset = ∅) :
    (lexicographicPathOrdering L α).lpo s t ∨ (lexicographicPathOrdering L α).lpo t s ∨
      s = t := by
  induction s generalizing t with
  | var x => simp [Term.varFinset] at hs
  | @func m f sargs ihs =>
    induction t with
    | var y => simp [Term.varFinset] at ht
    | @func n g targs iht =>
      -- The arguments of a ground term are ground.
      have hsa : ∀ i, (sargs i).varFinset = ∅ := by
        have h := hs
        simp only [Term.varFinset, Finset.eq_empty_iff_forall_notMem, Finset.mem_biUnion,
          Finset.mem_univ, true_and, not_exists] at h
        exact fun i => Finset.eq_empty_iff_forall_notMem.mpr fun x => h x i
      have hta : ∀ j, (targs j).varFinset = ∅ := by
        have h := ht
        simp only [Term.varFinset, Finset.eq_empty_iff_forall_notMem, Finset.mem_biUnion,
          Finset.mem_univ, true_and, not_exists] at h
        exact fun j => Finset.eq_empty_iff_forall_notMem.mpr fun x => h x j
      -- Clause (a): an argument at or above the other term puts the application above it.
      by_cases ha : ∃ i, sargs i = .func g targs ∨
          (lexicographicPathOrdering L α).lpo (sargs i) (.func g targs)
      · exact Or.inl (((lexicographicPathOrdering L α).spec _ _).2
          (Or.inr ⟨m, n, f, sargs, g, targs, rfl, rfl, Or.inl ha⟩))
      by_cases hb : ∃ j, targs j = .func f sargs ∨
          (lexicographicPathOrdering L α).lpo (targs j) (.func f sargs)
      · exact Or.inr (Or.inl (((lexicographicPathOrdering L α).spec _ _).2
          (Or.inr ⟨n, m, g, targs, f, sargs, rfl, rfl, Or.inl hb⟩)))
      simp only [not_exists, not_or] at ha hb
      -- Otherwise each term is above every argument of the other.
      have hts : ∀ i, (lexicographicPathOrdering L α).lpo (.func g targs) (sargs i) := by
        intro i
        rcases ihs i (hsa i) ht with h | h | h
        · exact absurd h (ha i).2
        · exact h
        · exact absurd h (ha i).1
      have hst : ∀ j, (lexicographicPathOrdering L α).lpo (.func f sargs) (targs j) := by
        intro j
        rcases iht j (hta j) with h | h | h
        · exact h
        · exact absurd h (hb j).2
        · exact absurd h.symm (hb j).1
      rcases htotal ⟨m, f⟩ ⟨n, g⟩ with hlt | hlt | heq
      · -- Clause (b), with the head of the second term above that of the first.
        exact Or.inr (Or.inl (((lexicographicPathOrdering L α).spec _ _).2
          (Or.inr ⟨n, m, g, targs, f, sargs, rfl, rfl, Or.inr (Or.inl ⟨hlt, hts⟩)⟩)))
      · -- Clause (b), with the head of the first term above that of the second.
        exact Or.inl (((lexicographicPathOrdering L α).spec _ _).2
          (Or.inr ⟨m, n, f, sargs, g, targs, rfl, rfl, Or.inr (Or.inl ⟨hlt, hst⟩)⟩))
      · -- Equal heads: compare the argument lists at their first difference, by clause (c).
        obtain ⟨rfl, hfg⟩ := Sigma.mk.inj_iff.mp heq
        cases hfg
        by_cases hargs : sargs = targs
        · exact Or.inr (Or.inr (hargs ▸ rfl))
        obtain ⟨k, hk, hmin⟩ := WellFounded.has_min wellFounded_lt {i | sargs i ≠ targs i}
          (Function.ne_iff.mp hargs)
        have hbefore : ∀ j, j < k → sargs j = targs j := fun j hj =>
          not_not.mp fun hne => hmin j hne hj
        rcases ihs k (hsa k) (hta k) with h | h | h
        · exact Or.inl (((lexicographicPathOrdering L α).spec _ _).2
            (Or.inr ⟨m, m, f, sargs, f, targs, rfl, rfl,
              Or.inr (Or.inr ⟨rfl, rfl, hst, k, hbefore, h⟩)⟩))
        · exact Or.inr (Or.inl (((lexicographicPathOrdering L α).spec _ _).2
            (Or.inr ⟨m, m, f, targs, f, sargs, rfl, rfl,
              Or.inr (Or.inr ⟨rfl, rfl, hts, k, fun j hj => (hbefore j hj).symm, h⟩)⟩)))
        · exact absurd h hk

end MathlibExt.Logic.LexicographicPathOrderingWanted
