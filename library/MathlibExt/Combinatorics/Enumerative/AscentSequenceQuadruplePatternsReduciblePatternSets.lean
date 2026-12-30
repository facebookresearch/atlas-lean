/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternReductions


/-!
# Reducible pattern sets for ascent sequences

We transfer the 36 inversion-sequence pattern reductions to ascent sequences and weak ascent
sequences using their entry bounds and the equivalence of sublist and order-embedding containment.

## References

* David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
  Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 3.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted (IsAscentSeq wordAscents)

@[expose] public section

private theorem ascent_counts (w : List ℕ) :
    wordAscents w ≤ wordWeakAscents w ∧ wordWeakAscents w ≤ w.length - 1 := by
  induction w using wordWeakAscents.induct with
  | case1 => simp [wordAscents, wordWeakAscents]
  | case2 a => simp [wordAscents, wordWeakAscents]
  | case3 a b t ih =>
    simp only [wordAscents, wordWeakAscents, List.length_cons] at *
    split_ifs <;> omega

private theorem inversion_bound (w : List ℕ) (hw : IsWeakAscentSeq w) :
    ∀ i : Fin w.length, w.get i ≤ i := by
  intro i
  by_cases hi : i.val = 0
  · simpa [List.get_eq_getElem, hi] using (hw.1 (by omega)).le
  · have h := hw.2 i i.isLt
    have hcount := (ascent_counts (w.take i)).2
    simp only [List.length_take] at hcount
    simp only [List.get_eq_getElem]
    omega

private theorem ascent_is_weak (w : List ℕ) (hw : IsAscentSeq w) : IsWeakAscentSeq w :=
  ⟨hw.1, fun i hi => (hw.2 i hi).trans (Nat.add_le_add_right (ascent_counts _).1 1)⟩

private theorem contains_bridge (w : List ℕ) (p : Fin 3 → ℕ) :
    ContainsPattern w (List.ofFn p) ↔ InvSeqContainsPattern w.get p := by
  constructor
  · rintro ⟨s, hs, hlen, horder⟩
    simp only [List.length_ofFn] at hlen
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let g := (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans f
    refine ⟨g, ?_⟩
    intro a b
    have h := horder a (by simp) b (by simp)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn, List.getElem_ofFn] at h
    change w.get (f (Fin.cast hlen.symm a)) < w.get (f (Fin.cast hlen.symm b)) ↔ p a < p b
    rw [← hf, ← hf]
    simpa only [List.get_eq_getElem, Fin.val_cast] using h
  · rintro ⟨f, hf⟩
    let s := List.ofFn (fun i => w.get (f i))
    have hlen : s.length = 3 := List.length_ofFn
    refine ⟨s, ?_, by simp [s], ?_⟩
    · apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      refine ⟨(Fin.castOrderIso hlen).toOrderEmbedding.trans f, ?_⟩
      intro i
      simp only [s, List.get_ofFn]
      rfl
    · intro i hi j hj
      simp only [List.length_ofFn] at hi hj
      rw [List.getD_eq_getElem _ _ (by simpa only [s, List.length_ofFn] using hi),
        List.getD_eq_getElem _ _ (by simpa only [s, List.length_ofFn] using hj),
        List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hj)]
      simpa only [s, List.getElem_ofFn] using hf ⟨i, hi⟩ ⟨j, hj⟩

private theorem transfer_reduction
    {rows : List (Set (Fin 3 → ℕ) × (Fin 3 → ℕ))}
    {pairs : List (Finset (List ℕ) × Finset (List ℕ))}
    (hred : ∀ Cτ ∈ rows, ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ≤ i) →
      (∀ p ∈ Cτ.1, ¬ InvSeqContainsPattern e p) → ¬ InvSeqContainsPattern e Cτ.2)
    (hrows : List.Forall₂ (fun Cτ CB => List.ofFn '' Cτ.1 = ↑CB.1 ∧
      CB.1 ∪ {List.ofFn Cτ.2} = CB.2) rows pairs) :
    ∀ CB ∈ pairs, ∀ n : ℕ, ascentAvoiders CB.2 n = ascentAvoiders CB.1 n ∧
      weakAscentAvoiders CB.2 n = weakAscentAvoiders CB.1 n := by
  induction hrows with
  | nil => simp
  | @cons _ CB _ _ hpair _ ih =>
    rw [List.forall_mem_cons] at hred ⊢
    refine ⟨?_, ih hred.2⟩
    obtain ⟨hC, hB⟩ := hpair
    intro n
    have avoid (w : List ℕ) (hw : IsWeakAscentSeq w) :
        (∀ p ∈ CB.2, ¬ ContainsPattern w p) ↔ ∀ p ∈ CB.1, ¬ ContainsPattern w p := by
      rw [← hB, Finset.union_singleton, Finset.forall_mem_insert]
      refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
      rw [contains_bridge]
      apply hred.1 w.length w.get (inversion_bound w hw)
      intro p hp hpw
      have hmem := Set.mem_image_of_mem List.ofFn hp
      rw [hC] at hmem
      exact ha _ hmem ((contains_bridge w p).mpr hpw)
    constructor
    · ext w
      exact and_congr_right' (and_congr_right fun hw => avoid w (ascent_is_weak w hw))
    · ext w
      exact and_congr_right' (and_congr_right (avoid w))

/-- **Reducible pattern sets (Theorem 3).** For a set $P$ of patterns, let $A_n(P)$ and
$WA_n(P)$ be the sets of ascent sequences and of weak ascent sequences of length $n$ that
avoid every pattern in $P$. For each set $C$ of patterns and each pattern $\tau$ listed below,
with $B = C \cup \{\tau\}$, we have $A_n(B) = A_n(C)$ and $WA_n(B) = WA_n(C)$ for every
natural number $n$:

- $C = \{001\}$ and $\tau \in \{101, 102, 201\}$;
- $C = \{011\}$ and $\tau \in \{101, 110\}$;
- $C = \{012\}$ and $\tau \in \{102, 120\}$;
- $C = \{021\}$ and $\tau \in \{201, 210\}$;
- $C = \{000, 001\}$ and $\tau = 100$;
- $C = \{000, 011\}$ and $\tau \in \{100, 201, 210\}$;
- $C = \{000, 012\}$ and $\tau \in \{201, 210\}$;
- $C = \{000, 021\}$ and $\tau = 100$;
- $C = \{001, 010\}$ and $\tau \in \{021, 100, 110, 120, 210\}$;
- $C = \{001, 011\}$ and $\tau = 021$;
- $C = \{001, 012\}$ and $\tau = 021$;
- $C = \{001, 110\}$ and $\tau = 210$;
- $C = \{001, 120\}$ and $\tau = 210$;
- $C = \{010, 011\}$ and $\tau = 100$;
- $C = \{010, 012\}$ and $\tau \in \{101, 201\}$;
- $C = \{010, 021\}$ and $\tau \in \{100, 101, 102, 110, 120\}$;
- $C = \{001, 011, 012\}$, $\{001, 011, 100\}$ or $\{001, 012, 100\}$, and $\tau = 210$.

These are $36$ pairs $C \subsetneq B$. The paper writes $C \sim_r B$ and takes the result from
its reference [5].

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 3 (`integers-2025-A80-thm-3`). -/
public theorem reducible_pattern_sets :
    ∀ CB ∈ ([
      ({[0, 0, 1]}, {[0, 0, 1], [1, 0, 1]}), ({[0, 0, 1]}, {[0, 0, 1], [1, 0, 2]}),
      ({[0, 0, 1]}, {[0, 0, 1], [2, 0, 1]}), ({[0, 1, 1]}, {[0, 1, 1], [1, 0, 1]}),
      ({[0, 1, 1]}, {[0, 1, 1], [1, 1, 0]}), ({[0, 1, 2]}, {[0, 1, 2], [1, 0, 2]}),
      ({[0, 1, 2]}, {[0, 1, 2], [1, 2, 0]}), ({[0, 2, 1]}, {[0, 2, 1], [2, 0, 1]}),
      ({[0, 2, 1]}, {[0, 2, 1], [2, 1, 0]}),
      ({[0, 0, 0], [0, 0, 1]}, {[0, 0, 0], [0, 0, 1], [1, 0, 0]}),
      ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [1, 0, 0]}),
      ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [2, 0, 1]}),
      ({[0, 0, 0], [0, 1, 1]}, {[0, 0, 0], [0, 1, 1], [2, 1, 0]}),
      ({[0, 0, 0], [0, 1, 2]}, {[0, 0, 0], [0, 1, 2], [2, 0, 1]}),
      ({[0, 0, 0], [0, 1, 2]}, {[0, 0, 0], [0, 1, 2], [2, 1, 0]}),
      ({[0, 0, 0], [0, 2, 1]}, {[0, 0, 0], [0, 2, 1], [1, 0, 0]}),
      ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [0, 2, 1]}),
      ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1, 0, 0]}),
      ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1, 1, 0]}),
      ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [1, 2, 0]}),
      ({[0, 0, 1], [0, 1, 0]}, {[0, 0, 1], [0, 1, 0], [2, 1, 0]}),
      ({[0, 0, 1], [0, 1, 1]}, {[0, 0, 1], [0, 1, 1], [0, 2, 1]}),
      ({[0, 0, 1], [0, 1, 2]}, {[0, 0, 1], [0, 1, 2], [0, 2, 1]}),
      ({[0, 0, 1], [1, 1, 0]}, {[0, 0, 1], [1, 1, 0], [2, 1, 0]}),
      ({[0, 0, 1], [1, 2, 0]}, {[0, 0, 1], [1, 2, 0], [2, 1, 0]}),
      ({[0, 1, 0], [0, 1, 1]}, {[0, 1, 0], [0, 1, 1], [1, 0, 0]}),
      ({[0, 1, 0], [0, 1, 2]}, {[0, 1, 0], [0, 1, 2], [1, 0, 1]}),
      ({[0, 1, 0], [0, 1, 2]}, {[0, 1, 0], [0, 1, 2], [2, 0, 1]}),
      ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1, 0, 0]}),
      ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1, 0, 1]}),
      ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1, 0, 2]}),
      ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1, 1, 0]}),
      ({[0, 1, 0], [0, 2, 1]}, {[0, 1, 0], [0, 2, 1], [1, 2, 0]}),
      ({[0, 0, 1], [0, 1, 1], [0, 1, 2]}, {[0, 0, 1], [0, 1, 1], [0, 1, 2], [2, 1, 0]}),
      ({[0, 0, 1], [0, 1, 1], [1, 0, 0]}, {[0, 0, 1], [0, 1, 1], [1, 0, 0], [2, 1, 0]}),
      ({[0, 0, 1], [0, 1, 2], [1, 0, 0]}, {[0, 0, 1], [0, 1, 2], [1, 0, 0], [2, 1, 0]})] :
        List (Finset (List ℕ) × Finset (List ℕ))),
      ∀ n : ℕ, ascentAvoiders CB.2 n = ascentAvoiders CB.1 n ∧
        weakAscentAvoiders CB.2 n = weakAscentAvoiders CB.1 n
    := by
  refine transfer_reduction invSeq_reducible_pattern_sets ?_
  have triple (a b c : ℕ) : List.ofFn ![a, b, c] = [a, b, c] := rfl
  -- Expand each union from the left so the extra pattern comes last, as in the table.
  simp only [List.forall₂_cons, List.Forall₂.nil, Set.image_insert_eq, Set.image_singleton,
    Finset.coe_insert, Finset.coe_singleton, Finset.insert_union, Finset.singleton_union,
    triple, eq_self, true_and]

end

end MetaMathlibExt
