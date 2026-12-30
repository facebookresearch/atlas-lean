/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsReduciblePatternSets
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass206
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass219
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass61
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass99
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderCatalan
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderExchange
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderIntervals
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern120
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern201
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderPattern210
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderQuadratic
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderTables
import MathlibExt.Combinatorics.Enumerative.WeakAscentClass86
import MathlibExt.Combinatorics.Enumerative.WeakAscentWilfClass162
import MathlibExt.Combinatorics.Enumerative.WeakAscentWilfClass205

/-!
# Wilf classes of weak ascent sequences avoiding four patterns of length three

This module counts the distinct counting sequences of the weak ascent sequences that avoid one of
the 715 quadruples of patterns of length three.
-/

namespace MetaMathlibExt

namespace weakAscent_wilf_classes_quadruples

open List
open AscentProfile (Entry Flags Sat flagsOf comb)
open WeakAscentProfile
open PowerSeries (X)

/-! ### Sets of patterns -/

private def has (F : Flags) : List ℕ → Bool
  | [0, 0, 0] => F.p000
  | [0, 0, 1] => F.p001
  | [0, 1, 0] => F.p010
  | [0, 1, 1] => F.p011
  | [0, 1, 2] => F.p012
  | [0, 2, 1] => F.p021
  | [1, 0, 0] => F.p100
  | [1, 0, 1] => F.p101
  | [1, 0, 2] => F.p102
  | [1, 1, 0] => F.p110
  | [1, 2, 0] => F.p120
  | [2, 0, 1] => F.p201
  | [2, 1, 0] => F.p210
  | _ => false

private def patterns (F : Flags) : Finset (List ℕ) := lengthThreePatterns.filter (has F ·)

private theorem patterns_subset (F : Flags) : patterns F ⊆ lengthThreePatterns :=
  Finset.filter_subset ..

private theorem mem_patterns {F : Flags} {p : List ℕ} :
    p ∈ patterns F ↔ p ∈ lengthThreePatterns ∧ has F p = true :=
  Finset.mem_filter

private theorem flagsOf_patterns (F : Flags) : flagsOf (patterns F) = F := by
  simp [flagsOf, mem_patterns, lengthThreePatterns, has]

private theorem avoiders_closure (F : Flags) (n : ℕ) :
    weakAscentAvoiders (patterns (closure F)) n = weakAscentAvoiders (patterns F) n := by
  ext w
  refine and_congr_right fun hl => and_congr_right fun hw => ?_
  have h := fun (CB : Finset (List ℕ) × Finset (List ℕ)) hCB
      (hP : ∀ p ∈ CB.1, ¬ ContainsPattern w p) =>
    ((reducible_pattern_sets CB hCB n).2 ▸ (⟨hl, hw, hP⟩ : w ∈ weakAscentAvoiders CB.1 n) :
      w ∈ weakAscentAvoiders CB.2 n).2.2
  simp only [forall_mem_cons, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  simp only [mem_patterns, and_imp, lengthThreePatterns, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, has]
  generalize ContainsPattern w [0, 0, 0] = a₀ at *
  generalize ContainsPattern w [0, 0, 1] = a₁ at *
  generalize ContainsPattern w [0, 1, 0] = a₂ at *
  generalize ContainsPattern w [0, 1, 1] = a₃ at *
  generalize ContainsPattern w [0, 1, 2] = a₄ at *
  generalize ContainsPattern w [0, 2, 1] = a₅ at *
  generalize ContainsPattern w [1, 0, 0] = a₆ at *
  generalize ContainsPattern w [1, 0, 1] = a₇ at *
  generalize ContainsPattern w [1, 0, 2] = a₈ at *
  generalize ContainsPattern w [1, 1, 0] = a₉ at *
  generalize ContainsPattern w [1, 2, 0] = b₀ at *
  generalize ContainsPattern w [2, 0, 1] = b₁ at *
  generalize ContainsPattern w [2, 1, 0] = b₂ at *
  clear hl hw
  simp only [closure, Bool.or_eq_true, Bool.and_eq_true, or_imp, and_imp, imp_and]
  constructor
  · clear h
    simp +contextual
  · intro H
    constructorm* _ ∧ _ <;> intros <;> grind

-- The numbers of weak ascent sequences that avoid the patterns with the given flags.
private noncomputable def numbers (F : Flags) (n : ℕ) : ℕ :=
  (weakAscentAvoiders (patterns F) n).ncard

private theorem numbers_zero (F : Flags) : numbers F 0 = 1 :=
  ncard_weakAscentAvoiders_zero (patterns_subset F)

private theorem numbers_succ (F : Flags) (n : ℕ) :
    numbers F (n + 1) = paths (closure F) n start := by
  rw [numbers, ← avoiders_closure, ncard_weakAscentAvoiders (patterns_subset _), flagsOf_patterns]

private theorem numbers_congr {F G : Flags}
    (h : ∀ n, paths (closure F) n start = paths (closure G) n start) : numbers F = numbers G := by
  funext n
  cases n with
  | zero => rw [numbers_zero, numbers_zero]
  | succ n => rw [numbers_succ, numbers_succ, h]

/-! ### Quadruples with the same numbers -/

private theorem numbers_of_paths {k l : List ℕ} (k' l' : List ℕ)
    (hk : closure (forbid k) = forbid k') (hl : closure (forbid l) = forbid l')
    (h : ∀ n, paths (forbid k') n start = paths (forbid l') n start) :
    numbers (forbid k) = numbers (forbid l) :=
  numbers_congr (by rwa [hk, hl])

private theorem numbers_of_ncard {F G : Flags} {P Q : Finset (List ℕ)} (hP : patterns F = P)
    (hQ : patterns G = Q)
    (h : ∀ n, (weakAscentAvoiders P n).ncard = (weakAscentAvoiders Q n).ncard) :
    numbers F = numbers G := by
  subst hP hQ
  exact funext h

private theorem numbers_of_sat {c : Entry × List (List ℕ)} (hc : c ∈ recurrences) {k l : List ℕ}
    (hk : k ∈ c.2) (hl : Sat c.1 fun n => paths (closure (forbid l)) n start) :
    numbers (forbid k) = numbers (forbid l) :=
  numbers_congr (congrFun (((recurrences_sat hc).1 k hk).eq (recurrences_sat hc).2 hl))

private theorem numbers_eq_021 :
    numbers (forbid [0, 21, 101, 102]) = numbers (forbid [0, 21, 101, 120]) ∧
      numbers (forbid [0, 21, 101, 102]) = numbers (forbid [0, 21, 110, 120]) := by
  have hs (k l : List ℕ) (h1 : paths (closure (forbid k)) 1 start =
      paths (closure (forbid l)) 1 start)
      (h : ∀ n, 3 ≤ n → numbers (forbid k) n = numbers (forbid l) n) :
      numbers (forbid k) = numbers (forbid l) := by
    funext n
    match n with
    | 0 => rw [numbers_zero, numbers_zero]
    | 1 => rw [numbers_succ, numbers_succ]; rfl
    | 2 => rw [numbers_succ, numbers_succ, h1]
    | n + 3 => exact h _ (by omega)
  have h1 : patterns (forbid [0, 21, 101, 102]) = {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 0, 2]} := by
    decide
  have h2 : patterns (forbid [0, 21, 101, 120]) = {[0, 0, 0], [0, 2, 1], [1, 0, 1], [1, 2, 0]} := by
    decide
  have h3 : patterns (forbid [0, 21, 110, 120]) = {[0, 0, 0], [0, 2, 1], [1, 1, 0], [1, 2, 0]} := by
    decide
  refine ⟨hs _ _ (by decide) fun n hn => ?_, hs _ _ (by decide) fun n hn => ?_⟩
  · rw [numbers, numbers, h1, h2]
    exact (weakAscent_class86_card_eq_motzkin n hn).2.1.trans
      (weakAscent_class86_card_eq_motzkin n hn).1.symm
  · rw [numbers, numbers, h1, h3]
    exact (weakAscent_class86_card_eq_motzkin n hn).2.1.trans
      (weakAscent_class86_card_eq_motzkin n hn).2.2.symm

private theorem numbers_eq_102 :
    numbers (forbid [12, 102, 110, 120]) = numbers (forbid [11, 102, 120, 201]) := by
  have hc : (⟨[503, 248, 121, 58, 27, 12, 5, 2, 1], [0, 5, 0], [2, 0, 4]⟩,
      [[12, 102, 110, 120], [12, 101, 102, 201], [12, 21, 102, 120], [11, 21, 101, 102]]) ∈
        recurrences := by simp [recurrences]
  refine numbers_of_sat hc (by decide) ?_
  have h (n : ℕ) : paths (closure (forbid [11, 102, 120, 201])) (n + 3) start +
      5 * paths (closure (forbid [11, 102, 120, 201])) (n + 1) start =
        4 * paths (closure (forbid [11, 102, 120, 201])) (n + 2) start +
          2 * paths (closure (forbid [11, 102, 120, 201])) n start := by
    have h := weakAscent_wilf_class93.2
    rw [show ({[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]} : Finset (List ℕ)) =
      patterns (forbid [11, 102, 120, 201]) by decide] at h
    generalize hB : PowerSeries.mk _ = B at h
    have h' : B - X * (B + B + B + B) + X * (X * (B + B + B + B + B)) - X * (X * (X * (B + B))) =
        X * (X * (X * (1 + 1)) - X * (1 + 1) + 1) := by linear_combination h
    have h' := congrArg (PowerSeries.coeff (n + 1 + 1 + 1 + 1)) h'
    subst hB
    simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at h'
    have hn := numbers_succ (forbid [11, 102, 120, 201])
    simp only [numbers] at hn
    simp only [hn, Nat.add_assoc, Nat.reduceAdd] at h'
    omega
  have h0 : paths (closure (forbid [11, 102, 120, 201])) 0 start = 1 := rfl
  have h1 : paths (closure (forbid [11, 102, 120, 201])) 1 start = 2 := by decide
  have h2 : paths (closure (forbid [11, 102, 120, 201])) 2 start = 5 := by decide
  generalize paths (closure (forbid [11, 102, 120, 201])) = f at *
  refine ⟨?_, fun n => ?_⟩
  · have h3 := h 0
    have h4 := h 1
    have h5 := h 2
    have h6 := h 3
    have h7 := h 4
    have h8 := h 5
    simp only [Nat.reduceAdd, Nat.zero_add] at h3 h4 h5 h6 h7 h8
    simp [range_succ]
    omega
  · have h3 := h n
    simp only [comb, cons_append, nil_append, Nat.zero_add, Nat.reduceAdd, Nat.add_zero]
    omega

private theorem numbers_eq_011_120 :
    numbers (forbid [11, 101, 102, 120]) = numbers (forbid [11, 21, 101, 120]) := by
  have hc : (⟨[704, 320, 144, 64, 28, 12, 5, 2, 1], [0, 4, 0, 1, 7, 0], [0, 0, 8, 0, 0, 5]⟩,
      [[11, 101, 102, 120], [11, 21, 100, 101]]) ∈ recurrences := by simp [recurrences]
  refine numbers_of_sat hc (by decide) ?_
  rw [show closure (forbid [11, 21, 101, 120]) = forbid [11, 21, 101, 110, 120, 201, 210] by decide]
  have h := paths_021_add_two
  have h0 : paths (forbid [11, 21, 101, 110, 120, 201, 210]) 0 start = 1 := rfl
  have h1 : paths (forbid [11, 21, 101, 110, 120, 201, 210]) 1 start = 2 := by decide
  generalize paths (forbid [11, 21, 101, 110, 120, 201, 210]) = f at *
  refine ⟨?_, fun n => ?_⟩
  · simp [range_succ, h, h0, h1]
  · have h2 := h n
    have h3 := h (n + 1)
    have h4 := h (n + 2)
    have h5 := h (n + 3)
    have h6 := h (n + 4)
    simp only [Nat.pow_succ, Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5 h6
    simp only [comb, cons_append, nil_append, Nat.zero_add, Nat.reduceAdd, Nat.add_zero]
    omega

private theorem numbers_eq_011_201 :
    numbers (forbid [11, 100, 201, 210]) = numbers (forbid [11, 101, 102, 110]) := by
  have hc : (⟨[1597, 610, 233, 89, 34, 13, 5, 2, 1], [1, 0, 8, 0], [0, 5, 0, 5]⟩,
      [[11, 100, 201, 210]]) ∈ recurrences := by simp [recurrences]
  refine numbers_of_sat hc (by decide) ?_
  rw [show closure (forbid [11, 101, 102, 110]) = forbid [11, 101, 102, 110] by decide]
  have h := paths_011_102_add_two
  have h0 : paths (forbid [11, 101, 102, 110]) 0 start = 1 := rfl
  have h1 : paths (forbid [11, 101, 102, 110]) 1 start = 2 := by decide
  generalize paths (forbid [11, 101, 102, 110]) = f at *
  refine ⟨?_, fun n => ?_⟩
  · have h2 := h 0
    have h3 := h 1
    have h4 := h 2
    have h5 := h 3
    have h6 := h 4
    have h7 := h 5
    have h8 := h 6
    simp only [Nat.reduceAdd, Nat.zero_add] at h2 h3 h4 h5 h6 h7 h8
    simp [range_succ]
    omega
  · have h2 := h n
    have h3 := h (n + 1)
    have h4 := h (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4
    simp only [comb, cons_append, nil_append, Nat.zero_add, Nat.reduceAdd, Nat.add_zero]
    omega

private theorem pairs_eq : ∀ c ∈ pairs, numbers (forbid c.1) = numbers (forbid c.2) := by
  simp only [pairs, forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · exact numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class61
  · exact numbers_of_paths [0, 10, 101, 120] [0, 10, 110, 120] (by decide)
      (by decide) paths_000_101_eq_110
  · exact numbers_eq_021.1
  · exact numbers_eq_021.2
  · exact numbers_eq_102
  · exact numbers_eq_102.trans (numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class93.1)
  · exact numbers_eq_011_120
  · exact numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class99
  · exact numbers_eq_011_201
  · exact numbers_of_paths [11, 100, 101, 110, 201] [11, 21, 101, 110, 201, 210] (by decide)
      (by decide) paths_011_100_eq_021
  · exact numbers_of_paths [11, 101, 110, 201] [10, 21, 100, 101, 102, 110, 120, 201, 210]
      (by decide) (by decide) fun n => (paths_010_021_eq_011 n).symm
  · exact numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class162
  · exact numbers_of_paths [10, 100, 120, 201] [10, 110, 120, 201] (by decide)
      (by decide) fun n => (paths_100_eq_110 n).1
  · exact numbers_of_paths [10, 100, 110, 201] [10, 101, 110, 201] (by decide)
      (by decide) fun n => (paths_100_eq_101 n).1
  · exact numbers_of_paths [10, 101, 120, 210] [10, 110, 120, 210] (by decide)
      (by decide) paths_101_eq_110
  · exact numbers_of_paths [10, 100, 201, 210] [10, 101, 201, 210] (by decide)
      (by decide) fun n => (paths_100_eq_101 n).2.1
  · exact numbers_of_paths [21, 101, 102, 120, 201, 210] [21, 100, 102, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).1.symm
  · exact numbers_of_paths [21, 101, 102, 120, 201, 210] [21, 102, 110, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.1.symm
  · exact numbers_of_paths [21, 101, 110, 120, 201, 210] [21, 100, 101, 102, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.2.1.symm
  · exact numbers_of_paths [21, 101, 110, 120, 201, 210] [21, 100, 101, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.2.2.1.symm
  · exact numbers_of_paths [21, 101, 110, 120, 201, 210] [21, 100, 110, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.2.2.2.1.symm
  · exact numbers_of_paths [21, 110, 120, 201, 210] [21, 100, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.2.2.2.2.1.symm
  · exact numbers_of_paths [21, 110, 120, 201, 210] [21, 101, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_021_eq n).2.2.2.2.2.2.symm
  · exact numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class205
  · exact numbers_of_ncard (by decide) (by decide) fun n => (weakAscent_wilf_class206 n).1
  · exact numbers_of_ncard (by decide) (by decide) fun n => (weakAscent_wilf_class206 n).2.1
  · exact numbers_of_ncard (by decide) (by decide) fun n => (weakAscent_wilf_class206 n).2.2
  · exact numbers_of_paths [21, 120, 201, 210] [101, 102, 110, 201] (by decide)
      (by decide) paths_021_120_eq_101
  · exact numbers_of_paths [100, 101, 120, 201] [101, 110, 120, 201] (by decide)
      (by decide) fun n => (paths_100_eq_110 n).2.1
  · exact numbers_of_ncard (by decide) (by decide) weakAscent_wilf_class219
  · exact numbers_of_paths [100, 110, 201, 210] [101, 110, 201, 210] (by decide)
      (by decide) fun n => (paths_100_eq_101 n).2.2
  · exact numbers_of_paths [100, 120, 201, 210] [110, 120, 201, 210] (by decide)
      (by decide) fun n => (paths_100_eq_110 n).2.2

/-! ### Counting the classes -/

private theorem exists_quadruple {P : Finset (List ℕ)}
    (hP : P ∈ lengthThreePatterns.powersetCard 4) :
    ∃ l ∈ sublistsLen 4 codes, patterns (forbid l) = P := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
  let digits (k : ℕ) : List ℕ := [k / 100, k / 10 % 10, k % 10]
  refine ⟨codes.filter (digits · ∈ P), mem_sublistsLen.mpr ⟨filter_sublist, ?_⟩, ?_⟩
  · have h1 : ((codes.filter (digits · ∈ P)).map digits).toFinset = P := by
      have h : ∀ p ∈ lengthThreePatterns, ∃ k ∈ codes, digits k = p := by decide
      ext p
      simp only [mem_toFinset, mem_map, mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨k, ⟨-, hk⟩, rfl⟩
        exact hk
      · intro hp
        obtain ⟨k, hk, rfl⟩ := h p (hsub hp)
        exact ⟨k, ⟨hk, hp⟩, rfl⟩
    have h2 : ((codes.filter (digits · ∈ P)).map digits).Nodup :=
      (show (codes.map digits).Nodup by decide).sublist (filter_sublist.map digits)
    rw [← hcard, ← h1, toFinset_card_of_nodup h2, length_map, h1]
  · ext p
    rw [mem_patterns]
    constructor
    · rintro ⟨hp, h⟩
      simp only [lengthThreePatterns, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [has, codes, digits] using h
    · intro h
      have hp := hsub h
      refine ⟨hp, ?_⟩
      simp only [lengthThreePatterns, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [has, codes, digits] using h

private theorem classes_check : classes.length = 228 ∧
    (∀ t ∈ classes, (patterns (forbid t.1)).card = 4) ∧
      (∀ c ∈ recurrences, c.2.headD [] ∈ c.2 ∧ c.2.headD [] ∈ classes.map Prod.fst) ∧
        (∀ t ∈ others, t.1 ∈ classes.map Prod.fst) ∧
          ∀ c ∈ pairs, c.1 ∈ classes.map Prod.fst := by
  decide +kernel

private theorem exists_class {l : List ℕ} (hl : l ∈ sublistsLen 4 codes) :
    numbers (forbid l) = numbers (forbid [100, 101, 110, 201]) ∨
      ∃ t ∈ classes, numbers (forbid l) = numbers (forbid t.1) := by
  obtain ⟨-, -, h1, h2, h3⟩ := classes_check
  obtain ⟨m, hm, h⟩ := exists_representative hl
  rw [numbers_congr (F := forbid l) (G := forbid m) (by rw [h]; exact fun _ => rfl)]
  simp only [representatives, mem_cons, mem_append, mem_flatMap, mem_map] at hm
  have hin {k : List ℕ} (hk : k ∈ classes.map Prod.fst)
      (h : numbers (forbid m) = numbers (forbid k)) :
      ∃ t ∈ classes, numbers (forbid m) = numbers (forbid t.1) := by
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hk
    exact ⟨t, ht, h⟩
  rcases hm with ((rfl | ⟨c, hc, hm⟩) | ⟨t, ht, rfl⟩) | ⟨c, hc, rfl⟩
  · exact .inl rfl
  · exact .inr (hin (h1 c hc).2 (numbers_of_sat hc hm ((recurrences_sat hc).1 _ (h1 c hc).1)))
  · exact .inr (hin (h2 t ht) rfl)
  · exact .inr (hin (h3 c hc) (pairs_eq c hc).symm)

private theorem numbers_nodup : (classes.map fun t => numbers (forbid t.1)).Nodup := by
  refine .of_map (fun f n => f (n + 1)) ?_
  rw [map_map]
  convert classes_nodup using 2
  funext t n
  exact numbers_succ _ n

end weakAscent_wilf_classes_quadruples

open weakAscent_wilf_classes_quadruples WeakAscentProfile in
/-- **WA-Wilf classes of pattern quadruples.** Write $\mathrm{WA}_n(P)$ for the set of weak ascent
sequences of length $n$ avoiding every pattern in $P$, and call two sets of patterns $P$ and $Q$
WA-Wilf equivalent when $|\mathrm{WA}_n(P)| = |\mathrm{WA}_n(Q)|$ for every $n \ge 0$. As $P$
ranges over the $4$-element subsets of the thirteen patterns of length three, the counting
sequences $n \mapsto |\mathrm{WA}_n(P)|$ take exactly $228$ or exactly $229$ distinct values;
that is, there are $228$ or $229$ WA-Wilf equivalence classes of such quadruples.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 2 (`integers-2025-A80-thm-2`). -/
public theorem weakAscent_wilf_classes_quadruples :
    ((fun P : Finset (List ℕ) => fun n : ℕ => (weakAscentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 228 ∨
      ((fun P : Finset (List ℕ) => fun n : ℕ => (weakAscentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 229 := by
  classical
  obtain ⟨h1, h2, -⟩ := classes_check
  let A := (classes.map fun t => numbers (forbid t.1)).toFinset
  have hA : A.card = 228 := by
    rw [List.toFinset_card_of_nodup numbers_nodup, List.length_map, h1]
  have hS : (fun P : Finset (List ℕ) => fun n : ℕ => (weakAscentAvoiders P n).ncard) ''
      ↑(lengthThreePatterns.powersetCard 4) =
        ((insert (numbers (forbid [100, 101, 110, 201])) A : Finset (ℕ → ℕ)) : Set (ℕ → ℕ)) := by
    ext f
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, A, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨l, hl, rfl⟩ := exists_quadruple hP
      exact (exists_class hl).imp id fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨_, Finset.mem_powersetCard.mpr ⟨patterns_subset _, by decide⟩, rfl⟩
      · exact ⟨_, Finset.mem_powersetCard.mpr ⟨patterns_subset _, h2 t ht⟩, rfl⟩
  rw [hS, Set.ncard_coe_finset]
  by_cases h : numbers (forbid [100, 101, 110, 201]) ∈ A
  · exact .inl (by rw [Finset.insert_eq_of_mem h, hA])
  · exact .inr (by rw [Finset.card_insert_of_notMem h, hA])

end MetaMathlibExt
