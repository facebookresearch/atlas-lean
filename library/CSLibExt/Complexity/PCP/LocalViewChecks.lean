/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary checks of local assignments

Each input constraint acquires a variable for its proposed local word. Its incidence checks
compare each claimed bit with the corresponding old variable and test the local predicate.
A false original constraint therefore costs at least one incidence, even for an arbitrary
choice of the auxiliary words. No hardness or PCP theorem is asserted.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.36, printed p. 383,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace Cslib.Complexity.LocalView

open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
open Finset

/-- **Boolean constraints with an explicit local table.**
An instance on $n$ Boolean variables has $m$ constraint occurrences. Each names $q$ positions
(repetitions allowed) and a Boolean predicate on the $q$ bits. Binary labels are the numbers
zero and one. Occurrences, not distinct predicates, are counted in the value.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 18.11, p. 357, and Claim 18.36,
p. 383, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source instance here,
with scopes supplied rather than recovered from a global predicate. -/
structure Instance (n m q : ℕ) where
  scope : Fin m → Fin q → Fin n
  test : Fin m → (Fin q → Fin 2) → Bool

variable {n m q : ℕ}

private abbrev Triple := ℕ × ℕ × List (ℕ × ℕ)

/-- **Allowed pairs for a local incidence.**
For a Boolean test on $q$ slots, pair its auxiliary variable with the old variable in a given
slot. List a pair for each accepted local tuple: its binary encoding and its bit at that slot.
The auxiliary index is offset by the number of original variables.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.36, p. 383,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof checks a satisfying local tuple
and its agreement on one incidence; the explicit allowed-pair list, including repeated scope
positions, is defined here. -/
def edge (I : Instance n m q) (i : Fin m) (j : Fin q) : ℕ × ℕ × List (ℕ × ℕ) :=
  (n + i.val, (I.scope i j).val, ((List.finRange (2 ^ q)).filter fun w ↦
    I.test i (finFunctionFinEquiv.symm w)).map fun w ↦ (w.val, (finFunctionFinEquiv.symm w j).val))

/-- **Compiling local Boolean tables to binary constraints.**
From $n$ variables and $m$ tests of arity $q$, form $n+m$ variables with alphabet size $2^q$.
For each of the $mq$ incidences output a binary constraint. Its first label encodes a local
word passing the test; its second must equal the indicated bit of that word. The compiler
enumerates $2^q$ possible first labels per incidence and emits at most that many allowed pairs.
The table is generated from local tuples and does not search over global assignments.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.36, p. 383,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft gives a complete linear-blowup
conversion to binary constraints on $2^q$ labels with gap loss $1/q$. Here the output is an
explicit list of allowed-pair constraints, one for every source slot. -/
def compile (I : Instance n m q) : CSPInstance :=
  (n + m, 2 ^ q, (List.finRange m).flatMap fun i ↦ List.ofFn (edge I i))

private def good (I : Instance n m q) (u : Fin n → Fin 2) (i : Fin m) : Bool :=
  I.test i (u ∘ I.scope i)

private def wordAt (s : Fin (n + m) → Fin (2 ^ q)) (i : Fin m) : Fin q → Fin 2 :=
  finFunctionFinEquiv.symm (s (Fin.natAdd n i))

private def bitAt (s : Fin (n + m) → Fin (2 ^ q)) (v : Fin n) : Fin 2 :=
  ⟨(s (v.castAdd m)).val % 2, Nat.mod_lt _ (by decide)⟩

private theorem sat_iff (I : Instance n m q) (s : Fin (n + m) → Fin (2 ^ q))
    (i : Fin m) (j : Fin q) :
    cspConstraintSat (compile I) s (edge I i j) ↔
      I.test i (wordAt s i) = true ∧ ((wordAt s i j).val = (s ((I.scope i j).castAdd m)).val) := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have ha := congrArg Prod.fst he
    change w.val = (s (Fin.natAdd n i)).val at ha
    have hwe : w = s (Fin.natAdd n i) := Fin.ext ha
    subst w
    exact ⟨(List.mem_filter.mp hw).2, congrArg Prod.snd he⟩
  · rintro ⟨ha, hb⟩
    refine ⟨Nat.add_lt_add_left i.isLt n, (I.scope i j).isLt.trans_le (Nat.le_add_right n m), ?_⟩
    exact List.mem_map.mpr ⟨s (Fin.natAdd n i), List.mem_filter.mpr ⟨List.mem_finRange _, ha⟩,
      Prod.ext rfl hb⟩

private theorem reject_slot (I : Instance n m q) (hq : 0 < q) (s : Fin (n + m) → Fin (2 ^ q))
    (i : Fin m)
    (h : good I (bitAt s) i = false) : ∃ j, ¬cspConstraintSat (compile I) s (edge I i j) := by
  by_contra! h'
  have H (j : Fin q) := (sat_iff I s i j).mp (h' j)
  have hw : wordAt s i = bitAt s ∘ I.scope i := by
    funext j; apply Fin.ext
    change (wordAt s i j).val = (s ((I.scope i j).castAdd m)).val % 2
    rw [← (H j).2, Nat.mod_eq_of_lt (wordAt s i j).isLt]
  have ht := (H ⟨0, hq⟩).1
  rw [hw] at ht; exact Bool.noConfusion (ht.symm.trans h)

private def extension (I : Instance n m q) (hq : 0 < q) (u : Fin n → Fin 2) :
    Fin (n + m) → Fin (2 ^ q) :=
  Fin.addCases (fun v ↦ (u v).castLE (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hq))
    (fun i ↦ finFunctionFinEquiv (u ∘ I.scope i))

private theorem sat_extension (I : Instance n m q) (hq : 0 < q) (u : Fin n → Fin 2)
    (i : Fin m) (hi : good I u i = true) (j : Fin q) :
    cspConstraintSat (compile I) (extension I hq u) (edge I i j) := by
  rw [sat_iff]; simpa [wordAt, extension, good] using hi

private theorem list_sum {a b : ℕ} {T : Type*} (f : Fin a → Fin b → T) (P : T → Bool) :
    (((List.finRange a).flatMap fun i ↦ List.ofFn (f i)).filter P).length =
    ∑ i, ∑ j, if P (f i j) then 1 else 0 := by
  have one {k : ℕ} (g : Fin k → T) : ((List.ofFn g).filter P).length =
      ∑ j, if P (g j) then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k jh =>
      rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]; split <;> simp [*, Nat.add_comm]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.filter_append, List.length_append,
      Fin.sum_univ_succ]
    simp only [List.flatMap_map, one, ih]

/-- **Size and perfect completeness of the incidence checks.**
For positive arity $q$, the compilation of $m$ Boolean predicates on $n$ variables is a
well-formed binary instance with $mq$ constraints and at most $2^q$ allowed pairs per
constraint. If some Boolean assignment satisfies every test, then some labelling satisfies
every check; this also holds for an empty constraint list.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.36, printed p. 383,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text states perfect completeness and $mq$ checks. The explicit
per-table bound and well-formedness, also for an empty constraint list, are proved here. -/
theorem compile_complete (I : Instance n m q) (hq : 0 < q) : CSPWellFormed (compile I) ∧
    (compile I).2.2.length = m * q ∧ (∀ e ∈ (compile I).2.2, e.2.2.length ≤ 2 ^ q) ∧
    ∀ u : Fin n → Fin 2, (∀ i, I.test i (u ∘ I.scope i) = true) →
      ∃ s, ∀ c ∈ (compile I).2.2, cspConstraintSat (compile I) s c := by
  have pick {c : Triple} (h : c ∈ (compile I).2.2) : ∃ i j, c = edge I i j := by
    obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hj; exact ⟨i, j, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc; obtain ⟨i, j, rfl⟩ := pick hc
    refine ⟨Nat.add_lt_add_left i.isLt n, (I.scope i j).isLt.trans_le (by simp [compile]), ?_⟩
    rintro p hp; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨w.isLt, (finFunctionFinEquiv.symm w j).isLt.trans_le
      (by simpa [compile] using Nat.pow_le_pow_right (by decide : 0 < 2) hq)⟩
  · simp [compile]
  · intro c hc; obtain ⟨i, j, rfl⟩ := pick hc
    exact (List.length_map _).le.trans
      (List.length_filter_le .. |>.trans (List.length_finRange ..).le)
  · intro u hu; exact ⟨extension I hq u, fun c hc ↦ by
      obtain ⟨i, j, rfl⟩ := pick hc; exact sat_extension I hq u i (hu i) j⟩

/-- **Gap transfer from local Boolean tests to binary checks.**
Assume $q,m>0$. If every Boolean assignment fails at least an $\varepsilon$ fraction of the
$m$ arity-$q$ tests ($\varepsilon$ rational), every labelling of the compiled binary instance
has satisfied fraction at most $1-\varepsilon/q$. A label outside the original two values
cannot hide an inconsistency. No assumption that an individual predicate is satisfiable is used.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 18.36, printed p. 383,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives
$\operatorname{val}(\phi)\le1-\varepsilon\Rightarrow\operatorname{val}(\psi)\le1-\varepsilon/q$
with $qm$ checks on $2^q$ labels. Here the bounds quantify over all assignments explicitly. -/
theorem compile_sound (I : Instance n m q) (hq : 0 < q) (hm : 0 < m) {ε : ℚ}
    (h : ∀ u : Fin n → Fin 2,
      ε * m ≤ ((univ.filter fun i ↦ I.test i (u ∘ I.scope i) = false).card : ℚ))
    (s : Fin (n + m) → Fin (2 ^ q)) : cspVal (compile I) s ≤ 1 - ε / q := by
  classical
  let ok (c : Triple) := decide (cspConstraintSat (compile I) s c)
  have row (i : Fin m) : (∑ j, if ok (edge I i j) then 1 else 0) +
      (if good I (bitAt s) i = false then 1 else 0) ≤ q := by
    rw [sum_boole]
    split
    · rename_i hb
      obtain ⟨j, hj⟩ := reject_slot I hq s i hb
      have hlt : #((univ : Finset (Fin q)).filter fun j ↦ ok (edge I i j) = true) <
          #(univ : Finset (Fin q)) := by
        apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset .., ?_⟩)
        intro he
        have hj' : j ∈ univ.filter fun k ↦ ok (edge I i k) = true := by rw [he]; exact mem_univ _
        exact hj (of_decide_eq_true (mem_filter.mp hj').2)
      simp only [card_univ, Fintype.card_fin] at hlt
      exact Nat.succ_le_of_lt hlt
    · simpa only [Nat.cast_id, Nat.add_zero] using
        (card_le_univ _).trans_eq (Fintype.card_fin q)
  have H := sum_le_sum fun i (_ : i ∈ univ) ↦ row i
  simp only [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at H
  have hl := (compile_complete I hq).2.1
  have hpos := Nat.mul_pos hm hq
  have hne : (compile I).2.2 ≠ [] := fun he ↦ by rw [he, List.length_nil] at hl; omega
  unfold cspVal
  rw [ite_eq_right hne, hl]
  have hcount := list_sum (edge I) ok
  change (((((compile I).2.2.filter ok).length : ℕ) : ℚ) / (↑(m * q) : ℚ)) ≤ _
  rw [show ((compile I).2.2.filter ok).length = _ from hcount, div_le_iff₀ (by positivity)]
  have hh := h (bitAt s)
  have hk : ((∑ i, ∑ j, if ok (edge I i j) then 1 else 0 : ℕ) : ℚ) +
      ((univ.filter fun i ↦ good I (bitAt s) i = false).card : ℚ) ≤ ↑(m * q) := by
    simp only [sum_boole]; exact_mod_cast H
  change ε * m ≤ ((univ.filter fun i ↦ good I (bitAt s) i = false).card : ℚ) at hh
  have heq : (1 - ε / q) * (↑(m * q) : ℚ) = ↑(m * q) - ε * m := by push_cast; field_simp
  rw [heq]; linarith

end Cslib.Complexity.LocalView
