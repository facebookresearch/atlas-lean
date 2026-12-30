/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# MAX-SAT: the one-half and seven-eighths bounds

Averaging over all `2 ^ n` assignments of `n` Boolean variables: a nonempty
clause is satisfied by at least half of them, and a clause with three literals
on three distinct variables by `7 / 8` of them. Summing over the clauses of a
formula gives an assignment satisfying at least that fraction of the clauses.

## Representation

* Clauses are finsets of literals `Lit n = Fin n × Bool` over the variables
  `Fin n`; `clauseSat x c` says that `x` satisfies some literal of `c`.
* A formula is an indexed family `F : ι → Finset (Lit n)` over a finset `s` of
  indices, so a clause occurring at several indices counts once per occurrence,
  as in the MAX-SAT objective. `max_sat_half` and `max_e3sat_seven_eighths` are
  stated this way.
* `max_sat_half_finset` and `max_e3sat_seven_eighths_finset` are the special
  case of a duplicate-free formula, given as a finset of clauses.
* `cnf_max_sat_half` and `cnf_max_e3sat_seven_eighths` state the bounds for the
  canonical formulas `Cslib.Logic.LegacyPL.CNF` (lists of clauses, so repeated
  clauses are kept) under the canonical semantics
  `Cslib.Logic.LegacyPL.CNFClause.Satisfies`, counting satisfied clause positions.
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.MaxSAT

open Cslib.Logic.LegacyPL

/-- A literal over variables `Fin n`: `(var, positive)`. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- An assignment satisfies a clause, a finset of literals, if it satisfies
some literal in it. -/
def clauseSat {n : ℕ} (x : Fin n → Bool) (c : Finset (Lit n)) : Prop :=
  ∃ l ∈ c, x l.1 = l.2

noncomputable instance {n : ℕ} (x : Fin n → Bool) (c : Finset (Lit n)) :
    Decidable (clauseSat x c) :=
  Classical.propDecidable _

/-- If no two distinct literals of the clause `c` over the variables `Fin n` share a variable,
then at least a fraction `1 - 1 / 2 ^ |c|` of the `2 ^ n` assignments satisfy `c`. -/
private lemma sat_card_ge {n : ℕ} {c : Finset (Lit n)}
    (hInj : Set.InjOn (fun l : Lit n => l.1) (c : Set (Lit n))) :
    (1 - 1 / 2 ^ c.card : ℝ) * 2 ^ n ≤
      ((Finset.univ.filter (fun x : Fin n → Bool => clauseSat x c)).card : ℝ) := by
  classical
  -- An assignment falsifies `c` exactly when it avoids, at each variable, the values in `c`.
  have hfalse : Finset.univ.filter (fun x : Fin n → Bool => ¬ clauseSat x c) =
      Fintype.piFinset (fun v => Finset.univ.filter (fun b => (v, b) ∉ c)) := by
    ext x
    simp only [Finset.mem_filter_univ, Fintype.mem_piFinset]
    exact ⟨fun h v hv => h ⟨_, hv, rfl⟩, fun h ⟨l, hl, hx⟩ => h l.1 (by rwa [hx])⟩
  have hvar : ∀ v, (Finset.univ.filter (fun b => (v, b) ∉ c)).card *
      (if v ∈ c.image Prod.fst then 2 else 1) = 2 := by
    intro v
    have hnot : ¬ ((v, true) ∈ c ∧ (v, false) ∈ c) := fun h => by
      simpa using hInj h.1 h.2 rfl
    by_cases h₁ : (v, true) ∈ c <;> by_cases h₂ : (v, false) ∈ c <;>
      simp_all [Finset.filter_insert, Finset.filter_singleton]
  have hcount : (Finset.univ.filter (fun x : Fin n → Bool => ¬ clauseSat x c)).card *
      2 ^ c.card = 2 ^ n := by
    rw [hfalse, Fintype.card_piFinset, ← Finset.card_image_of_injOn hInj, ← Finset.prod_const,
      ← Fintype.prod_ite_mem (c.image _), ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl fun v _ => hvar v).trans (by simp)
  have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Fin n → Bool => clauseSat x c)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htotal
  have hcount' : (1 / 2 ^ c.card : ℝ) * 2 ^ n =
      ((Finset.univ.filter (fun x : Fin n → Bool => ¬ clauseSat x c)).card : ℝ) := by
    rw [one_div_mul_eq_div, div_eq_iff (pow_ne_zero _ two_ne_zero)]
    exact_mod_cast hcount.symm
  rw [sub_mul, one_mul, hcount', sub_le_iff_le_add]
  exact_mod_cast htotal.ge

/-- Averaging over all assignments: if every clause `F i` with `i ∈ s` contains `k` literals on
`k` distinct variables, then some assignment satisfies the clauses at no fewer than
`(1 - 1 / 2 ^ k) * |s|` of the indices. -/
private lemma exists_assignment_of_subclauses {n k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Lit n))
    (hF : ∀ i ∈ s, ∃ c ⊆ F i, c.card = k ∧
      Set.InjOn (fun l : Lit n => l.1) (c : Set (Lit n))) :
    ∃ x : Fin n → Bool, (1 - 1 / 2 ^ k : ℝ) * s.card ≤
      ((s.filter (fun i => clauseSat x (F i))).card : ℝ) := by
  have hsum : ∑ _x : Fin n → Bool, (1 - 1 / 2 ^ k : ℝ) * s.card ≤
      ∑ x : Fin n → Bool, ((s.filter (fun i => clauseSat x (F i))).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    calc ∑ _x : Fin n → Bool, (1 - 1 / 2 ^ k : ℝ) * s.card
        = ∑ _i ∈ s, (1 - 1 / 2 ^ k : ℝ) * 2 ^ n := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        obtain ⟨c, hc, rfl, hInj⟩ := hF i hi
        rw [← Nat.cast_sum, ← Finset.card_filter]
        refine (sat_card_ge hInj).trans ?_
        gcongr with x
        exact fun ⟨l, hl, hx⟩ => ⟨l, hc hl, hx⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩

/-- MAX-E3SAT, counting clause occurrences: for a family `F` of clauses
indexed by `s`, each with three literals on three distinct variables, some
assignment satisfies the clauses at no fewer than `7 / 8` of the indices. A
uniformly random assignment satisfies each such clause with probability
`7 / 8`; a clause occurring at several indices counts once per index. -/
theorem max_e3sat_seven_eighths {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Lit n))
    (hF : ∀ i ∈ s, (F i).card = 3 ∧
      Set.InjOn (fun l : Lit n => l.1) (F i)) :
    ∃ x : Fin n → Bool,
      (7 / 8 : ℝ) * s.card ≤
        ((s.filter (fun i => clauseSat x (F i))).card : ℝ) := by
  obtain ⟨x, hx⟩ := exists_assignment_of_subclauses s F fun i hi =>
    ⟨F i, Finset.Subset.refl _, hF i hi⟩
  exact ⟨x, by norm_num at hx ⊢; exact hx⟩

/-- MAX-SAT, counting clause occurrences: for a family `F` of nonempty
clauses indexed by `s`, some assignment satisfies the clauses at no fewer than
half of the indices. A clause occurring at several indices counts once per
index. -/
theorem max_sat_half {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Lit n)) (hF : ∀ i ∈ s, (F i).Nonempty) :
    ∃ x : Fin n → Bool,
      (1 / 2 : ℝ) * s.card ≤
        ((s.filter (fun i => clauseSat x (F i))).card : ℝ) := by
  obtain ⟨x, hx⟩ := exists_assignment_of_subclauses (k := 1) s F fun i hi => by
    obtain ⟨l, hl⟩ := hF i hi
    exact ⟨{l}, Finset.singleton_subset_iff.mpr hl, Finset.card_singleton l, by simp⟩
  exact ⟨x, by norm_num at hx ⊢; exact hx⟩

/-- MAX-E3SAT for a duplicate-free formula, given as a finset `F` of clauses,
each with three literals on three distinct variables: some assignment
satisfies at least `7 / 8 * |F|` of them. Repeated clauses cannot be
expressed here; see `max_e3sat_seven_eighths`. -/
theorem max_e3sat_seven_eighths_finset {n : ℕ} (F : Finset (Finset (Lit n)))
    (hF : ∀ c ∈ F, c.card = 3 ∧
      Set.InjOn (fun l : Lit n => l.1) c) :
    ∃ x : Fin n → Bool,
      (7 / 8 : ℝ) * F.card ≤
        ((F.filter (fun c => clauseSat x c)).card : ℝ) :=
  max_e3sat_seven_eighths F id hF

/-- MAX-SAT for a duplicate-free formula, given as a finset `F` of nonempty
clauses: some assignment satisfies at least half of them. Repeated clauses
cannot be expressed here; see `max_sat_half`. -/
theorem max_sat_half_finset {n : ℕ} (F : Finset (Finset (Lit n)))
    (hF : ∀ c ∈ F, c.Nonempty) :
    ∃ x : Fin n → Bool,
      (1 / 2 : ℝ) * F.card ≤
        ((F.filter (fun c => clauseSat x c)).card : ℝ) :=
  max_sat_half F id hF

/-! ### Canonical CNF formulas -/

/-- The literals over `Fin n` whose `(index, polarity)` pair occurs in a
canonical clause. -/
private def toLitFinset (n : ℕ) (C : CNFClause) : Finset (Lit n) :=
  Finset.univ.filter (fun l : Lit n => ((l.1 : ℕ), l.2) ∈ C)

/-- An assignment of `Fin n`, extended by `false` to all natural indices. -/
private def extendAssign {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

private lemma mem_toLitFinset {n : ℕ} {C : CNFClause} {l : Lit n} :
    l ∈ toLitFinset n C ↔ ((l.1 : ℕ), l.2) ∈ C := by
  simp [toLitFinset]

private lemma clauseSat_toLitFinset_iff {n : ℕ} {C : CNFClause}
    (x : Fin n → Bool) (hC : ∀ l ∈ C, l.1 < n) :
    clauseSat x (toLitFinset n C) ↔ CNFClause.Satisfies (extendAssign x) C := by
  constructor
  · rintro ⟨l, hl, hx⟩
    refine ⟨((l.1 : ℕ), l.2), mem_toLitFinset.mp hl, ?_⟩
    simp [CNFLiteral.Satisfies, extendAssign, hx]
  · rintro ⟨⟨a, b⟩, hab, hsat⟩
    have ha : a < n := hC _ hab
    refine ⟨(⟨a, ha⟩, b), mem_toLitFinset.mpr hab, ?_⟩
    simpa [CNFLiteral.Satisfies, extendAssign, ha] using hsat

private lemma toLitFinset_nonempty {n : ℕ} {C : CNFClause} (hne : C ≠ [])
    (hC : ∀ l ∈ C, l.1 < n) : (toLitFinset n C).Nonempty := by
  obtain ⟨⟨a, b⟩, hab⟩ := List.exists_mem_of_ne_nil C hne
  exact ⟨(⟨a, hC _ hab⟩, b), mem_toLitFinset.mpr hab⟩

private lemma toLitFinset_three {n : ℕ} {C : CNFClause} (hlen : C.length = 3)
    (hnd : (C.map Prod.fst).Nodup) (hC : ∀ l ∈ C, l.1 < n) :
    (toLitFinset n C).card = 3 ∧
      Set.InjOn (fun l : Lit n => l.1) (toLitFinset n C : Set (Lit n)) := by
  have himage : (toLitFinset n C).image (fun l : Lit n => ((l.1 : ℕ), l.2)) =
      C.toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨l, hl, hl'⟩
      rw [← hl']
      exact mem_toLitFinset.mp hl
    · intro hab
      exact ⟨(⟨a, hC _ hab⟩, b), mem_toLitFinset.mpr hab, rfl⟩
  have hinj : Function.Injective (fun l : Lit n => ((l.1 : ℕ), l.2)) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hij, rfl⟩ := h
    rw [Fin.ext hij]
  refine ⟨?_, ?_⟩
  · have hcard := Finset.card_image_of_injective (toLitFinset n C) hinj
    rw [himage, List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hnd),
      hlen] at hcard
    exact hcard.symm
  · intro l hl l' hl' h
    have heq := List.inj_on_of_nodup_map hnd (mem_toLitFinset.mp hl)
      (mem_toLitFinset.mp hl') (congrArg Fin.val h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext h heq.2

private lemma exists_var_bound (φ : CNF) :
    ∃ N : ℕ, ∀ C ∈ φ, ∀ l ∈ C, l.1 < N :=
  ⟨φ.flatten.toFinset.sup Prod.fst + 1, fun _ hC _ hl => Nat.lt_succ_of_le
    (Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr (List.mem_flatten_of_mem hC hl)))⟩

open Classical in
/-- Transfer from `Fin N` to `ℕ`: if every variable index in `φ` is below `N` and some assignment
of `Fin N` satisfies the clauses `toLitFinset N φ[i]` at no fewer than `r` times the number of
positions `i` of `φ`, then some assignment `ℕ → Bool` satisfies the clauses of `φ` at no fewer
than `r` times the number of positions. -/
private lemma exists_satisfies_of_clauseSat {φ : CNF} {N : ℕ} {r : ℝ}
    (hN : ∀ C ∈ φ, ∀ l ∈ C, l.1 < N)
    (h : ∃ x : Fin N → Bool, r * (Finset.univ : Finset (Fin φ.length)).card ≤
      ((Finset.univ.filter
        (fun i : Fin φ.length => clauseSat x (toLitFinset N φ[i]))).card : ℝ)) :
    ∃ v : ℕ → Bool, r * φ.length ≤
      (((Finset.univ : Finset (Fin φ.length)).filter
        (fun i => CNFClause.Satisfies v φ[i])).card : ℝ) := by
  obtain ⟨x, hx⟩ := h
  rw [Finset.card_univ, Fintype.card_fin] at hx
  refine ⟨extendAssign x, hx.trans ?_⟩
  gcongr with i
  exact (clauseSat_toLitFinset_iff x (hN _ (List.getElem_mem _))).mp

open Classical in
/-- MAX-SAT for CNF formulas: for any `φ : CNF` (a list of clauses of literals over variables
in `ℕ`) with clause satisfaction `CNFClause.Satisfies` under assignments `ℕ → Bool`, if every
clause of `φ` is nonempty, some assignment satisfies the clauses at no fewer than half of the
positions of `φ`. A clause repeated in `φ` counts once per position. -/
theorem cnf_max_sat_half (φ : CNF) (hφ : ∀ C ∈ φ, C ≠ []) :
    ∃ v : ℕ → Bool, (1 / 2 : ℝ) * φ.length ≤
      (((Finset.univ : Finset (Fin φ.length)).filter
        (fun i => CNFClause.Satisfies v φ[i])).card : ℝ) := by
  obtain ⟨N, hN⟩ := exists_var_bound φ
  exact exists_satisfies_of_clauseSat hN (max_sat_half _ _ fun i _ =>
    toLitFinset_nonempty (hφ _ (List.getElem_mem _)) (hN _ (List.getElem_mem _)))

open Classical in
/-- MAX-E3SAT for CNF formulas: for any `φ : CNF` (a list of clauses of literals over variables
in `ℕ`) with clause satisfaction `CNFClause.Satisfies` under assignments `ℕ → Bool`, if every
clause of `φ` has three literals on three distinct variables, some assignment satisfies the
clauses at no fewer than `7 / 8` of the positions of `φ`. A clause repeated in `φ` counts once
per position. -/
theorem cnf_max_e3sat_seven_eighths (φ : CNF)
    (hφ : ∀ C ∈ φ, C.length = 3 ∧ (C.map Prod.fst).Nodup) :
    ∃ v : ℕ → Bool, (7 / 8 : ℝ) * φ.length ≤
      (((Finset.univ : Finset (Fin φ.length)).filter
        (fun i => CNFClause.Satisfies v φ[i])).card : ℝ) := by
  obtain ⟨N, hN⟩ := exists_var_bound φ
  exact exists_satisfies_of_clauseSat hN (max_e3sat_seven_eighths _ _ fun i _ =>
    toLitFinset_three (hφ _ (List.getElem_mem _)).1 (hφ _ (List.getElem_mem _)).2
      (hN _ (List.getElem_mem _)))

end Cslib.Algorithms.SAT.MaxSAT
