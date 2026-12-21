/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Powerset
public import CSLibExt.Logics.Propositional.CNF.Semantics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Bounded-width implication (s-implication)

For `1 ≤ s`, a literal on an unset variable is s-implied when at most `s` distinct clauses
force it relative to a partial assignment. Unlike Hertli's definition on satisfiable CNFs,
this formulation admits unsatisfiable witnesses: they imply both polarities, so neither is
an s-implied value. Partial assignments may have infinite support.

The decision procedure checks nonempty sets of at most `s` clauses. A set fails to force the
requested value precisely when one can choose one literal per clause consistently with the
other chosen literals, the partial assignment, and the opposite value at the target variable.
There are at most `∑ j ∈ Finset.range (s + 1), φ.length.choose j` candidate sets and, if all
clauses have length at most `k`, at most `k ^ s` choices per candidate set. These are counts of
candidates, not running-time bounds for an implementation of the partial assignment.

## References

- Timon Hertli, *3-SAT Faster and Simpler - Unique-SAT Bounds for PPSZ Hold in General*,
  52nd IEEE Symposium on Foundations of Computer Science (FOCS), 2011, pp. 277–284,
  Section 2, "The PPSZ Algorithm" (the clause-subset definition of s-implication and
  restriction in PPSZ; see also [the author's version](https://arxiv.org/abs/1103.2165v2)).
  Journal version: SIAM Journal on Computing 43(2), 2014, pp. 718–729.
  Hertli attributes the notion of s-implication to Dominik Scheder's draft lecture notes.
- Ramamohan Paturi, Pavel Pudlák, Michael E. Saks, and Francis Zane,
  *An improved exponential-time algorithm for k-SAT*, Journal of the ACM 52(3), 2005,
  pp. 337–364 (the ResolveSat algorithm, using bounded-width resolution).
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

/-- **Bounded-width implication.** For a CNF `φ`, a partial assignment `τ : ℕ → Option Bool`,
a natural number `s ≥ 1`, and an index `x` with `τ x = none`, `φ.SImplies s τ x b` holds
if some set of at most `s` distinct clauses of `φ` forces `v x = b` for every total
Boolean assignment `v` that agrees with all values set by `τ` and satisfies all those clauses.
Repeated copies of a clause do not count separately. The empty set of clauses cannot force
an unset variable. A set with no satisfying extension of `τ` forces both polarities vacuously.
There is no restriction on clause width or on the support of `τ`.

This is the clause-subset condition in Hertli, *3-SAT Faster and Simpler - Unique-SAT Bounds
for PPSZ Hold in General*, Section 2, stated relative to a partial assignment and without a
satisfiability assumption. -/
def SImplies (φ : CNF) (s : ℕ) (τ : ℕ → Option Bool) (x : ℕ) (b : Bool) : Prop :=
  1 ≤ s ∧ τ x = none ∧ ∃ ψ : Finset CNFClause, ψ ⊆ φ.toFinset ∧ ψ.card ≤ s ∧
    ∀ v : ℕ → Bool, (∀ y a, τ y = some a → v y = a) →
      (∀ c ∈ ψ, c.Satisfies v) → v x = b

/-- **Bounded-width implied value.** For a CNF `φ`, a partial assignment `τ : ℕ → Option Bool`,
a natural number `s`, an index `x`, and a Boolean `b`, `φ.SImpliedValue s τ x b` holds if `φ`
s-implies `x = b` under `τ` (so `s ≥ 1` and `x` is unset) and does not s-imply `x = !b`.
In particular, there is no implied value when both polarities are s-implied, including when
a set of at most `s` clauses has no satisfying extension of `τ`. This convention extends the
use of s-implication on satisfiable formulas in Hertli, *3-SAT Faster and Simpler - Unique-SAT
Bounds for PPSZ Hold in General*, Section 2. -/
def SImpliedValue (φ : CNF) (s : ℕ) (τ : ℕ → Option Bool) (x : ℕ) (b : Bool) : Prop :=
  φ.SImplies s τ x b ∧ ¬φ.SImplies s τ x (!b)

private def clauseCandidates (φ : CNF) (s : ℕ) : Finset (Finset CNFClause) :=
  ((Finset.range (s + 1)).erase 0).biUnion fun j ↦ φ.toFinset.powersetCard j

private theorem mem_clauseCandidates {φ : CNF} {s : ℕ} {ψ : Finset CNFClause} :
    ψ ∈ clauseCandidates φ s ↔ ψ ⊆ φ.toFinset ∧ ψ.card ≤ s ∧ 0 < ψ.card := by
  simp [clauseCandidates, Finset.mem_biUnion, Nat.lt_succ_iff, Nat.pos_iff_ne_zero,
    and_assoc, and_left_comm, and_comm]

open scoped BigOperators in
private theorem card_clauseCandidates_le (φ : CNF) (s : ℕ) :
    (clauseCandidates φ s).card ≤ ∑ j ∈ Finset.range (s + 1), φ.length.choose j := by
  calc
    _ ≤ ∑ j ∈ (Finset.range (s + 1)).erase 0, φ.toFinset.card.choose j := by
      simpa only [clauseCandidates, Finset.card_powersetCard] using
        (Finset.card_biUnion_le (s := (Finset.range (s + 1)).erase 0)
          (t := fun j ↦ φ.toFinset.powersetCard j))
    _ ≤ ∑ j ∈ (Finset.range (s + 1)).erase 0, φ.length.choose j :=
      Finset.sum_le_sum fun j _ ↦ Nat.choose_mono j (List.toFinset_card_le φ)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

open scoped BigOperators in
private theorem card_literal_choices_le {ψ : Finset CNFClause} {s k : ℕ}
    (hne : 0 < ψ.card) (hsize : ψ.card ≤ s) (hwidth : ∀ c ∈ ψ, c.length ≤ k) :
    (ψ.pi fun c ↦ c.toFinset).card ≤ k ^ s := by
  calc
    _ = ∏ c ∈ ψ, c.toFinset.card := Finset.card_pi _ _
    _ ≤ ∏ _c ∈ ψ, k := Finset.prod_le_prod fun c hc ↦
      (List.toFinset_card_le c).trans (hwidth c hc)
    _ = k ^ ψ.card := Finset.prod_const _
    _ ≤ k ^ s := by
      cases k with
      | zero => rw [Nat.zero_pow hne, Nat.zero_pow (hne.trans_le hsize)]
      | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) hsize

private def Compatible (τ : ℕ → Option Bool) (x : ℕ) (a : Bool) (ψ : Finset CNFClause)
    (pick : ∀ c ∈ ψ, ℕ × Bool) : Prop :=
  (∀ c (hc : c ∈ ψ), let l := pick c hc
    (τ l.1).getD l.2 = l.2 ∧ (l.1 = x → l.2 = a)) ∧
  ∀ c (hc : c ∈ ψ) d (hd : d ∈ ψ), (pick c hc).1 = (pick d hd).1 → (pick c hc).2 = (pick d hd).2

private instance (τ : ℕ → Option Bool) (x : ℕ) (a : Bool) (ψ : Finset CNFClause)
    (pick : ∀ c ∈ ψ, ℕ × Bool) : Decidable (Compatible τ x a ψ pick) := by
  unfold Compatible
  infer_instance

private theorem extend_with_value {τ : ℕ → Option Bool} {x : ℕ} {a : Bool} (hx : τ x = none)
    (fallback : ℕ → Bool) {y : ℕ} {b : Bool} (hy : τ y = some b) :
    (if y = x then a else (τ y).getD (fallback y)) = b := by
  have hne : y ≠ x := by
    rintro rfl
    simp [hx] at hy
  simp [hne, hy]

private theorem exists_model_iff {τ : ℕ → Option Bool} {x : ℕ} {a : Bool}
    (hx : τ x = none) (ψ : Finset CNFClause) :
    (∃ v : ℕ → Bool, (∀ y b, τ y = some b → v y = b) ∧ (∀ c ∈ ψ, c.Satisfies v) ∧ v x = a) ↔
      ∃ pick ∈ ψ.pi (fun c ↦ c.toFinset), Compatible τ x a ψ pick := by
  constructor
  · rintro ⟨v, hτ, hsat, hxa⟩
    let pick (c : CNFClause) (hc : c ∈ ψ) : ℕ × Bool := Classical.choose (hsat c hc)
    have hmem (c : CNFClause) (hc : c ∈ ψ) : pick c hc ∈ c :=
      (Classical.choose_spec (hsat c hc)).1
    have hval (c : CNFClause) (hc : c ∈ ψ) : v (pick c hc).1 = (pick c hc).2 :=
      CNFLiteral.satisfies_def.mp (Classical.choose_spec (hsat c hc)).2
    refine ⟨pick, Finset.mem_pi.mpr fun c hc ↦ List.mem_toFinset.mpr (hmem c hc), ?_, ?_⟩
    · intro c hc
      dsimp only
      constructor
      · cases h : τ (pick c hc).1 with
        | none => rfl
        | some b => exact (hτ _ _ h).symm.trans (hval c hc)
      · intro h
        rw [← hval c hc, h, hxa]
    · intro c hc d hd h
      rw [← hval c hc, ← hval d hd, h]
  · rintro ⟨pick, hmem, hagree, hpairs⟩
    let fallback (y : ℕ) : Bool := decide (∃ (c : CNFClause) (hc : c ∈ ψ), pick c hc = (y, true))
    let v (y : ℕ) : Bool := if y = x then a else (τ y).getD (fallback y)
    refine ⟨v, fun _ _ hy ↦ extend_with_value hx fallback hy, ?_, by simp [v]⟩
    intro c hc
    have hlit : pick c hc ∈ c := List.mem_toFinset.mp (Finset.mem_pi.mp hmem c hc)
    refine CNFClause.satisfies_def.mpr ⟨pick c hc, hlit, ?_⟩
    let l := pick c hc
    change v l.1 = l.2
    obtain ⟨hτ, hxa⟩ := hagree c hc
    change (τ l.1).getD l.2 = l.2 at hτ
    by_cases h : l.1 = x
    · simpa only [v, ite_eq_left h] using (hxa h).symm
    · simp only [v, ite_eq_right h]
      cases ht : τ l.1 with
      | some b => simpa only [ht, Option.getD_some] using hτ
      | none =>
          change fallback l.1 = l.2
          cases hb : l.2 with
          | false =>
              apply decide_eq_false
              rintro ⟨d, hd, heq⟩
              have hf := congrArg (fun p : ℕ × Bool ↦ p.1) heq
              have hs : (pick d hd).2 = l.2 := hpairs d hd c hc hf
              have ht := congrArg (fun p : ℕ × Bool ↦ p.2) heq
              exact Bool.noConfusion (ht.symm.trans (hs.trans hb))
          | true => exact decide_eq_true ⟨c, hc, Prod.ext rfl hb⟩

private theorem sImplies_iff_search (φ : CNF) (s : ℕ) (τ : ℕ → Option Bool) (x : ℕ) (b : Bool) :
    φ.SImplies s τ x b ↔ 1 ≤ s ∧ τ x = none ∧ ∃ ψ ∈ clauseCandidates φ s,
      ¬∃ pick ∈ ψ.pi (fun c ↦ c.toFinset), Compatible τ x (!b) ψ pick := by
  constructor
  · rintro ⟨hs, hx, ψ, hsub, hcard, hforce⟩
    have hpos : 0 < ψ.card := by
      by_contra h
      have hempty : ψ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      let v (y : ℕ) : Bool := if y = x then !b else (τ y).getD false
      have hv := hforce v (fun _ _ hy ↦ extend_with_value hx (fun _ ↦ false) hy)
        (by simp [hempty])
      simp [v] at hv
    refine ⟨hs, hx, ψ, mem_clauseCandidates.mpr ⟨hsub, hcard, hpos⟩, ?_⟩
    intro hpick
    obtain ⟨v, hτ, hsat, hv⟩ := (exists_model_iff hx ψ).mpr hpick
    exact (Bool.eq_not_self b).mp ((hforce v hτ hsat).symm.trans hv)
  · rintro ⟨hs, hx, ψ, hψ, hnone⟩
    obtain ⟨hsub, hcard, _⟩ := mem_clauseCandidates.mp hψ
    refine ⟨hs, hx, ψ, hsub, hcard, fun v hτ hsat ↦ ?_⟩
    by_contra h
    exact hnone ((exists_model_iff hx ψ).mp ⟨v, hτ, hsat, Bool.eq_not_of_ne h⟩)

/-- **Deciding bounded-width implication.** Enumerate the nonempty sets of up to `s` clauses
and check for compatible choices of literals at the opposite value. The instance rejects
`s = 0` and assigned targets before searching. -/
@[no_expose] instance (φ : CNF) (s : ℕ) (τ : ℕ → Option Bool) (x : ℕ) (b : Bool) :
    Decidable (φ.SImplies s τ x b) :=
  decidable_of_iff _ (sImplies_iff_search φ s τ x b).symm

/-- **Deciding the bounded-width implied value.** Test implication at `b` and, if successful,
reject it when implication at `!b` also holds. -/
instance (φ : CNF) (s : ℕ) (τ : ℕ → Option Bool) (x : ℕ) (b : Bool) :
    Decidable (φ.SImpliedValue s τ x b) := by
  unfold SImpliedValue
  infer_instance

end Cslib.Logic.LegacyPL.CNF
