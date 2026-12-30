/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.TwoSAT.Basic
public import CSLibExt.Combinatorics.RandomThreeSat
public import MathlibExt.Combinatorics.Coding.BinaryDescendantPairs

/-!
# Models of 2-CNF formulas and closure under majority

Which sets of assignments are the models of a CNF formula with at most two literals per clause?
Take assignments of $n$ variables and their coordinatewise majority $\mathrm{maj}(a, b, c)$, the
value taken by at least two of $a, b, c$ at each variable. If $a$, $b$ and $c$ satisfy a clause with
at most two literals, two of them satisfy the same literal, so their majority does too: the models
of such a formula are closed under majority. Conversely, a set $S$ of assignments closed under
majority is the set of models of the formula of all clauses with at most two literals that every
member of $S$ satisfies, the empty clause included; when $S$ is empty the empty clause leaves no
model. For instance, the models of $x \oplus y \oplus z = 0$ are not closed under majority, so no
such formula has exactly them.

**Setting.** An assignment gives a value to each of the variables $0, \dots, n - 1$ and is extended
by false beyond them, as `extendAssign`; formulas, satisfaction and the formulas with at most two
literals per clause are `CNF`, `CNF.Satisfies` and `IsTwoCNF`, which allows the empty clause. The
majority of three assignments $a$, $b$, $c$ is `BinaryDescendant.majority id a b c`: at each
variable the value taken by at least two of them.

* `satisfies_majority`: the models of a formula with at most two literals per clause are closed
  under majority.
* `exists_twoCNF`: a set of assignments closed under majority is the set of models of a formula over
  the same variables with at most two literals per clause.

## References

* T. J. Schaefer, *The complexity of satisfiability problems*, Proceedings of the Tenth Annual ACM
  Symposium on Theory of Computing (1978).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.TwoSAT.Majority

open Cslib.Logic.LegacyPL Finset
open CSLibExt.Combinatorics.RandomThreeSat (extendAssign)
open BinaryDescendant (majority)

-- The majority of three bits of which two are equal to `v` is `v`.
private theorem maj_eq {x y z v : Bool} (h : (x = v ∧ y = v) ∨ (x = v ∧ z = v) ∨ (y = v ∧ z = v)) :
    ((x && y) || (y && z) || (x && z)) = v := by
  revert h
  cases x <;> cases y <;> cases z <;> cases v <;> decide

-- The extension of a majority is the majority of the extensions.
private theorem extendAssign_majority {n : ℕ} (a b c : Fin n → Bool) (x : ℕ) :
    extendAssign (majority id a b c) x =
      ((extendAssign a x && extendAssign b x) || (extendAssign b x && extendAssign c x) ||
        (extendAssign a x && extendAssign c x)) := by
  unfold extendAssign majority
  split_ifs <;> rfl

/-- **The models of a CNF formula with at most two literals per clause are closed under majority.**
For a formula $\varphi$ whose clauses have at most two literals and assignments $a$, $b$ and $c$ of
the variables $0, \dots, n - 1$, extended by false, that satisfy $\varphi$, their coordinatewise
majority satisfies $\varphi$.

Source: in substance, T. J. Schaefer, *The complexity of satisfiability problems*, Proceedings of
the Tenth Annual ACM Symposium on Theory of Computing (1978). Derived here: this statement. -/
theorem satisfies_majority {n : ℕ} {φ : CNF} (h2 : IsTwoCNF φ) {a b c : Fin n → Bool}
    (ha : CNF.Satisfies (extendAssign a) φ) (hb : CNF.Satisfies (extendAssign b) φ)
    (hc : CNF.Satisfies (extendAssign c) φ) :
    CNF.Satisfies (extendAssign (majority id a b c)) φ := by
  intro C hC
  have hlen := h2 C hC
  have ha' := ha C hC
  have hb' := hb C hC
  have hc' := hc C hC
  simp only [CNFClause.satisfies_def, extendAssign_majority] at ha' hb' hc' ⊢
  rcases C with _ | ⟨l, _ | ⟨m, _ | ⟨_, _⟩⟩⟩
  · simp at ha'
  · simp only [List.mem_singleton, exists_eq_left] at ha' hb' hc' ⊢
    exact maj_eq (Or.inl ⟨ha', hb'⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      at ha' hb' hc' ⊢
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rcases hc' with h3 | h3 <;>
      first
      | exact Or.inl (maj_eq (by tauto))
      | exact Or.inr (maj_eq (by tauto))
  · simp at hlen

-- The literals of the variables `0, …, n - 1`.
private def lits (n : ℕ) : List (ℕ × Bool) :=
  (List.finRange n).flatMap fun k => [(k.val, true), (k.val, false)]

-- The clauses of at most two literals over the variables `0, …, n - 1`, the empty one included.
private def smallClauses (n : ℕ) : List CNFClause :=
  [] :: (lits n).map (fun l => [l]) ++ (lits n).flatMap fun l => (lits n).map fun m => [l, m]

-- Membership in the literals.
private theorem mem_lits {n : ℕ} {l : ℕ × Bool} : l ∈ lits n ↔ l.1 < n := by
  obtain ⟨x, b⟩ := l
  simp only [lits, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact k.isLt
  · intro h
    cases b
    · exact ⟨⟨x, h⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨⟨x, h⟩, Or.inl ⟨rfl, rfl⟩⟩

-- The clause falsified exactly by the assignments that agree with `x` on a list of variables.
private theorem small_clause {n : ℕ} (x : Fin n → Bool) (L : List (Fin n)) (hL : L.length ≤ 2) :
    L.map (fun k => (k.val, !x k)) ∈ smallClauses n ∧
      ∀ a : Fin n → Bool, CNFClause.Satisfies (extendAssign a) (L.map fun k => (k.val, !x k)) ↔
        ∃ k ∈ L, a k ≠ x k := by
  refine ⟨?_, fun a => ?_⟩
  · rcases L with _ | ⟨k, _ | ⟨l, _ | ⟨_, _⟩⟩⟩
    · simp [smallClauses]
    · simp [smallClauses, mem_lits, k.isLt]
    · simp [smallClauses, mem_lits, k.isLt, l.isLt]
    · simp at hL
  · simp only [CNFClause.satisfies_def, List.mem_map]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
      refine ⟨k, hk, fun h' => ?_⟩
      simp only [extendAssign, k.isLt, dite_true, Fin.eta] at h
      rw [h', Bool.eq_not_self] at h
      exact h
    · rintro ⟨k, hk, h⟩
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      simp only [extendAssign, k.isLt, dite_true, Fin.eta]
      cases ha : a k <;> cases hx : x k <;> simp_all

/-- **A set of assignments closed under majority is the set of models of a CNF formula over the same
variables with at most two literals per clause.** For a set $S$ of assignments of the variables
$0, \dots, n - 1$ that contains the majority of every three of its members, some formula $\varphi$
whose clauses have at most two literals, all with variables below $n$, is satisfied by the extension
by false of an assignment $x$ exactly when $x \in S$. The formula is the list of all such clauses
that every member of $S$ satisfies, the empty clause included, so that it has no model when $S$ is
empty.

Source: in substance, T. J. Schaefer, *The complexity of satisfiability problems*, Proceedings of
the Tenth Annual ACM Symposium on Theory of Computing (1978). Derived here: this statement. -/
theorem exists_twoCNF {n : ℕ} (S : Set (Fin n → Bool))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, majority id a b c ∈ S) :
    ∃ φ : CNF, IsTwoCNF φ ∧ (∀ C ∈ φ, ∀ l ∈ C, l.1 < n) ∧
      ∀ x, CNF.Satisfies (extendAssign x) φ ↔ x ∈ S := by
  classical
  refine ⟨(smallClauses n).filter fun C => ∀ a ∈ S, CNFClause.Satisfies (extendAssign a) C,
    fun C hC => ?_, fun C hC l hl => ?_, fun x => ⟨fun hx => ?_, fun hx C hC => ?_⟩⟩
  · obtain ⟨hC, -⟩ := List.mem_filter.1 hC
    simp only [smallClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hC
    rcases hC with (rfl | ⟨l, -, rfl⟩) | ⟨l, -, m, -, rfl⟩ <;> simp
  · obtain ⟨hC, -⟩ := List.mem_filter.1 hC
    simp only [smallClauses, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hC
    rcases hC with (rfl | ⟨l', hl', rfl⟩) | ⟨l', hl', m, hm, rfl⟩
    · simp at hl
    · rw [List.mem_singleton] at hl
      exact hl ▸ mem_lits.1 hl'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact mem_lits.1 hl'
      · exact mem_lits.1 hm
  · -- every set of coordinates has a member of `S` that agrees with `x` on it
    have key : ∀ N (J : Finset (Fin n)), #J = N → ∃ a ∈ S, ∀ k ∈ J, a k = x k := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
      intro J hI
      by_cases hsmall : #J ≤ 2
      · obtain ⟨hmem, hsat⟩ := small_clause x J.toList (by rwa [length_toList])
        have hnot : ¬ CNFClause.Satisfies (extendAssign x) (J.toList.map fun k => (k.val, !x k)) :=
          fun h => by obtain ⟨k, -, hk⟩ := (hsat x).1 h; exact hk rfl
        have hfilt : ¬ ∀ a ∈ S, CNFClause.Satisfies (extendAssign a)
            (J.toList.map fun k => (k.val, !x k)) := fun hall =>
          hnot (hx _ (List.mem_filter.2 ⟨hmem, by simpa using hall⟩))
        simp only [not_forall] at hfilt
        obtain ⟨a, haS, ha⟩ := hfilt
        refine ⟨a, haS, fun k hk => ?_⟩
        by_contra hne
        exact ha ((hsat a).2 ⟨k, mem_toList.2 hk, hne⟩)
      · obtain ⟨i₁, h₁, i₂, h₂, i₃, h₃, h12, h13, h23⟩ := (two_lt_card (s := J)).1 (by omega)
        obtain ⟨a₁, ha₁, e₁⟩ := ih _ (by rw [← hI]; exact card_erase_lt_of_mem h₁) _ rfl
        obtain ⟨a₂, ha₂, e₂⟩ := ih _ (by rw [← hI]; exact card_erase_lt_of_mem h₂) _ rfl
        obtain ⟨a₃, ha₃, e₃⟩ := ih _ (by rw [← hI]; exact card_erase_lt_of_mem h₃) _ rfl
        refine ⟨majority id a₁ a₂ a₃, hS _ ha₁ _ ha₂ _ ha₃, fun k hk => maj_eq ?_⟩
        have f₁ := fun h => e₁ k (mem_erase.2 ⟨h, hk⟩)
        have f₂ := fun h => e₂ k (mem_erase.2 ⟨h, hk⟩)
        have f₃ := fun h => e₃ k (mem_erase.2 ⟨h, hk⟩)
        by_cases k₁ : k = i₁
        · subst k₁
          exact Or.inr (Or.inr ⟨f₂ h12, f₃ h13⟩)
        · by_cases k₂ : k = i₂
          · subst k₂
            exact Or.inr (Or.inl ⟨f₁ k₁, f₃ h23⟩)
          · exact Or.inl ⟨f₁ k₁, f₂ k₂⟩
    obtain ⟨a, haS, ha⟩ := key _ univ rfl
    have : a = x := funext fun k => ha k (mem_univ k)
    exact this ▸ haS
  · exact of_decide_eq_true (List.mem_filter.1 hC).2 x hx

end Cslib.Algorithms.SAT.TwoSAT.Majority
