/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity
public import Mathlib.Data.Nat.Fib.Basic

/-! # Regularity of length-indexed word powers -/

public section

namespace Cslib.Language

open FreeMonoid

variable {α : Type*} {L : Language α}

-- The table is indexed by every possible *final* word image. At each letter the DFA
-- advances all entries; only at acceptance does it look up the actual image.
private theorem isRegular_of_powerTable [Finite (SyntacticMonoid L)]
    (k : ℕ → ℕ) {T : Type*} [Finite T] (table : ℕ → SyntacticMonoid L → T)
    (next : SyntacticMonoid L → T → T) (output : T → SyntacticMonoid L)
    (advance : ∀ n m, next m (table n m) = table (n + 1) m)
    (lookup : ∀ n m, output (table n m) = m ^ k n) :
    _root_.Language.IsRegular {w : List α | ((ofList w) ^ k w.length).toList ∈ L} := by
  let φ := syntacticMorphism L
  let A : DFA α (SyntacticMonoid L × (SyntacticMonoid L → T)) := {
    start := (1, table 0)
    step := fun (m, t) a ↦ (m * φ (of a), fun s ↦ next s (t s))
    accept := {q | output (q.2 q.1) ∈ syntacticAccept L} }
  have run (w : List α) : A.eval w = (φ (ofList w), table w.length) := by
    induction w using List.reverseRecOn with
    | nil => simp [A]
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, ih]
      simp [A, advance]
  apply _root_.Language.isRegular_iff.mpr
  refine ⟨_, Fintype.ofFinite _, A, ?_⟩
  ext w
  rw [DFA.mem_accepts, run]
  change output (table w.length (φ (ofList w))) ∈ syntacticAccept L ↔ _
  rw [lookup, ← map_pow]
  exact syntacticMorphism_mem_accept L _

/-- **Word powers indexed by length.** If $L$ is a regular language over any alphabet, then
$\{w \mid w^{|w|} \in L\}$ is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, “Nondeterministic
Automata”, printed p. 21 (PDF p. 80),
Exercise 12(a), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which asks to prove this for a finite alphabet; the version over any alphabet is proved here. -/
theorem IsRegular.pow_length (hL : L.IsRegular) :
    _root_.Language.IsRegular {w : List α | ((ofList w) ^ w.length).toList ∈ L} := by
  let := finite_syntacticMonoid_of_isRegular hL
  exact isRegular_of_powerTable id (fun n m ↦ m ^ n) (fun m p ↦ p * m) id
    (fun n m ↦ (pow_succ m n).symm) (fun _ _ ↦ rfl)

/-- **Word powers indexed by exponential length.** If $L$ is a regular language over any alphabet,
then $\{w \mid w^{2^{|w|}} \in L\}$ is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, “Nondeterministic
Automata”, printed p. 21 (PDF p. 80),
Exercise 12(b), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which asks to prove this for a finite alphabet; the version over any alphabet is proved here. -/
theorem IsRegular.pow_two_pow_length (hL : L.IsRegular) :
    _root_.Language.IsRegular {w : List α | ((ofList w) ^ (2 ^ w.length)).toList ∈ L} := by
  let := finite_syntacticMonoid_of_isRegular hL
  exact isRegular_of_powerTable (fun n ↦ 2 ^ n) (fun n m ↦ m ^ (2 ^ n : ℕ))
    (fun _ p ↦ p ^ 2) id (fun n m ↦ by rw [pow_succ (2 : ℕ) n, pow_mul]) (fun _ _ ↦ rfl)

/-- **Word powers indexed by Fibonacci numbers.** If $L$ is a regular language over any alphabet,
then $\{w \mid w^{F_{|w|}} \in L\}$ is regular, where $F_0=0$, $F_1=1$, and
$F_{n+2}=F_n+F_{n+1}$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, “Nondeterministic
Automata”, printed p. 21 (PDF p. 80),
Exercise 12(c), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which asks to prove this for a finite alphabet; the version over any alphabet is proved here. -/
theorem IsRegular.pow_fib_length (hL : L.IsRegular) :
    _root_.Language.IsRegular {w : List α | ((ofList w) ^ Nat.fib w.length).toList ∈ L} := by
  let := finite_syntacticMonoid_of_isRegular hL
  exact isRegular_of_powerTable Nat.fib (fun n m ↦ (m ^ Nat.fib n, m ^ Nat.fib (n + 1)))
    (fun _ p ↦ (p.2, p.1 * p.2)) Prod.fst (fun n m ↦ by simp [Nat.fib_add_two, pow_add])
    (fun _ _ ↦ rfl)

end Cslib.Language
