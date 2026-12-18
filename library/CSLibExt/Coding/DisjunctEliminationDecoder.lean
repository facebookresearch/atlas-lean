/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Decoding disjunct tests by negative-row elimination

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Lemma 22.3.5 and Algorithm 22.3.2, pp. 419–420.
-/

public section

namespace Cslib.CodingTheory.DisjunctElimination

open Finset

private def sweep {I : Type*} (f : I → Bool) : List I → Bool × ℕ
  | [] => (false, 0)
  | i :: is => let r := sweep f is; (f i || r.1, r.2 + 1)

private lemma sweep_spec {I : Type*} (f : I → Bool) (l : List I) :
    ((sweep f l).1 = true ↔ ∃ i ∈ l, f i = true) ∧ (sweep f l).2 = l.length := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih => simp [sweep, ih.1, ih.2]

variable {t N : ℕ}

private def scans (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) :=
  Vector.ofFn fun j ↦ sweep (fun i ↦ M i j && !y i) (List.finRange t)

private def keep (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) (j : Fin N) : Bool :=
  !(scans M y)[j].1

private def rerun (M : Matrix (Fin t) (Fin N) Bool) (K : Vector (Bool × ℕ) N) :=
  Vector.ofFn fun i ↦ sweep (fun j ↦ M i j && !(K[j].1)) (List.finRange N)

/-- **Elimination with a consistency check.** Given a Boolean $t$-by-$N$ test table and $t$
observed bits, remove every item used by a negative test. Store the surviving flags before
checking the predicted outcomes: a row is positive exactly when it contains a surviving
item. Return the surviving set if these predictions match all observations, and no set
otherwise. The second output counts matrix entries inspected by the two complete scans.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3.1, Lemma 22.3.5 and Algorithm 22.3.2, pp. 419–420, give
negative-test elimination and final consistency checking with $O(tN)$ time on disjunct
matrices. Two full scans and the accompanying exact probe counter belong to this
implementation. -/
def decode (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) : Option (Finset (Fin N)) × ℕ :=
  let K := scans M y
  let R := rerun M K
  (if ∀ i, R[i].1 = y i then some (univ.filter fun j ↦ !(K[j].1)) else none,
    (∑ j : Fin N, K[j].2) + ∑ i : Fin t, R[i].2)

private lemma keep_iff (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) (j : Fin N) :
    keep M y j = true ↔ ∀ i, M i j = true → y i = true := by
  have hv : (scans M y)[j] = sweep (fun i ↦ M i j && !y i) (List.finRange t) := by simp [scans]
  rw [keep, hv, Bool.not_eq_true', ← Bool.not_eq_true, (sweep_spec ..).1]
  simp

private lemma predicted (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) (i : Fin t) :
    (rerun M (scans M y))[i].1 = true ↔ ∃ j, M i j = true ∧ keep M y j = true := by
  simp [rerun, keep, (sweep_spec ..).1]

private abbrev explains (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool)
    (S : Finset (Fin N)) := ∀ i, y i = true ↔ ∃ j ∈ S, M i j = true

private lemma contained (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool)
    (S : Finset (Fin N)) (h : explains M y S) (j : Fin N) (hj : j ∈ S) : keep M y j = true :=
  (keep_iff ..).2 fun i hit ↦ (h i).2 ⟨j, hj, hit⟩

private lemma agrees (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool)
    (S : Finset (Fin N)) (h : explains M y S) : ∀ i, (rerun M (scans M y))[i].1 = y i := by
  intro i; apply Bool.eq_iff_iff.mpr; rw [predicted]
  constructor
  · rintro ⟨j, hit, hj⟩; exact (keep_iff ..).1 hj i hit
  · intro hi; obtain ⟨j,hj,hit⟩ := (h i).1 hi
    exact ⟨j, hit, contained M y S h j hj⟩

/-- **Failure detects an inconsistent observation.** For any Boolean test table and any vector
of observed outcomes, elimination followed by the consistency check fails exactly when no set
of items could produce those outcomes. A set produces a positive outcome in a row precisely
when some member lies in that row. No sparsity or separation property is required.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Algorithm 22.3.2, p. 420, for its check of the surviving
items. The failure characterization here applies to arbitrary tables. -/
theorem decode_none_iff (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) :
    (decode M y).1 = none ↔ ¬∃ S : Finset (Fin N), ∀ i, y i = true ↔ ∃ j ∈ S, M i j = true := by
  classical
  simp only [decode]; split_ifs with h
  · simp only [false_iff, not_not]
    refine ⟨univ.filter (fun j ↦ keep M y j), ?_⟩
    intro i; rw [← h i, predicted]; simp [and_comm]
  · simp only [true_iff]; rintro ⟨S, hS⟩; exact h (agrees M y S hS)

/-- **Largest compatible set.** For any Boolean matrix and observed test bits, suppose a set
$S$ produces the observation: a row is positive exactly if it contains an item of $S$. The
decoder returns a set producing those same bits, and that returned set contains every set
that produces them. This conclusion does not require that the underlying set be sparse.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Algorithm 22.3.2, p. 420, for the elimination rule;
maximality on consistent inputs is established here. -/
theorem decode_greatest (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool)
    (S : Finset (Fin N)) (hy : ∀ i, y i = true ↔ ∃ j ∈ S, M i j = true) :
    ∃ K : Finset (Fin N), (decode M y).1 = some K ∧
      (∀ i, y i = true ↔ ∃ j ∈ K, M i j = true) ∧
      ∀ T : Finset (Fin N), (∀ i, y i = true ↔ ∃ j ∈ T, M i j = true) → T ⊆ K := by
  have h := agrees M y S hy
  refine ⟨univ.filter (fun j ↦ keep M y j), ?_, ?_, ?_⟩
  · simp only [decode, ite_eq_left h, keep, Option.some.injEq]
    ext j; simp
  · intro i; rw [← h i, predicted]; simp [and_comm]
  · intro T hT j hj; exact mem_filter.mpr ⟨mem_univ _, contained M y T hT j hj⟩

/-- **Recovery of a sparse selection.** For a Boolean table with $t$ rows and $N$ columns,
suppose that for any set of at most $d$ items, each outside item occurs in a row missing
that entire set. If $S$ has at most $d$ members and each observed positive row contains a
member of $S$ while every row containing a member is positive, elimination returns exactly
$S$. The guarantee includes the empty selection.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Lemma 22.3.5 and Algorithm 22.3.2, pp. 419–420. -/
theorem decode_disjunct (M : Matrix (Fin t) (Fin N) Bool) {d : ℕ}
    (hM : ∀ A : Finset (Fin N), A.card ≤ d → ∀ j ∉ A,
      ∃ i, M i j = true ∧ ∀ a ∈ A, M i a = false)
    (S : Finset (Fin N)) (hS : S.card ≤ d) (y : Fin t → Bool)
    (hy : ∀ i, y i = true ↔ ∃ j ∈ S, M i j = true) : (decode M y).1 = some S := by
  have h := agrees M y S hy
  simp only [decode, ite_eq_left h, Option.some.injEq]
  ext j; change j ∈ univ.filter (fun j ↦ keep M y j) ↔ _
  rw [mem_filter]; simp only [mem_univ, true_and]
  refine ⟨fun hk ↦ ?_, contained M y S hy j⟩
  by_contra hj
  obtain ⟨i, hit, no⟩ := hM S hS j hj
  obtain ⟨a,ha,yes⟩ := (hy i).1 ((keep_iff ..).1 hk i hit)
  rw [no a ha] at yes; contradiction

/-- **Matrix-probe count.** For every Boolean matrix of $t$ tests on $N$ items and every
observation vector, the two scans together inspect exactly $2tN$ entries. This counts table
probes, not allocation or the cost of representing the returned set.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Lemma 22.3.5, pp. 419–420, for the asymptotic time bound
on the dense table. -/
theorem decode_probes (M : Matrix (Fin t) (Fin N) Bool) (y : Fin t → Bool) :
    (decode M y).2 = 2 * t * N := by
  simp [decode, scans, rerun, (sweep_spec ..).2]; ring

end Cslib.CodingTheory.DisjunctElimination
