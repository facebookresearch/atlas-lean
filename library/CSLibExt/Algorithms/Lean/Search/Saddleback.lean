/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.FreeM
import Mathlib.Tactic

/-!
# Searching a matrix with sorted rows and columns

In an $m \times n$ matrix whose rows and columns do not decrease, saddleback search decides whether
a value $x$ occurs with at most $m + n - 1$ three-way comparisons of $x$ with an entry, and with
none when the matrix is empty. It starts at the top-right corner, moves left when $x$ is smaller and
down when $x$ is larger. For square matrices this is the least possible: every adaptive program that
answers correctly on all sorted $n \times n$ integer matrices makes at least $2n - 1$ comparisons on
some of them.

* `Compare`, `oracle`: three-way comparisons of a value with the entries of a matrix, and their
  answers.
* `saddleback`: the search, through `go` on the rows $i, \dots, m - 1$ and the columns
  $0, \dots, k - 1$.
* `eval_saddleback`, `countQueries_saddleback`: it answers correctly with at most $m + n - 1$
  comparisons.
* `exists_le_countQueries`: on $n \times n$ matrices every correct adaptive program needs $2n - 1$.

Programs are trees of queries in the free monad of Cslib (`Cslib.FreeM`), run by `FreeM.eval` and
charged by `FreeM.countQueries`.

**Reading.** On the $3 \times 3$ matrix with the rows $1, 2, 3$, then $2, 4, 6$, then $3, 6, 9$,
saddleback search finds $6$ and reports that $5$ does not occur, each time with at most $5$
comparisons, and $5$ is its worst case over the sorted $3 \times 3$ integer matrices (tests).

## References

* D. Gries, *The Science of Programming*, Springer (1981).
* N. Linial and M. Saks, *Searching ordered structures*, Journal of Algorithms 6 (1985), 86–103.
* R. S. Bird, *Improving saddleback search: a lesson in algorithm design*, Mathematics of Program
  Construction, Lecture Notes in Computer Science 4014 (2006), 82–89.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Saddleback

open Cslib

/-- **Three-way comparisons of a value with the entries of an $m \times n$ matrix.** For natural
numbers $m$ and $n$, the query at row $i < m$ and column $j < n$ receives the comparison of a value
$x$ with the entry in row $i$ and column $j$: smaller, equal or larger.

Source: in substance, the comparison model of N. Linial and M. Saks, *Searching ordered structures*,
Journal of Algorithms 6 (1985), 86–103. -/
inductive Compare (m n : ℕ) : Type → Type
  /-- Compare the value with the entry in row $i$ and column $j$. -/
  | cmp (i : Fin m) (j : Fin n) : Compare m n Ordering

/-- **The answers of a matrix.** For natural numbers $m$ and $n$, a matrix $A$ with $m$ rows and $n$
columns over a linear order and a value $x$, the query at row $i$ and column $j$ receives the
comparison of $x$ with $A(i, j)$.

Source: in substance, the comparison model of N. Linial and M. Saks, *Searching ordered structures*,
Journal of Algorithms 6 (1985), 86–103. -/
def oracle {α : Type} [LinearOrder α] {m n : ℕ} (A : Fin m → Fin n → α) (x : α) :
    {ι : Type} → Compare m n ι → ι
  | _, .cmp i j => compare x (A i j)

/-- **Saddleback search on the rows $i, \dots, m - 1$ and the columns $0, \dots, k - 1$.** For
natural numbers $m$, $n$, $i$ and $k$, while a row and a column are left, compare $x$ with the entry
in row $i$ and column $k - 1$: on equality answer yes, when $x$ is smaller go on with the columns
$0, \dots, k - 2$, and when $x$ is larger go on with the rows $i + 1, \dots, m - 1$. When no row or
no column is left, answer no.

Source: in substance, D. Gries, *The Science of Programming*, Springer (1981). -/
def go (m n : ℕ) (i k : ℕ) : FreeM (Compare m n) Bool :=
  if h : i < m ∧ 0 < k ∧ k ≤ n then
    FreeM.lift (Compare.cmp ⟨i, h.1⟩ ⟨k - 1, by omega⟩) >>= fun o =>
      match o with
      | .eq => pure true
      | .lt => go m n i (k - 1)
      | .gt => go m n (i + 1) k
  else pure false
termination_by (m - i) + k

/-- **Saddleback search.** For natural numbers $m$ and $n$, saddleback search on the whole
$m \times n$ matrix: it starts at the entry in row $0$ and column $n - 1$, moves left when $x$ is
smaller and down when $x$ is larger.

Source: in substance, D. Gries, *The Science of Programming*, Springer (1981). -/
def saddleback (m n : ℕ) : FreeM (Compare m n) Bool := go m n 0 n

variable {α : Type} [LinearOrder α]

-- The search on rows `i, …, m - 1` and columns `0, …, k - 1` finds whether `x` occurs there.
private theorem eval_go {m n : ℕ} {A : Fin m → Fin n → α}
    (hrow : ∀ i, Monotone (A i)) (hcol : ∀ j, Monotone fun i => A i j) (x : α) (i k : ℕ)
    (hk : k ≤ n) :
    (go m n i k).eval (oracle A x) =
      decide (∃ (i' : Fin m) (j' : Fin n), i ≤ i' ∧ (j' : ℕ) < k ∧ A i' j' = x) := by
  rw [go]
  split_ifs with h
  · simp only [FreeM.eval_liftBind, oracle]
    set a := A ⟨i, h.1⟩ ⟨k - 1, by omega⟩ with ha
    rcases lt_trichotomy x a with hlt | heq | hgt
    · rw [compare_lt_iff_lt.2 hlt]
      simp only
      rw [eval_go hrow hcol x i (k - 1) (by omega)]
      congr 1
      apply propext
      constructor
      · rintro ⟨i', j', h1, h2, h3⟩; exact ⟨i', j', h1, by omega, h3⟩
      · rintro ⟨i', j', h1, h2, h3⟩
        refine ⟨i', j', h1, ?_, h3⟩
        by_contra hj
        have hj' : (j' : ℕ) = k - 1 := by omega
        have : a ≤ A i' j' := by
          rw [ha, show j' = ⟨k - 1, by omega⟩ from Fin.ext hj']
          exact hcol _ (show (⟨i, h.1⟩ : Fin m) ≤ i' from h1)
        exact absurd (h3 ▸ this) (not_le.2 hlt)
    · rw [compare_eq_iff_eq.2 heq]
      simp only [FreeM.eval_pure]
      exact (decide_eq_true ⟨⟨i, h.1⟩, ⟨k - 1, by omega⟩, le_rfl, by simp; omega, heq.symm⟩).symm
    · rw [compare_gt_iff_gt.2 hgt]
      simp only
      rw [eval_go hrow hcol x (i + 1) k hk]
      congr 1
      apply propext
      constructor
      · rintro ⟨i', j', h1, h2, h3⟩; exact ⟨i', j', by omega, h2, h3⟩
      · rintro ⟨i', j', h1, h2, h3⟩
        refine ⟨i', j', ?_, h2, h3⟩
        by_contra hi
        have hi' : (i' : ℕ) = i := by omega
        have : A i' j' ≤ a := by
          rw [ha, show i' = ⟨i, h.1⟩ from Fin.ext hi']
          exact hrow _ (show j' ≤ (⟨k - 1, by omega⟩ : Fin n) from by
            change (j' : ℕ) ≤ k - 1; omega)
        exact absurd (h3 ▸ this) (not_le.2 hgt)
  · simp only [FreeM.eval_pure]
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨i', j', h1, h2, -⟩
    exact h ⟨by omega, by omega, hk⟩
termination_by (m - i) + k
decreasing_by all_goals omega

-- The search on rows `i, …, m - 1` and columns `0, …, k - 1` makes at most
-- `(m - i) + k - 1` comparisons, and none when that part of the matrix is empty.
private theorem countQueries_go {m n : ℕ} (A : Fin m → Fin n → α) (x : α) (i k : ℕ) :
    (go m n i k).countQueries (oracle A x) ≤ if i < m ∧ 0 < k then (m - i) + k - 1 else 0 := by
  rw [go]
  split_ifs with h h'
  · simp only [FreeM.countQueries_liftBind, oracle]
    rcases lt_trichotomy x (A ⟨i, h.1⟩ ⟨k - 1, by omega⟩) with hlt | heq | hgt
    · rw [compare_lt_iff_lt.2 hlt]
      have := countQueries_go A x i (k - 1)
      simp only
      split_ifs at this <;> omega
    · rw [compare_eq_iff_eq.2 heq]
      simp only [FreeM.countQueries_pure]
      omega
    · rw [compare_gt_iff_gt.2 hgt]
      have := countQueries_go A x (i + 1) k
      simp only
      split_ifs at this <;> omega
  · exact absurd ⟨h.1, h.2.1⟩ h'
  · simp
  · simp
termination_by (m - i) + k
decreasing_by all_goals omega

/-- **Saddleback search decides whether a value occurs in a matrix with sorted rows and columns.**
For natural numbers $m$ and $n$, every matrix $A$ with $m$ rows and $n$ columns over a linear order
whose rows and columns do not decrease, and every value $x$, saddleback search answers yes exactly
when some entry of $A$ equals $x$.

Source: in substance, D. Gries, *The Science of Programming*, Springer (1981). -/
theorem eval_saddleback {m n : ℕ} {A : Fin m → Fin n → α}
    (hrow : ∀ i, Monotone (A i)) (hcol : ∀ j, Monotone fun i => A i j) (x : α) :
    (saddleback m n).eval (oracle A x) = decide (∃ i j, A i j = x) := by
  rw [saddleback, eval_go hrow hcol x 0 n le_rfl]
  simp

/-- **Saddleback search makes at most $m + n - 1$ comparisons, and none on an empty matrix.** For
natural numbers $m$ and $n$, every matrix $A$ with $m$ rows and $n$ columns over a linear order and
every value $x$, saddleback search makes at most $m + n - 1$ three-way comparisons of $x$ with an
entry, and none when $m = 0$ or $n = 0$.

Source: in substance, D. Gries, *The Science of Programming*, Springer (1981). -/
theorem countQueries_saddleback {m n : ℕ} (A : Fin m → Fin n → α) (x : α) :
    (saddleback m n).countQueries (oracle A x) ≤ m + n - 1 ∧
      (m = 0 ∨ n = 0 → (saddleback m n).countQueries (oracle A x) = 0) := by
  have h := countQueries_go A x 0 n
  rw [← saddleback] at h
  constructor
  · split_ifs at h <;> omega
  · intro hmn
    have h0 : ¬ (0 < m ∧ 0 < n) := by omega
    simp only [h0, ↓reduceIte] at h
    omega

-- The entries compared, in order, along the run of a program against a matrix and a value.
private def queries {m n : ℕ} {β : Type} (A : Fin m → Fin n → α) (x : α) :
    FreeM (Compare m n) β → List (Fin m × Fin n)
  | .pure _ => []
  | .liftBind (.cmp i j) cont => (i, j) :: queries A x (cont (compare x (A i j)))

-- The list of compared entries has one entry per comparison.
private theorem length_queries {m n : ℕ} {β : Type} (A : Fin m → Fin n → α) (x : α)
    (p : FreeM (Compare m n) β) : (queries A x p).length = p.countQueries (oracle A x) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmp i j =>
      change ((i, j) :: queries A x (cont (compare x (A i j)))).length =
        1 + (cont (compare x (A i j))).countQueries (oracle A x)
      rw [List.length_cons, ih]
      omega

-- Two matrices whose comparisons with `x` agree along the run against the first give the
-- same output.
private theorem eval_eq_of_agree {m n : ℕ} {β : Type} (p : FreeM (Compare m n) β)
    {A B : Fin m → Fin n → α} (x : α)
    (h : ∀ e ∈ queries A x p, compare x (A e.1 e.2) = compare x (B e.1 e.2)) :
    p.eval (oracle B x) = p.eval (oracle A x) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | cmp i j =>
      change ∀ e ∈ (i, j) :: queries A x (cont (compare x (A i j))), _ at h
      have hij := h (i, j) List.mem_cons_self
      change (cont (compare x (B i j))).eval (oracle B x) =
        (cont (compare x (A i j))).eval (oracle A x)
      rw [← hij]
      exact ih _ fun e he => h e (List.mem_cons_of_mem _ he)

-- The adversary's matrix: the value `-2`, `-1`, `1` or `2` by the band of `i + j`, and `0` at
-- the entry `e` when it is given.
private def band (n : ℕ) (e : Option (Fin n × Fin n)) (i j : Fin n) : ℤ :=
  if e = some (i, j) then 0
  else if (i : ℕ) + j + 2 ≤ n then -2 else if (i : ℕ) + j + 1 = n then -1
  else if (i : ℕ) + j = n then 1 else 2

-- The adversary's matrices are sorted when the entry set to `0` lies in the two middle bands.
private theorem band_sorted {n : ℕ} {e : Option (Fin n × Fin n)}
    (he : ∀ a b, e = some (a, b) → (a : ℕ) + b + 1 = n ∨ (a : ℕ) + b = n) :
    (∀ i, Monotone (band n e i)) ∧ ∀ j, Monotone fun i => band n e i j := by
  rcases e with _ | ⟨a, b⟩
  · constructor
    · intro i j₁ j₂ hj
      have hj' : (j₁ : ℕ) ≤ j₂ := hj
      simp only [band, reduceCtorEq, ↓reduceIte]
      split_ifs <;> omega
    · intro j i₁ i₂ hi
      have hi' : (i₁ : ℕ) ≤ i₂ := hi
      simp only [band, reduceCtorEq, ↓reduceIte]
      split_ifs <;> omega
  · have hab := he a b rfl
    constructor
    · intro i j₁ j₂ hj
      have hj' : (j₁ : ℕ) ≤ j₂ := hj
      simp only [band, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> omega
    · intro j i₁ i₂ hi
      have hi' : (i₁ : ℕ) ≤ i₂ := hi
      simp only [band, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> omega

/-- **Every adaptive program that answers correctly on all sorted $n \times n$ integer matrices
makes at least $2n - 1$ comparisons on some of them.** For every natural number $n$ and every
program of three-way comparisons of a value with the entries, adaptive in that the next comparison
may depend on the earlier results, that answers whether the value occurs correctly on all
$n \times n$ integer matrices whose rows and columns do not decrease, some sorted matrix and some
value make it compare at least $2n - 1$ times.

Source: in substance, N. Linial and M. Saks, *Searching ordered structures*, Journal of Algorithms 6
(1985), 86–103. -/
theorem exists_le_countQueries {n : ℕ} (p : FreeM (Compare n n) Bool)
    (hp : ∀ A : Fin n → Fin n → ℤ, (∀ i, Monotone (A i)) → (∀ j, Monotone fun i => A i j) →
      ∀ x, p.eval (oracle A x) = decide (∃ i j, A i j = x)) :
    ∃ A : Fin n → Fin n → ℤ, (∀ i, Monotone (A i)) ∧ (∀ j, Monotone fun i => A i j) ∧
      ∃ x, 2 * n - 1 ≤ p.countQueries (oracle A x) := by
  have h0 := band_sorted (n := n) (e := none) (by simp)
  refine ⟨band n none, h0.1, h0.2, 0, ?_⟩
  -- every entry of the two middle bands is compared on the run against `band n none`
  have hmem : ∀ a b : Fin n, ((a : ℕ) + b + 1 = n ∨ (a : ℕ) + b = n) →
      (a, b) ∈ queries (band n none) 0 p := by
    intro a b hab
    by_contra hnot
    have he := band_sorted (n := n) (e := some (a, b)) (by
      intro a' b' h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hab)
    have hagree := eval_eq_of_agree p (A := band n none) (B := band n (some (a, b))) 0
      (fun e' he' => by
        have hne : (a, b) ≠ e' := fun h => hnot (h ▸ he')
        simp [band, hne])
    rw [hp _ he.1 he.2, hp _ h0.1 h0.2] at hagree
    have h1 : ∃ i j, band n (some (a, b)) i j = 0 := ⟨a, b, by simp [band]⟩
    have h2 : ¬ ∃ i j, band n none i j = 0 := by
      rintro ⟨i, j, hij⟩
      simp only [band, reduceCtorEq, ↓reduceIte] at hij
      split_ifs at hij <;> omega
    simp [h1, h2] at hagree
  -- an injection of `2n - 1` labels into the two middle bands
  let f : Fin (2 * n - 1) → Fin n × Fin n := fun t =>
    if h : (t : ℕ) < n then (⟨t, h⟩, ⟨n - 1 - t, by omega⟩)
    else (⟨t - n + 1, by omega⟩, ⟨2 * n - 1 - t, by omega⟩)
  have hf : Set.InjOn f (Finset.univ : Finset (Fin (2 * n - 1))) := by
    intro t _ t' _ htt
    simp only [f] at htt
    apply Fin.ext
    split_ifs at htt with h h' h' <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at htt <;> omega
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (2 * n - 1)))
      (queries (band n none) 0 p).toFinset := by
    intro t _
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, f]
    split_ifs with h
    · exact hmem _ _ (by simp only; omega)
    · exact hmem _ _ (by simp only; omega)
  have := Finset.card_le_card_of_injOn f hmaps hf
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans ((List.toFinset_card_le _).trans (length_queries _ _ p).le)

end Cslib.Algorithms.Lean.Saddleback
