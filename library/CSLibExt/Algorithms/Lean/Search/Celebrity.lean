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
# Finding the celebrity with questions of who knows whom

Among $n$ people, everyone else knows a celebrity, who knows nobody else. The elimination search
asks whether the current candidate knows the next person and discards one of the two with each
answer, then checks the last candidate against everyone else. It finds the celebrity, or reports
that there is none, with at most $3(n - 1)$ questions. On every relation with a celebrity, every
program that is right on all relations asks at least $2(n - 1)$ questions: it must ask about every
pair of the celebrity and another person, in both directions.

* `Ask`, `oracle`, `IsCelebrity`: questions of who knows whom, their answers, and celebrities.
* `elim`, `check`, `search`: the elimination search.
* `eval_search`, `countQueries_search`: it is right on every relation, with at most $3(n - 1)$
  questions.
* `le_countQueries`: on every relation with a celebrity, every correct program asks $2(n - 1)$
  questions.

Programs are trees of queries in the free monad of Cslib (`Cslib.FreeM`), run by `FreeM.eval` and
charged by `FreeM.countQueries`.

**Reading.** Among $4$ people of whom person $2$ is the celebrity, the search finds person $2$ with
at most $9$ questions, and every correct program asks at least $6$ (tests).

## References

* U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley (1989), Section 5.5.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Celebrity

open Cslib

/-- **Questions of who knows whom.** For a natural number $n$, the question with two people $a$ and
$b$ among $0, \dots, n - 1$ asks whether $a$ knows $b$ and receives a Boolean.

Source: in substance, the question model of U. Manber, *Introduction to Algorithms: A Creative
Approach*, Addison-Wesley (1989), Section 5.5. -/
inductive Ask (n : ℕ) : Type → Type
  /-- Ask whether $a$ knows $b$. -/
  | knows (a b : Fin n) : Ask n Bool

/-- **The answers of a relation.** For a natural number $n$ and a relation $K$ on the people
$0, \dots, n - 1$, the question whether $a$ knows $b$ receives $K(a, b)$.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
def oracle {n : ℕ} (K : Fin n → Fin n → Bool) : {ι : Type} → Ask n ι → ι
  | _, .knows a b => K a b

/-- **A celebrity.** For a natural number $n$, a relation $K$ on $n$ people and a person $c$:
everyone other than $c$ knows $c$, and $c$ knows nobody other than $c$. Whether $c$ knows $c$ is
ignored.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
def IsCelebrity {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) : Prop :=
  ∀ x, x ≠ c → K x c = true ∧ K c x = false

/-- **Elimination of candidates.** For natural numbers $n$ and $i$ and a candidate $c$, with the
people $i, \dots, n - 1$ left: ask whether $c$ knows $i$; if so, $c$ is not a celebrity and $i$
becomes the candidate, otherwise $i$ is not a celebrity and $c$ stays; then go on with $i + 1$. When
no one is left, return the candidate.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
def elim (n : ℕ) (c : Fin n) (i : ℕ) : FreeM (Ask n) (Fin n) :=
  if h : i < n then
    FreeM.lift (Ask.knows c ⟨i, h⟩) >>= fun b =>
      if b then elim n ⟨i, h⟩ (i + 1) else elim n c (i + 1)
  else pure c
termination_by n - i

/-- **Check of a candidate.** For natural numbers $n$ and $j$ and a candidate $c$: for each person
$x$ among $j, \dots, n - 1$ other than $c$, ask whether $x$ knows $c$ and then whether $c$ knows
$x$, and answer false at the first failure; answer true when every check succeeds.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
def check (n : ℕ) (c : Fin n) (j : ℕ) : FreeM (Ask n) Bool :=
  if h : j < n then
    if (⟨j, h⟩ : Fin n) = c then check n c (j + 1)
    else
      FreeM.lift (Ask.knows ⟨j, h⟩ c) >>= fun b₁ =>
        if b₁ then
          FreeM.lift (Ask.knows c ⟨j, h⟩) >>= fun b₂ =>
            if b₂ then pure false else check n c (j + 1)
        else pure false
  else pure true
termination_by n - j

/-- **The elimination search for a celebrity.** For a natural number $n$, eliminate candidates among
the people $0, \dots, n - 1$ and check the last candidate against everyone else; answer that
candidate if the check succeeds, and none otherwise. It answers none when no one is there, $n = 0$;
for $n = 1$ the only person is a celebrity.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
def search (n : ℕ) : FreeM (Ask n) (Option (Fin n)) :=
  if h : 0 < n then
    elim n ⟨0, h⟩ 1 >>= fun c => check n c 0 >>= fun ok => pure (if ok then some c else none)
  else pure none

-- The elimination keeps the only possible celebrity: if every person of index below `i` other
-- than the candidate is not a celebrity, then no one other than the result is.
private theorem elim_spec {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) (i : ℕ) (hci : c.val < i)
    (h : ∀ x : Fin n, x.val < i → x ≠ c → ¬ IsCelebrity K x) :
    ∀ x, x ≠ (elim n c i).eval (oracle K) → ¬ IsCelebrity K x := by
  rw [elim]
  split_ifs with hi
  · simp only [FreeM.eval_liftBind, oracle]
    by_cases hb' : K c ⟨i, hi⟩ = true
    swap
    · -- `c` does not know `i`, so `i` is not a celebrity
      have hb : K c ⟨i, hi⟩ = false := by simpa using hb'
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine elim_spec K c (i + 1) (by omega) fun x hx hxc => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
      · exact h x hx hxc
      · intro hcel
        have := (hcel c (fun h' => hxc h'.symm)).1
        rw [show x = ⟨i, hi⟩ from Fin.ext hx, hb] at this
        exact Bool.false_ne_true this
    · -- `c` knows `i`, so `c` is not a celebrity
      have hb := hb'
      simp only [hb, ↓reduceIte]
      refine elim_spec K ⟨i, hi⟩ (i + 1) (by simp) fun x hx hxi => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
      · by_cases hxc : x = c
        · intro hcel
          have := (hcel ⟨i, hi⟩ (fun h' => by rw [← h'] at hx; simp at hx)).2
          rw [hxc, hb] at this
          exact absurd this (by simp)
        · exact h x hx hxc
      · exact absurd (Fin.ext hx) hxi
  · simp only [FreeM.eval_pure]
    intro x hx
    exact h x (by omega) hx
termination_by n - i

-- The check accepts exactly when everyone of index at least `j` other than `c` knows `c`, and `c`
-- knows none of them.
private theorem check_spec {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) (j : ℕ) :
    (check n c j).eval (oracle K) = true ↔
      ∀ x : Fin n, j ≤ x.val → x ≠ c → K x c = true ∧ K c x = false := by
  rw [check]
  split_ifs with hj hjc
  · rw [check_spec K c (j + 1)]
    constructor
    · intro h x hx hxc
      refine h x ?_ hxc
      rcases Nat.eq_or_lt_of_le hx with hx | hx
      · exact absurd (by rw [← hjc]; exact Fin.ext hx.symm) hxc
      · exact hx
    · intro h x hx hxc
      exact h x (by omega) hxc
  · simp only [FreeM.eval_liftBind, oracle]
    by_cases hb₁' : K ⟨j, hj⟩ c = true
    swap
    · have hb₁ : K ⟨j, hj⟩ c = false := by simpa using hb₁'
      simp only [hb₁, FreeM.eval_pure, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨⟨j, hj⟩, le_rfl, hjc, fun h => by rw [hb₁] at h; exact Bool.false_ne_true h.1⟩
    · have hb₁ := hb₁'
      simp only [hb₁, ↓reduceIte, FreeM.eval_liftBind, oracle]
      by_cases hb₂' : K c ⟨j, hj⟩ = true
      swap
      · have hb₂ : K c ⟨j, hj⟩ = false := by simpa using hb₂'
        simp only [hb₂, Bool.false_eq_true, ↓reduceIte]
        rw [check_spec K c (j + 1)]
        constructor
        · intro h x hx hxc
          rcases Nat.eq_or_lt_of_le hx with hx | hx
          · rw [show x = ⟨j, hj⟩ from Fin.ext hx.symm]; exact ⟨hb₁, hb₂⟩
          · exact h x hx hxc
        · intro h x hx hxc
          exact h x (by omega) hxc
      · have hb₂ := hb₂'
        simp only [hb₂, ↓reduceIte, FreeM.eval_pure, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨⟨j, hj⟩, le_rfl, hjc, fun h => by rw [hb₂] at h; exact absurd h.2 (by simp)⟩
  · simp only [FreeM.eval_pure, true_iff]
    intro x hx
    omega
termination_by n - j

/-- **The elimination search finds the celebrity, or reports that there is none.** For every natural
number $n$, every relation $K$ on $n$ people and every person $c$, the search answers $c$ exactly
when $c$ is a celebrity of $K$; so it answers none exactly when $K$ has no celebrity.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
theorem eval_search {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) :
    (search n).eval (oracle K) = some c ↔ IsCelebrity K c := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  rw [search, dite_eq_left_of_eq_true (eq_true hn)]
  simp only [FreeM.eval_bind, FreeM.eval_pure]
  set r := (elim n ⟨0, hn⟩ 1).eval (oracle K) with hr
  have hspec := elim_spec K ⟨0, hn⟩ 1 (by simp) fun x hx hx0 =>
    absurd (Fin.ext (by simp at hx ⊢; omega)) hx0
  rw [← hr] at hspec
  have hcheck := check_spec K r 0
  constructor
  · intro h
    split_ifs at h with hok
    · rw [Option.some.injEq] at h
      rw [← h]
      intro x hxr
      exact (hcheck.1 hok) x (Nat.zero_le _) hxr
  · intro hcel
    have hcr : c = r := by
      by_contra hne
      exact hspec c hne hcel
    rw [ite_eq_left (hcheck.2 fun x _ hx => by rw [← hcr]; rw [← hcr] at hx; exact hcel x hx), hcr]

-- The elimination from `i` asks at most `n - i` questions.
private theorem countQueries_elim {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) (i : ℕ) :
    (elim n c i).countQueries (oracle K) ≤ n - i := by
  rw [elim]
  split_ifs with hi
  · simp only [FreeM.countQueries_liftBind, oracle]
    by_cases hb : K c ⟨i, hi⟩ = true
    · simp only [hb, ↓reduceIte]
      have := countQueries_elim K ⟨i, hi⟩ (i + 1); omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have := countQueries_elim K c (i + 1); omega
  · simp
termination_by n - i

-- The check from `j` asks at most two questions for each person of index at least `j` other
-- than `c`.
private theorem countQueries_check {n : ℕ} (K : Fin n → Fin n → Bool) (c : Fin n) (j : ℕ) :
    (check n c j).countQueries (oracle K) + (if j ≤ c.val then 2 else 0) ≤ 2 * (n - j) := by
  have hc := c.isLt
  have ih := fun (h : j < n) => countQueries_check K c (j + 1)
  rw [check]
  by_cases hj : j < n
  · have ih := ih hj
    rw [dite_eq_left hj]
    by_cases hjc : (⟨j, hj⟩ : Fin n) = c
    · have hjc' : j = c.val := by rw [← hjc]
      rw [ite_eq_left hjc, ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))] at ih
      omega
    · have hne : j ≠ c.val := fun h => hjc (Fin.ext h)
      rw [ite_eq_right hjc]
      have hbound : FreeM.countQueries (oracle K) (FreeM.lift (Ask.knows ⟨j, hj⟩ c) >>= fun b₁ =>
          if b₁ = true then FreeM.lift (Ask.knows c ⟨j, hj⟩) >>= fun b₂ =>
            if b₂ = true then pure false else check n c (j + 1)
          else pure false) ≤ 2 + (check n c (j + 1)).countQueries (oracle K) := by
        simp only [FreeM.countQueries_liftBind, oracle]
        by_cases hb₁ : K ⟨j, hj⟩ c = true
        · simp only [hb₁, ↓reduceIte, FreeM.countQueries_liftBind]
          by_cases hb₂ : K c ⟨j, hj⟩ = true
          · simp only [oracle, hb₂, ↓reduceIte, FreeM.countQueries_pure]; omega
          · simp only [oracle, hb₂, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_pure]; omega
      by_cases hjc2 : j ≤ c.val
      · rw [ite_eq_left hjc2]
        rw [ite_eq_left (by omega)] at ih
        omega
      · rw [ite_eq_right hjc2]
        rw [ite_eq_right (by omega)] at ih
        omega
  · rw [dite_eq_right hj, ite_eq_right (by omega)]
    simp
termination_by n - j

/-- **The elimination search asks at most $3(n - 1)$ questions.** For every natural number $n$ and
every relation $K$ on $n$ people, the search asks at most $n - 1$ questions to eliminate candidates
and at most $2(n - 1)$ to check the last one, so at most $3(n - 1)$ in all.

Source: in substance, U. Manber, *Introduction to Algorithms: A Creative Approach*, Addison-Wesley
(1989), Section 5.5. -/
theorem countQueries_search {n : ℕ} (K : Fin n → Fin n → Bool) :
    (search n).countQueries (oracle K) ≤ 3 * (n - 1) := by
  rw [search]
  split_ifs with hn
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have h1 := countQueries_elim K ⟨0, hn⟩ 1
    have h2 := countQueries_check K ((elim n ⟨0, hn⟩ 1).eval (oracle K)) 0
    rw [ite_eq_left (Nat.zero_le _)] at h2
    omega
  · simp

-- The questions asked, in order, along the run of a program against a relation.
private def queries {n : ℕ} {β : Type} (K : Fin n → Fin n → Bool) :
    FreeM (Ask n) β → List (Fin n × Fin n)
  | .pure _ => []
  | .liftBind (.knows a b) cont => (a, b) :: queries K (cont (K a b))

-- The list of questions has one entry per question.
private theorem length_queries {n : ℕ} {β : Type} (K : Fin n → Fin n → Bool)
    (p : FreeM (Ask n) β) : (queries K p).length = p.countQueries (oracle K) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | knows a b =>
      change ((a, b) :: queries K (cont (K a b))).length =
        1 + (cont (K a b)).countQueries (oracle K)
      rw [List.length_cons, ih]
      omega

-- Two relations with the same answers along the run against the first give the same output.
private theorem eval_eq_of_agree {n : ℕ} {β : Type} (p : FreeM (Ask n) β)
    {K K' : Fin n → Fin n → Bool} (h : ∀ e ∈ queries K p, K e.1 e.2 = K' e.1 e.2) :
    p.eval (oracle K') = p.eval (oracle K) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | knows a b =>
      change ∀ e ∈ (a, b) :: queries K (cont (K a b)), _ at h
      have hab := h (a, b) List.mem_cons_self
      change (cont (K' a b)).eval (oracle K') = (cont (K a b)).eval (oracle K)
      rw [← hab]
      exact ih _ fun e he => h e (List.mem_cons_of_mem _ he)

-- Flipping one answer about the celebrity `c` leaves no celebrity.
private theorem not_isCelebrity_flip {n : ℕ} {K : Fin n → Fin n → Bool} {c : Fin n}
    (hc : IsCelebrity K c) {e : Fin n × Fin n} (he : (e.1 = c ∨ e.2 = c) ∧ e.1 ≠ e.2) (y : Fin n) :
    ¬ IsCelebrity (fun a b => if (a, b) = e then !K a b else K a b) y := by
  obtain ⟨e₁, e₂⟩ := e
  simp only at he
  intro hy
  by_cases hyc : y = c
  · subst hyc
    rcases he.1 with h1 | h2
    · -- the flip is at `(c, e₂)`: now `c` knows `e₂`
      subst h1
      have := (hy e₂ (Ne.symm he.2)).2
      simp only [↓reduceIte, (hc e₂ (Ne.symm he.2)).2, Bool.not_false] at this
      exact absurd this (by simp)
    · -- the flip is at `(e₁, c)`: now `e₁` does not know `c`
      subst h2
      have := (hy e₁ he.2).1
      simp only [↓reduceIte, (hc e₁ he.2).1, Bool.not_true] at this
      exact Bool.false_ne_true this
  · by_cases hflip : (c, y) = (e₁, e₂)
    · -- `y` knows `c`, and the pair `(y, c)` is not flipped
      have hne : (y, c) ≠ (e₁, e₂) := by
        rw [← hflip]; simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hyc
      have := (hy c (Ne.symm hyc)).2
      simp only [hne, ↓reduceIte, (hc y hyc).1] at this
      exact absurd this (by simp)
    · -- `c` does not know `y`, and the pair `(c, y)` is not flipped
      have := (hy c (Ne.symm hyc)).1
      simp only [hflip, ↓reduceIte, (hc y hyc).2] at this
      exact Bool.false_ne_true this

/-- **On every relation with a celebrity, every program that is right on all relations asks at least
$2(n - 1)$ questions.** For every natural number $n$ and every program of questions, which chooses
the next question from the earlier answers and answers $c$ exactly when $c$ is a celebrity, on every
relation $K$ with a celebrity it asks at least $2(n - 1)$ questions.

Source: derived here, for the problem of U. Manber, *Introduction to Algorithms: A Creative
Approach*, Addison-Wesley (1989), Section 5.5. -/
theorem le_countQueries {n : ℕ} (p : FreeM (Ask n) (Option (Fin n)))
    (hp : ∀ (K : Fin n → Fin n → Bool) (c : Fin n), p.eval (oracle K) = some c ↔ IsCelebrity K c)
    {K : Fin n → Fin n → Bool} {c : Fin n} (hc : IsCelebrity K c) :
    2 * (n - 1) ≤ p.countQueries (oracle K) := by
  classical
  -- every question about `c` is asked
  have hmem : ∀ e : Fin n × Fin n, (e.1 = c ∨ e.2 = c) → e.1 ≠ e.2 → e ∈ queries K p := by
    intro e he hne
    by_contra hnot
    have hagree := eval_eq_of_agree p
      (K' := fun a b => if (a, b) = e then !K a b else K a b) fun e' he' => by
        have : (e'.1, e'.2) ≠ e := fun h => hnot (h ▸ he')
        simp [this]
    rw [(hp K c).2 hc] at hagree
    exact not_isCelebrity_flip hc ⟨he, hne⟩ c ((hp _ c).1 hagree)
  let f : Fin n × Bool → Fin n × Fin n := fun z => if z.2 then (z.1, c) else (c, z.1)
  have hf : Set.InjOn f ((Finset.univ.erase c) ×ˢ Finset.univ : Finset (Fin n × Bool)) := by
    rintro ⟨x, bx⟩ hx ⟨y, bY⟩ hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ,
      Set.mem_univ, Set.mem_singleton_iff, true_and] at hx hy
    cases bx <;> cases bY <;> simp_all [f]
  have hmaps : Set.MapsTo f ((Finset.univ.erase c) ×ˢ Finset.univ : Finset (Fin n × Bool))
      (queries K p).toFinset := by
    rintro ⟨x, bx⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ,
      Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, f]
    have hx' : x ≠ c := fun h => hx.1 h
    cases bx
    · exact hmem (c, x) (Or.inl rfl) (Ne.symm hx')
    · exact hmem (x, c) (Or.inr rfl) hx'
  have := Finset.card_le_card_of_injOn f hmaps hf
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_bool] at this
  calc 2 * (n - 1) = (n - 1) * 2 := by ring
    _ ≤ (queries K p).toFinset.card := this
    _ ≤ (queries K p).length := List.toFinset_card_le _
    _ = p.countQueries (oracle K) := length_queries K p

end Cslib.Algorithms.Lean.Celebrity
