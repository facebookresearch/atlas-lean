/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Named

/-!
# Arithmetic on tuples of vertices, defined in first-order logic

Over the vertices `Fin n` with a relation symbol `lt` interpreted as the standard order, a list
of `m` vertices is a number below `n ^ m`, written in base `n` with the most significant digit
first (`tval`). This file gives named first-order formulas for the order, for zero, maximum,
successor, comparison and small constants on such numbers, and existential second-order
axioms that pin down addition on `m`-digit numbers and the binary expansions of `1, …, n`.

The formulas over tuples take a *fresh base* `fr`, and their lemmas assume that the argument names
are below `fr` (and distinct where stated). The names they bind to range over vertices are chosen
at or above `fr`, so no argument is captured. Not every binder is at or above `fr`: `tEqL` binds
nothing and takes no base, and the sentences `tt` and `ff` used inside some formulas bind name
`0`, but only around formulas that mention no other name.

## Main declarations

* `tval`: the base-`n` value of a list of vertices.
* `orderAx`: a strict total order.
* `isFirst`, `isLast`, `succV`: the least and the greatest vertex, and the successor.
* `tZero`, `tMax`, `tSucc`, `tLt`, `tEqL`, `tConst`, `tPow`, `tEmb`, `tEmb2`, `tAddConst`.
* `addAx`, `mulAx`: addition and multiplication on `m`-digit numbers.
* `cntAx`: the binary expansions of `1, …, n`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Arith

open NFO

/-- **Base-$n$ value of a list of vertices.** For a list $[a_1, \dots, a_m]$ of vertices of
$\{0, \dots, n - 1\}$, the number $\sum_{i=1}^{m} a_i n^{m - i}$, the most significant digit first.
-/
def tval (n : ℕ) (v : List (Fin n)) : ℕ := v.foldl (fun acc a => acc * n + a.val) 0

theorem foldl_tval {n : ℕ} (v : List (Fin n)) (acc : ℕ) :
    v.foldl (fun acc a => acc * n + a.val) acc = acc * n ^ v.length + tval n v := by
  induction v generalizing acc with
  | nil => simp [tval]
  | cons a v ih =>
    have h1 := ih (acc * n + a.val)
    have h2 := ih (0 * n + a.val)
    simp only [tval, List.foldl_cons, List.length_cons] at h1 h2 ⊢
    rw [h1, h2]
    ring

@[simp] theorem tval_nil {n : ℕ} : tval n [] = 0 := rfl

theorem tval_cons {n : ℕ} (a : Fin n) (v : List (Fin n)) :
    tval n (a :: v) = a.val * n ^ v.length + tval n v := by
  rw [show tval n (a :: v) = v.foldl (fun acc a => acc * n + a.val) (0 * n + a.val) from rfl,
    foldl_tval]
  ring

theorem tval_lt {n m : ℕ} {v : List (Fin n)} (hv : v.length = m) : tval n v < n ^ m := by
  subst hv
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [tval_cons, List.length_cons, pow_succ]
    have h1 : (a.val + 1) * n ^ v.length ≤ n * n ^ v.length := Nat.mul_le_mul_right _ a.isLt
    nlinarith

theorem mul_add_uniq {N a b s t : ℕ} (hs : s < N) (ht : t < N) (h : a * N + s = b * N + t) :
    a = b ∧ s = t := by
  have hN : 0 < N := by omega
  have h1 : (s + a * N) / N = (t + b * N) / N := by rw [add_comm s, add_comm t, h]
  rw [Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hs,
    Nat.div_eq_of_lt ht, zero_add, zero_add] at h1
  subst h1
  exact ⟨rfl, by omega⟩

theorem mul_add_lt_iff {N a b s t : ℕ} (hs : s < N) (ht : t < N) :
    a * N + s < b * N + t ↔ a < b ∨ (a = b ∧ s < t) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * N ≤ a * N := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hst⟩)
    · have : (a + 1) * N ≤ b * N := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

theorem tval_inj {n m : ℕ} {v w : List (Fin n)} (hv : v.length = m) (hw : w.length = m)
    (h : tval n v = tval n w) : v = w := by
  induction v generalizing w m with
  | nil =>
    subst hv
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | cons a v ih =>
    cases w with
    | nil => simp at hv hw; omega
    | cons b w =>
      simp only [List.length_cons] at hv hw
      have hl : w.length = v.length := by omega
      rw [tval_cons, tval_cons, hl] at h
      obtain ⟨h1, h2⟩ := mul_add_uniq (tval_lt rfl) (tval_lt hl) h
      rw [Fin.ext h1, ih rfl hl h2]

theorem tval_append_singleton {n : ℕ} (v : List (Fin n)) (a : Fin n) :
    tval n (v ++ [a]) = tval n v * n + a.val := by
  simp [tval, List.foldl_append]

theorem exists_tval {n m c : ℕ} (hc : c < n ^ m) :
    ∃ v : List (Fin n), v.length = m ∧ tval n v = c := by
  induction m generalizing c with
  | zero => exact ⟨[], rfl, by simp at hc; simp [hc]⟩
  | succ m ih =>
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hc
      · exact h
    have h1 : c / n < n ^ m := by
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_succ]; exact hc
    obtain ⟨v, hv, hval⟩ := ih h1
    refine ⟨v ++ [⟨c % n, Nat.mod_lt _ hn⟩], by simp [hv], ?_⟩
    rw [tval_append_singleton, hval]
    exact Nat.div_add_mod' c n

theorem tval_singleton {n : ℕ} (a : Fin n) : tval n [a] = a.val := by simp [tval]

theorem tval_pair {n : ℕ} (a b : Fin n) : tval n [a, b] = a.val * n + b.val := by simp [tval]

/-- The value of `a :: v` splits into its leading digit and the value of `v`. -/
private theorem tval_cons_eq_iff {n : ℕ} {a : Fin n} {v : List (Fin n)} {d t : ℕ}
    (ht : t < n ^ v.length) :
    tval n (a :: v) = d * n ^ v.length + t ↔ a.val = d ∧ tval n v = t := by
  rw [tval_cons]
  constructor
  · intro h
    exact mul_add_uniq (tval_lt rfl) ht h
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem tval_eq_zero_iff {n : ℕ} (w : List (Fin n)) : tval n w = 0 ↔ ∀ a ∈ w, a.val = 0 := by
  induction w with
  | nil => simp
  | cons a v ih =>
    have hN : n ^ v.length ≠ 0 := pow_ne_zero _ a.pos.ne'
    rw [tval_cons, List.forall_mem_cons, ← ih, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      or_iff_left hN]

theorem tval_add_one_eq_pow_iff {n : ℕ} (w : List (Fin n)) :
    tval n w + 1 = n ^ w.length ↔ ∀ a ∈ w, a.val + 1 = n := by
  induction w with
  | nil => simp
  | cons a v ih =>
    have hNpos : 0 < n ^ v.length := pow_pos a.pos _
    have ht := tval_lt (n := n) (rfl : v.length = v.length)
    rw [tval_cons, List.length_cons, List.forall_mem_cons, ← ih]
    constructor
    · intro h
      rw [pow_succ] at h
      by_cases hs : tval n v + 1 = n ^ v.length
      · refine ⟨Nat.eq_of_mul_eq_mul_left hNpos ?_, hs⟩
        linarith
      · exfalso
        have h' : a.val * n ^ v.length + (tval n v + 1) = n * n ^ v.length + 0 := by linarith
        have := (mul_add_uniq (by omega) hNpos h').2
        omega
    · rintro ⟨h1, h2⟩
      have : n ^ v.length * n = n ^ v.length * (a.val + 1) := by rw [h1]
      rw [pow_succ]
      linarith

theorem tval_cons_lt_iff {n : ℕ} {a b : Fin n} {v w : List (Fin n)} (hl : w.length = v.length) :
    tval n (a :: v) < tval n (b :: w) ↔ a < b ∨ (a = b ∧ tval n v < tval n w) := by
  rw [tval_cons, tval_cons, hl, mul_add_lt_iff (tval_lt rfl) (tval_lt hl), Fin.lt_def, Fin.ext_iff]

theorem tval_cons_eq_succ_iff {n : ℕ} {a b : Fin n} {v w : List (Fin n)}
    (hl : w.length = v.length) :
    tval n (b :: w) = tval n (a :: v) + 1 ↔ (a = b ∧ tval n w = tval n v + 1) ∨
      (b.val = a.val + 1 ∧ tval n v + 1 = n ^ v.length ∧ tval n w = 0) := by
  have hs := tval_lt (n := n) (rfl : v.length = v.length)
  have ht := tval_lt (n := n) hl
  rw [tval_cons, tval_cons, hl, Fin.ext_iff]
  constructor
  · intro h
    by_cases hs1 : tval n v + 1 < n ^ v.length
    · left
      have h' : b.val * n ^ v.length + tval n w = a.val * n ^ v.length + (tval n v + 1) := by
        linarith
      obtain ⟨h1, h2⟩ := mul_add_uniq ht hs1 h'
      exact ⟨h1.symm, h2⟩
    · right
      have hs2 : tval n v + 1 = n ^ v.length := by omega
      have h' : b.val * n ^ v.length + tval n w = (a.val + 1) * n ^ v.length + 0 := by
        rw [← hs2] at h ⊢; linarith
      obtain ⟨h1, h2⟩ := mul_add_uniq ht (by omega) h'
      exact ⟨h1, hs2, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · rw [h1, h2]; ring
    · rw [h1, h3, ← h2]; ring


/-- **Strict total order axioms.** For a relation symbol $<$, the sentence saying that $<$ is
irreflexive, transitive and total on the domain. -/
def orderAx (lt : ℕ) : NFO :=
  and (all 0 (not (rel lt [0, 0])))
    (and (all 0 (all 1 (all 2 (imp (rel lt [0, 1]) (imp (rel lt [1, 2]) (rel lt [0, 2]))))))
      (all 0 (all 1 (imp (not (eq 0 1)) (or (rel lt [0, 1]) (rel lt [1, 0]))))))

@[simp] theorem free_orderAx (lt : ℕ) : (orderAx lt).free = ∅ := by
  simp only [orderAx, all, imp, free]
  decide

theorem eval_orderAx {α : Type*} (S : ℕ → List α → Prop) (lt : ℕ) (ρ : ℕ → α) :
    Eval S (orderAx lt) ρ ↔ (∀ a, ¬ S lt [a, a]) ∧
      (∀ a b c, S lt [a, b] → S lt [b, c] → S lt [a, c]) ∧
      (∀ a b, a ≠ b → S lt [a, b] ∨ S lt [b, a]) := by
  simp [orderAx, Eval]

section Std

variable {n : ℕ} {S : ℕ → List (Fin n) → Prop} {lt : ℕ}

/-- **Least element.** For a relation symbol $<$, a variable $x$ and a variable $z$, the formula
$\forall z\, \lnot (z < x)$; it says that $x$ is the least element when $z$ is a name other than
$x$. -/
def isFirst (lt x fr : ℕ) : NFO := all fr (not (rel lt [fr, x]))
/-- **Greatest element.** For a relation symbol $<$, a variable $x$ and a variable $z$, the formula
$\forall z\, \lnot (x < z)$; it says that $x$ is the greatest element when $z$ is a name other
than $x$. -/
def isLast (lt x fr : ℕ) : NFO := all fr (not (rel lt [x, fr]))
/-- **Successor.** For a relation symbol $<$, variables $x$, $y$ and a variable $z$, the formula
$x < y \land \forall z\, \lnot (x < z \land z < y)$; it says that $y$ is the successor of $x$
when $z$ is a name other than $x$ and $y$. -/
def succV (lt x y fr : ℕ) : NFO :=
  and (rel lt [x, y]) (all fr (not (and (rel lt [x, fr]) (rel lt [fr, y]))))

theorem eval_isFirst (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {x fr : ℕ} (hx : x < fr)
    (ρ : ℕ → Fin n) : Eval S (isFirst lt x fr) ρ ↔ (ρ x).val = 0 := by
  simp only [isFirst, eval_all, Eval, List.map_cons, List.map_nil, Function.update_self,
    Function.update_of_ne hx.ne, hlt]
  constructor
  · intro h
    by_contra h0
    exact h ⟨0, (ρ x).pos⟩ (by rw [Fin.lt_def]; simp; omega)
  · intro h a ha
    rw [Fin.lt_def] at ha
    omega

theorem eval_isLast (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {x fr : ℕ} (hx : x < fr)
    (ρ : ℕ → Fin n) : Eval S (isLast lt x fr) ρ ↔ (ρ x).val + 1 = n := by
  simp only [isLast, eval_all, Eval, List.map_cons, List.map_nil, Function.update_self,
    Function.update_of_ne hx.ne, hlt]
  constructor
  · intro h
    by_contra h0
    have := (ρ x).isLt
    exact h ⟨(ρ x).val + 1, by omega⟩ (by rw [Fin.lt_def]; simp)
  · intro h a ha
    rw [Fin.lt_def] at ha
    have := a.isLt
    omega

theorem eval_succV (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {x y fr : ℕ} (hx : x < fr)
    (hy : y < fr) (ρ : ℕ → Fin n) :
    Eval S (succV lt x y fr) ρ ↔ (ρ y).val = (ρ x).val + 1 := by
  simp only [succV, eval_all, Eval, List.map_cons, List.map_nil, Function.update_self,
    Function.update_of_ne hx.ne, Function.update_of_ne hy.ne, hlt]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Fin.lt_def] at h1
    by_contra h0
    have := (ρ y).isLt
    exact h2 ⟨(ρ x).val + 1, by omega⟩ ⟨by rw [Fin.lt_def]; simp, by rw [Fin.lt_def]; simp; omega⟩
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun a ⟨h1, h2⟩ => ?_⟩
    rw [Fin.lt_def] at h1 h2
    omega

theorem free_isFirst (lt x fr : ℕ) : (isFirst lt x fr).free ⊆ {x} := by
  intro z hz
  simp [isFirst, all, free] at hz ⊢
  omega

theorem free_isLast (lt x fr : ℕ) : (isLast lt x fr).free ⊆ {x} := by
  intro z hz
  simp [isLast, all, free] at hz ⊢
  omega

theorem free_succV (lt x y fr : ℕ) : (succV lt x y fr).free ⊆ {x, y} := by
  intro z hz
  simp [succV, all, free] at hz ⊢
  omega

-- The vertex `x` is the `c`-th vertex in the order (counting from `0`).
def isVal (lt : ℕ) : ℕ → ℕ → ℕ → NFO
  | 0, x, fr => isFirst lt x fr
  | c + 1, x, fr => ex fr (and (isVal lt c fr (fr + 1)) (succV lt fr x (fr + 1)))

theorem eval_isVal (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (c : ℕ) {x fr : ℕ} (hx : x < fr)
    (ρ : ℕ → Fin n) : Eval S (isVal lt c x fr) ρ ↔ (ρ x).val = c := by
  induction c generalizing x fr ρ with
  | zero => exact eval_isFirst hlt hx ρ
  | succ c ih =>
    simp only [isVal, Eval]
    constructor
    · rintro ⟨a, h1, h2⟩
      rw [ih (lt_add_one fr)] at h1
      rw [eval_succV hlt (lt_add_one fr) (by omega)] at h2
      simp only [Function.update_self, Function.update_of_ne hx.ne] at h1 h2
      omega
    · intro h
      refine ⟨⟨c, by have := (ρ x).isLt; omega⟩, ?_, ?_⟩
      · rw [ih (lt_add_one fr)]; simp
      · rw [eval_succV hlt (lt_add_one fr) (by omega)]
        simp [Function.update_of_ne hx.ne, h]

theorem free_isVal (lt c x fr : ℕ) : (isVal lt c x fr).free ⊆ {x} := by
  induction c generalizing x fr with
  | zero => exact free_isFirst lt x fr
  | succ c ih =>
    intro z hz
    simp only [isVal, free, Finset.mem_erase, Finset.mem_union] at hz
    obtain ⟨hne, h | h⟩ := hz
    · have := ih _ _ h; simp at this; omega
    · have := free_succV _ _ _ _ h; simp at this ⊢; omega

/-- **Zero tuple.** For a relation symbol $<$, variables $x_1, \dots, x_m$ and a variable $z$, the
conjunction over $i$ of $\forall z\, \lnot (z < x_i)$. When $z$ is none of the $x_i$, under the
standard order of $\{0, \dots, n - 1\}$ it says that the tuple has value $0$ read in base $n$ with
the most significant digit first. -/
def tZero (lt : ℕ) (xs : List ℕ) (fr : ℕ) : NFO := conj (xs.map fun x => isFirst lt x fr)
/-- **Maximal tuple.** For a relation symbol $<$, variables $x_1, \dots, x_m$ and a variable $z$,
the conjunction over $i$ of $\forall z\, \lnot (x_i < z)$. When $z$ is none of the $x_i$, under
the standard order of $\{0, \dots, n - 1\}$ it says that the tuple has value $n^m - 1$ in base
$n$. -/
def tMax (lt : ℕ) (xs : List ℕ) (fr : ℕ) : NFO := conj (xs.map fun x => isLast lt x fr)

/-- **Successor of tuples.** For a relation symbol $<$, tuples of variables $\bar x$ and $\bar y$ of
the same length and a base $f$ for its bound variables, a first-order formula which, under the
standard order of $\{0, \dots, n - 1\}$ and for distinct variables below $f$, holds exactly when the
base-$n$ value of $\bar y$ (most significant digit first) is the value of $\bar x$ plus one. -/
def tSucc (lt : ℕ) (xs ys : List ℕ) (fr : ℕ) : NFO :=
  match xs, ys with
  | x :: xs, y :: ys => or (and (eq x y) (tSucc lt xs ys fr))
      (and (succV lt x y fr) (and (tMax lt xs fr) (tZero lt ys fr)))
  | _, _ => ff

/-- **Comparison of tuples.** For a relation symbol $<$, tuples of variables $\bar x$ and $\bar y$
of the same length and a base $f$ for its bound variables, a first-order formula which, under the
standard order of $\{0, \dots, n - 1\}$, holds exactly when the base-$n$ value of $\bar x$ (most
significant digit first) is less than the value of $\bar y$. -/
def tLt (lt : ℕ) (xs ys : List ℕ) (fr : ℕ) : NFO :=
  match xs, ys with
  | x :: xs, y :: ys => or (rel lt [x, y]) (and (eq x y) (tLt lt xs ys fr))
  | _, _ => ff

/-- **Equality of tuples.** For tuples of variables $(x_1, \dots, x_m)$ and $(y_1, \dots, y_m)$, the
conjunction of the equations $x_i = y_i$. -/
def tEqL (xs ys : List ℕ) : NFO :=
  match xs, ys with
  | x :: xs, y :: ys => and (eq x y) (tEqL xs ys)
  | [], [] => tt
  | _, _ => ff

/-- **Constant tuple.** For a relation symbol $<$, a natural number $c$, a nonempty tuple of
variables $\bar x$ and a base $f$ for its bound variables, a first-order formula which, under the
standard order of $\{0, \dots, n - 1\}$ with $c < n$ and for distinct variables below $f$, holds
exactly when the base-$n$ value of $\bar x$ (most significant digit first) is $c$. -/
def tConst (lt c : ℕ) (xs : List ℕ) (fr : ℕ) : NFO :=
  match xs with
  | [] => ff
  | [x] => isVal lt c x fr
  | x :: y :: rest => and (isFirst lt x fr) (tConst lt c (y :: rest) fr)

/-- **Power tuple.** For a relation symbol $<$, a natural number $j$, a tuple of variables $\bar x$
of length greater than $j$ and a base $f$ for its bound variables, a first-order formula which,
under the standard order of $\{0, \dots, n - 1\}$ with $n \ge 2$ and for distinct variables below
$f$, holds exactly when the base-$n$ value of $\bar x$ (most significant digit first) is $n^j$. -/
def tPow (lt j : ℕ) (xs : List ℕ) (fr : ℕ) : NFO :=
  match xs with
  | [] => ff
  | x :: xs => if j = xs.length then and (isVal lt 1 x fr) (tZero lt xs fr)
      else and (isFirst lt x fr) (tPow lt j xs fr)

/-- **A vertex as a tuple.** For a relation symbol $<$, a nonempty tuple of variables $\bar x$, a
variable $y$ and a base $f$ for its bound variables, a first-order formula which, under the standard
order of $\{0, \dots, n - 1\}$ and for distinct variables below $f$, holds exactly when the base-$n$
value of $\bar x$ (most significant digit first) is the vertex $y$. -/
def tEmb (lt : ℕ) (xs : List ℕ) (x fr : ℕ) : NFO :=
  match xs with
  | [] => ff
  | [z] => eq z x
  | z :: w :: rest => and (isFirst lt z fr) (tEmb lt (w :: rest) x fr)

/-- **Two vertices as a tuple.** For a relation symbol $<$, a tuple of variables $\bar x$ of length
at least $2$, variables $y$, $z$ and a base $f$ for its bound variables, a first-order formula
which, under the standard order of $\{0, \dots, n - 1\}$ and for distinct variables below $f$, holds
exactly when the base-$n$ value of $\bar x$ (most significant digit first) is $y n + z$. -/
def tEmb2 (lt : ℕ) (xs : List ℕ) (x y fr : ℕ) : NFO :=
  match xs with
  | [z, w] => and (eq z x) (eq w y)
  | z :: w :: u :: rest => and (isFirst lt z fr) (tEmb2 lt (w :: u :: rest) x y fr)
  | _ => ff

/-- **Adding a constant to a tuple.** For a relation symbol $<$, a natural number $c$, tuples of
variables $\bar x$ and $\bar y$ of the same length and a base $f$ for its bound variables, a
first-order formula which, under the standard order of $\{0, \dots, n - 1\}$ and for distinct
variables below $f$, holds exactly when the base-$n$ value of $\bar y$ (most significant digit
first) is the value of $\bar x$ plus $c$. -/
def tAddConst (lt c : ℕ) (xs ys : List ℕ) (fr : ℕ) : NFO :=
  match c with
  | 0 => tEqL xs ys
  | c + 1 => exs (List.range' fr xs.length)
      (and (tAddConst lt c xs (List.range' fr xs.length) (fr + xs.length))
        (tSucc lt (List.range' fr xs.length) ys (fr + xs.length)))

-- Hypotheses on the argument names of a tuple formula: distinct names below the fresh base.
def Names (xs : List ℕ) (fr : ℕ) : Prop := xs.Nodup ∧ ∀ x ∈ xs, x < fr

theorem eval_tZero' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {fr : ℕ}
    (hxs : ∀ x ∈ xs, x < fr) (ρ : ℕ → Fin n) :
    Eval S (tZero lt xs fr) ρ ↔ tval n (xs.map ρ) = 0 := by
  rw [tZero, eval_conj, List.forall_mem_map, tval_eq_zero_iff, List.forall_mem_map]
  exact forall₂_congr fun x hx => eval_isFirst hlt (hxs x hx) ρ

theorem eval_tMax' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {fr : ℕ}
    (hxs : ∀ x ∈ xs, x < fr) (ρ : ℕ → Fin n) :
    Eval S (tMax lt xs fr) ρ ↔ tval n (xs.map ρ) + 1 = n ^ xs.length := by
  rw [tMax, eval_conj, List.forall_mem_map, ← List.length_map (f := ρ), tval_add_one_eq_pow_iff,
    List.forall_mem_map]
  exact forall₂_congr fun x hx => eval_isLast hlt (hxs x hx) ρ

theorem eval_tZero (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {fr : ℕ}
    (hxs : Names xs fr) (ρ : ℕ → Fin n) :
    Eval S (tZero lt xs fr) ρ ↔ tval n (xs.map ρ) = 0 := eval_tZero' hlt hxs.2 ρ

theorem eval_tMax (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {fr : ℕ}
    (hxs : Names xs fr) (ρ : ℕ → Fin n) :
    Eval S (tMax lt xs fr) ρ ↔ tval n (xs.map ρ) + 1 = n ^ xs.length := eval_tMax' hlt hxs.2 ρ

theorem eval_tSucc' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs ys : List ℕ} {fr : ℕ}
    (hxs : ∀ x ∈ xs ++ ys, x < fr) (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tSucc lt xs ys fr) ρ ↔ tval n (ys.map ρ) = tval n (xs.map ρ) + 1 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [tSucc]
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, add_left_inj] at hl
      have hx : x < fr := hxs x (by simp)
      have hy : y < fr := hxs y (by simp)
      have h1 : ∀ z ∈ xs ++ ys, z < fr := fun z hz => hxs z (by simp at hz ⊢; tauto)
      have h2 : ∀ z ∈ xs, z < fr := fun z hz => hxs z (by simp [hz])
      have h3 : ∀ z ∈ ys, z < fr := fun z hz => hxs z (by simp [hz])
      simp only [tSucc, Eval, ih h1 hl, eval_succV hlt hx hy, eval_tMax' hlt h2,
        eval_tZero' hlt h3, List.map_cons]
      rw [tval_cons_eq_succ_iff (by simp [hl]), List.length_map]

theorem eval_tSucc (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs ys : List ℕ} {fr : ℕ}
    (hxs : Names (xs ++ ys) fr) (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tSucc lt xs ys fr) ρ ↔ tval n (ys.map ρ) = tval n (xs.map ρ) + 1 :=
  eval_tSucc' hlt hxs.2 hl ρ

theorem eval_tLt' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs ys : List ℕ} {fr : ℕ}
    (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tLt lt xs ys fr) ρ ↔ tval n (xs.map ρ) < tval n (ys.map ρ) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [tLt]
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [tLt, Eval, ih hl, List.map_cons, List.map_nil, hlt]
      rw [tval_cons_lt_iff (by simp [hl])]

theorem eval_tLt (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs ys : List ℕ} {fr : ℕ}
    (hxs : Names (xs ++ ys) fr) (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tLt lt xs ys fr) ρ ↔ tval n (xs.map ρ) < tval n (ys.map ρ) := by
  have _ := hxs
  exact eval_tLt' hlt hl ρ

theorem eval_tEqL {α : Type*} {S : ℕ → List α → Prop} {xs ys : List ℕ}
    (hl : xs.length = ys.length) (ρ : ℕ → α) :
    Eval S (tEqL xs ys) ρ ↔ xs.map ρ = ys.map ρ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [tEqL]
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [tEqL, Eval, ih hl, List.map_cons, List.cons.injEq]

theorem eval_tConst' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {c : ℕ} (hc : c < n) {fr : ℕ}
    (ρ : ℕ → Fin n) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < fr) → xs ≠ [] →
      (Eval S (tConst lt c xs fr) ρ ↔ tval n (xs.map ρ) = c)
  | [], _, hm => absurd rfl hm
  | [x], hxs, _ => by
    simp only [tConst, List.map_cons, List.map_nil, tval_singleton]
    exact eval_isVal hlt c (hxs x (by simp)) ρ
  | x :: y :: rest, hxs, _ => by
    have ih := eval_tConst' hlt hc ρ (y :: rest) (fun z hz => hxs z (by simp_all)) (by simp)
    simp only [tConst, Eval]
    rw [ih, eval_isFirst hlt (hxs x (by simp)), List.map_cons (a := x)]
    have key := tval_cons_eq_iff (a := ρ x) (d := 0) (t := c)
      (lt_of_lt_of_le hc (Nat.le_self_pow (by simp) n) :
        c < n ^ (List.map ρ (y :: rest)).length)
    rw [zero_mul, zero_add] at key
    exact key.symm

theorem eval_tConst (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {c : ℕ} (hc : c < n)
    {xs : List ℕ} {fr : ℕ} (hxs : Names xs fr) (hm : xs ≠ []) (ρ : ℕ → Fin n) :
    Eval S (tConst lt c xs fr) ρ ↔ tval n (xs.map ρ) = c :=
  eval_tConst' hlt hc ρ xs hxs.2 hm

theorem eval_tPow' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (hn : 2 ≤ n) {j : ℕ}
    {fr : ℕ} (ρ : ℕ → Fin n) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < fr) → j < xs.length →
      (Eval S (tPow lt j xs fr) ρ ↔ tval n (xs.map ρ) = n ^ j)
  | [], _, hj => by simp at hj
  | x :: xs, hxs, hj => by
    have hx : x < fr := hxs x (by simp)
    have h2 : ∀ z ∈ xs, z < fr := fun z hz => hxs z (by simp [hz])
    by_cases hj' : j = xs.length
    · simp only [tPow, hj', ↓reduceIte, Eval]
      rw [eval_isVal hlt 1 hx, eval_tZero' hlt h2, List.map_cons,
        show n ^ xs.length = 1 * n ^ (xs.map ρ).length + 0 by simp,
        tval_cons_eq_iff (pow_pos (by omega) _)]
    · have hj2 : j < xs.length := by simp at hj; omega
      simp only [tPow, hj', ↓reduceIte, Eval]
      rw [eval_isFirst hlt hx, eval_tPow' hlt hn ρ xs h2 hj2, List.map_cons]
      have key := tval_cons_eq_iff (a := ρ x) (v := xs.map ρ) (d := 0) (t := n ^ j)
        (Nat.pow_lt_pow_right (by omega) (by simpa using hj2))
      rw [zero_mul, zero_add] at key
      exact key.symm

theorem eval_tPow (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (hn : 2 ≤ n) {j : ℕ}
    {xs : List ℕ} {fr : ℕ} (hxs : Names xs fr) (hj : j < xs.length) (ρ : ℕ → Fin n) :
    Eval S (tPow lt j xs fr) ρ ↔ tval n (xs.map ρ) = n ^ j :=
  eval_tPow' hlt hn ρ xs hxs.2 hj

theorem eval_tEmb' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {x fr : ℕ} (hx : x < fr)
    (ρ : ℕ → Fin n) :
    ∀ xs : List ℕ, (∀ z ∈ xs, z < fr) → xs ≠ [] →
      (Eval S (tEmb lt xs x fr) ρ ↔ tval n (xs.map ρ) = (ρ x).val)
  | [], _, hm => absurd rfl hm
  | [z], _, _ => by
    simp only [tEmb, Eval, List.map_cons, List.map_nil, tval_singleton, Fin.ext_iff]
  | z :: w :: rest, hxs, _ => by
    have ih := eval_tEmb' hlt hx ρ (w :: rest) (fun z hz => hxs z (by simp_all)) (by simp)
    simp only [tEmb, Eval]
    rw [ih, eval_isFirst hlt (hxs z (by simp)), List.map_cons (a := z)]
    have key := tval_cons_eq_iff (a := ρ z) (d := 0) (t := (ρ x).val)
      (lt_of_lt_of_le (ρ x).isLt (Nat.le_self_pow (by simp) n) :
        (ρ x).val < n ^ (List.map ρ (w :: rest)).length)
    rw [zero_mul, zero_add] at key
    exact key.symm

theorem eval_tEmb (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {x fr : ℕ}
    (hxs : Names xs fr) (hx : x < fr) (hm : xs ≠ []) (ρ : ℕ → Fin n) :
    Eval S (tEmb lt xs x fr) ρ ↔ tval n (xs.map ρ) = (ρ x).val :=
  eval_tEmb' hlt hx ρ xs hxs.2 hm

theorem eval_tEmb2' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {x y fr : ℕ}
    (ρ : ℕ → Fin n) :
    ∀ xs : List ℕ, (∀ z ∈ xs, z < fr) → 2 ≤ xs.length →
      (Eval S (tEmb2 lt xs x y fr) ρ ↔ tval n (xs.map ρ) = (ρ x).val * n + (ρ y).val)
  | [], _, hm => by simp at hm
  | [_], _, hm => by simp at hm
  | [z, w], _, _ => by
    simp only [tEmb2, Eval, List.map_cons, List.map_nil, tval_pair, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      exact mul_add_uniq (ρ w).isLt (ρ y).isLt h
  | z :: w :: u :: rest, hxs, _ => by
    have ih := eval_tEmb2' (x := x) (y := y) hlt ρ (w :: u :: rest)
      (fun z hz => hxs z (by simp_all)) (by simp)
    simp only [tEmb2, Eval]
    rw [ih, eval_isFirst hlt (hxs z (by simp)), List.map_cons (a := z)]
    have hn : 0 < n := (ρ x).pos
    have h1 : ((ρ x).val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (ρ x).isLt
    have h2 : n * n ≤ n ^ (List.map ρ (w :: u :: rest)).length := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hn (by simp)
    have := (ρ y).isLt
    have key := tval_cons_eq_iff (a := ρ z) (d := 0) (t := (ρ x).val * n + (ρ y).val)
      (by nlinarith : (ρ x).val * n + (ρ y).val < n ^ (List.map ρ (w :: u :: rest)).length)
    rw [zero_mul, zero_add] at key
    exact key.symm

theorem eval_tEmb2 (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) {xs : List ℕ} {x y fr : ℕ}
    (hxs : Names xs fr) (hx : x < fr) (hy : y < fr) (hm : 2 ≤ xs.length) (ρ : ℕ → Fin n) :
    Eval S (tEmb2 lt xs x y fr) ρ ↔ tval n (xs.map ρ) = (ρ x).val * n + (ρ y).val := by
  have _ := hx
  have _ := hy
  exact eval_tEmb2' hlt ρ xs hxs.2 hm

theorem map_upds_of_lt {α : Type*} (ρ : ℕ → α) {xs : List ℕ} {fr m : ℕ} (v : List α)
    (hxs : ∀ x ∈ xs, x < fr) : xs.map (upds ρ (List.range' fr m) v) = xs.map ρ :=
  List.map_congr_left fun x hx =>
    upds_of_not_mem _ _ _ (by have := hxs x hx; simp [List.mem_range'_1]; omega)

theorem eval_tAddConst' (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (c : ℕ) {xs ys : List ℕ}
    {fr : ℕ} (hxs : ∀ x ∈ xs ++ ys, x < fr) (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tAddConst lt c xs ys fr) ρ ↔ tval n (ys.map ρ) = tval n (xs.map ρ) + c := by
  induction c generalizing ys fr ρ with
  | zero =>
    simp only [tAddConst, eval_tEqL hl, add_zero]
    constructor
    · intro h; rw [h]
    · intro h; exact (tval_inj (m := xs.length) (by simp [hl]) (by simp) h).symm
  | succ c ih =>
    have hX : ∀ x ∈ xs, x < fr := fun x hx => hxs x (by simp [hx])
    have hY : ∀ x ∈ ys, x < fr := fun x hx => hxs x (by simp [hx])
    have hlz : xs.length = (List.range' fr xs.length).length := by simp
    have h1 : ∀ x ∈ xs ++ List.range' fr xs.length, x < fr + xs.length := by
      intro x hx
      simp only [List.mem_append, List.mem_range'_1] at hx
      rcases hx with hx | hx
      · have := hX x hx; omega
      · omega
    have h2 : ∀ x ∈ List.range' fr xs.length ++ ys, x < fr + xs.length := by
      intro x hx
      simp only [List.mem_append, List.mem_range'_1] at hx
      rcases hx with hx | hx
      · omega
      · have := hY x hx; omega
    have hl2 : (List.range' fr xs.length).length = ys.length := by simp [hl]
    have hYlt := tval_lt (n := n) (v := ys.map ρ) (m := xs.length) (by simp [hl])
    simp only [tAddConst, eval_exs, Eval, List.length_range']
    constructor
    · rintro ⟨v, hv, ha, hs⟩
      rw [ih h1 hlz, map_upds_of_lt _ _ hX, map_upds ρ List.nodup_range' (by simp [hv])] at ha
      rw [eval_tSucc' hlt h2 hl2, map_upds_of_lt _ _ hY,
        map_upds ρ List.nodup_range' (by simp [hv])] at hs
      omega
    · intro h
      obtain ⟨v, hv, hval⟩ := exists_tval (n := n) (m := xs.length)
        (c := tval n (xs.map ρ) + c) (by omega)
      refine ⟨v, hv, ?_, ?_⟩
      · rw [ih h1 hlz, map_upds_of_lt _ _ hX, map_upds ρ List.nodup_range' (by simp [hv]), hval]
      · rw [eval_tSucc' hlt h2 hl2, map_upds_of_lt _ _ hY,
          map_upds ρ List.nodup_range' (by simp [hv]), hval]
        omega

theorem eval_tAddConst (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (c : ℕ) {xs ys : List ℕ}
    {fr : ℕ} (hxs : Names (xs ++ ys) fr) (hl : xs.length = ys.length) (ρ : ℕ → Fin n) :
    Eval S (tAddConst lt c xs ys fr) ρ ↔ tval n (ys.map ρ) = tval n (xs.map ρ) + c :=
  eval_tAddConst' hlt c hxs.2 hl ρ

theorem free_tZero (lt : ℕ) (xs : List ℕ) (fr : ℕ) : (tZero lt xs fr).free ⊆ xs.toFinset := by
  intro z hz
  obtain ⟨φ, hφ, hz⟩ := (free_conj _ z).1 hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hφ
  have := free_isFirst _ _ _ hz
  simp at this
  simp [this, hx]

theorem free_tMax (lt : ℕ) (xs : List ℕ) (fr : ℕ) : (tMax lt xs fr).free ⊆ xs.toFinset := by
  intro z hz
  obtain ⟨φ, hφ, hz⟩ := (free_conj _ z).1 hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hφ
  have := free_isLast _ _ _ hz
  simp at this
  simp [this, hx]

theorem free_tSucc (lt : ℕ) (xs ys : List ℕ) (fr : ℕ) :
    (tSucc lt xs ys fr).free ⊆ (xs ++ ys).toFinset := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [tSucc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tSucc]
    | cons y ys =>
      intro z hz
      simp only [tSucc, free, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      have k1 := @ih ys z
      have k2 := @free_succV lt x y fr z
      have k3 := @free_tMax lt xs fr z
      have k4 := @free_tZero lt ys fr z
      simp at k1 k2 k3 k4 ⊢
      tauto

theorem free_tLt (lt : ℕ) (xs ys : List ℕ) (fr : ℕ) :
    (tLt lt xs ys fr).free ⊆ (xs ++ ys).toFinset := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [tLt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tLt]
    | cons y ys =>
      intro z hz
      simp only [tLt, free, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      have k1 := @ih ys z
      simp at k1 hz ⊢
      tauto

theorem free_tEqL (xs ys : List ℕ) : (tEqL xs ys).free ⊆ (xs ++ ys).toFinset := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [tEqL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tEqL]
    | cons y ys =>
      intro z hz
      simp only [tEqL, free, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      have k1 := @ih ys z
      simp at k1 hz ⊢
      tauto

theorem free_tConst (lt c : ℕ) (xs : List ℕ) (fr : ℕ) : (tConst lt c xs fr).free ⊆ xs.toFinset := by
  match xs with
  | [] => simp [tConst]
  | [x] => simpa [tConst] using free_isVal lt c x fr
  | x :: y :: rest =>
    intro z hz
    simp only [tConst, free, Finset.mem_union] at hz
    have k1 := @free_tConst lt c (y :: rest) fr z
    have k2 := @free_isFirst lt x fr z
    simp at k1 k2 hz ⊢
    tauto

theorem free_tPow (lt j : ℕ) (xs : List ℕ) (fr : ℕ) : (tPow lt j xs fr).free ⊆ xs.toFinset := by
  induction xs with
  | nil => simp [tPow]
  | cons x xs ih =>
    intro z hz
    have k1 := @ih z
    have k2 := @free_isFirst lt x fr z
    have k3 := @free_isVal lt 1 x fr z
    have k4 := @free_tZero lt xs fr z
    unfold tPow at hz
    split_ifs at hz <;> simp only [free, Finset.mem_union] at hz <;> simp at k1 k2 k3 k4 ⊢ <;> tauto

theorem free_tEmb (lt : ℕ) (xs : List ℕ) (x fr : ℕ) :
    (tEmb lt xs x fr).free ⊆ (x :: xs).toFinset := by
  match xs with
  | [] => simp [tEmb]
  | [z] => intro w hw; simp [tEmb, free] at hw ⊢; tauto
  | z :: w :: rest =>
    intro u hu
    simp only [tEmb, free, Finset.mem_union] at hu
    have k1 := @free_tEmb lt (w :: rest) x fr u
    have k2 := @free_isFirst lt z fr u
    simp at k1 k2 hu ⊢
    tauto

theorem free_tEmb2 (lt : ℕ) (xs : List ℕ) (x y fr : ℕ) :
    (tEmb2 lt xs x y fr).free ⊆ (x :: y :: xs).toFinset := by
  match xs with
  | [] => simp [tEmb2]
  | [_] => simp [tEmb2]
  | [z, w] => intro u hu; simp [tEmb2, free] at hu ⊢; tauto
  | z :: w :: v :: rest =>
    intro u hu
    simp only [tEmb2, free, Finset.mem_union] at hu
    have k1 := @free_tEmb2 lt (w :: v :: rest) x y fr u
    have k2 := @free_isFirst lt z fr u
    simp at k1 k2 hu ⊢
    tauto

theorem free_tAddConst (lt c : ℕ) (xs ys : List ℕ) (fr : ℕ) :
    (tAddConst lt c xs ys fr).free ⊆ (xs ++ ys).toFinset := by
  induction c generalizing ys fr with
  | zero => exact free_tEqL xs ys
  | succ c ih =>
    intro z hz
    simp only [tAddConst] at hz
    rw [free_exs] at hz
    obtain ⟨hz, hzs⟩ := hz
    simp only [free, Finset.mem_union] at hz
    have k1 := @ih (List.range' fr xs.length) (fr + xs.length) z
    have k2 := @free_tSucc lt (List.range' fr xs.length) ys (fr + xs.length) z
    simp only [List.mem_toFinset, List.mem_append, List.mem_range'_1] at k1 k2 hzs ⊢
    rcases hz with h | h
    · rcases k1 h with h' | h'
      · exact Or.inl h'
      · exact absurd h' hzs
    · rcases k2 h with h' | h'
      · exact absurd h' hzs
      · exact Or.inr h'

-- The `k`-th block of `m` consecutive variable names, `k * m, …, k * m + m - 1`.
def ablk (k m : ℕ) : List ℕ := List.range' (k * m) m

theorem mem_ablk {k m x : ℕ} : x ∈ ablk k m ↔ k * m ≤ x ∧ x < k * m + m := by
  simp [ablk, List.mem_range'_1]

@[simp] theorem length_ablk (k m : ℕ) : (ablk k m).length = m := by simp [ablk]

theorem nodup_ablk (k m : ℕ) : (ablk k m).Nodup := List.nodup_range'

theorem lt_of_mem_ablk {k K m x : ℕ} (hk : k < K) (hx : x ∈ ablk k m) : x < K * m := by
  rw [mem_ablk] at hx
  have := Nat.mul_le_mul_right m (hk : k + 1 ≤ K)
  nlinarith

theorem map_upds_ablk {α : Type*} (ρ : ℕ → α) (k m : ℕ) {v : List α} (hv : v.length = m) :
    (ablk k m).map (upds ρ (ablk k m) v) = v :=
  map_upds ρ (nodup_ablk k m) (by simp [hv])

theorem map_upds_blk_ne {α : Type*} (ρ : ℕ → α) {k k' m : ℕ} (h : k ≠ k') (v : List α) :
    (ablk k m).map (upds ρ (ablk k' m) v) = (ablk k m).map ρ :=
  List.map_congr_left fun x hx => upds_of_not_mem _ _ _ (by
    intro hx'
    rw [mem_ablk] at hx hx'
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have := Nat.mul_le_mul_right m (h : k + 1 ≤ k'); nlinarith
    · have := Nat.mul_le_mul_right m (h : k' + 1 ≤ k); nlinarith)

theorem eval_exs_ablk {α : Type*} {S : ℕ → List α → Prop} (k m : ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (exs (ablk k m) φ) ρ ↔
      ∃ v : List α, ∃ _ : v.length = m, Eval S φ (upds ρ (ablk k m) v) := by
  simp [eval_exs]

/-- **Axioms for addition on $m$-digit numbers.** For relation symbols $<$ and $+$, with $+$ read on
the concatenation of three $m$-tuples $a, b, c$: the sentence saying that $a + 0 = c$ exactly when
$c = a$, and that, when $b'$ is the successor of $b$, $a + b' = c'$ exactly when $a + b = c$ for
some $c$ whose successor is $c'$. -/
def addAx (lt add m : ℕ) : NFO :=
  and (alls (ablk 0 m) (alls (ablk 1 m) (alls (ablk 2 m)
      (imp (tZero lt (ablk 1 m) (5 * m))
        (iff (rel add (ablk 0 m ++ ablk 1 m ++ ablk 2 m)) (tEqL (ablk 0 m) (ablk 2 m)))))))
    (alls (ablk 0 m) (alls (ablk 1 m) (alls (ablk 3 m) (alls (ablk 4 m)
      (imp (tSucc lt (ablk 1 m) (ablk 3 m) (5 * m))
        (iff (rel add (ablk 0 m ++ ablk 3 m ++ ablk 4 m))
          (exs (ablk 2 m) (and (rel add (ablk 0 m ++ ablk 1 m ++ ablk 2 m))
            (tSucc lt (ablk 2 m) (ablk 4 m) (5 * m))))))))))

theorem ablk_lt_five {k m : ℕ} (hk : k < 5) : ∀ x ∈ ablk k m, x < 5 * m :=
  fun _ hx => lt_of_mem_ablk hk hx

theorem ablk_append_lt_five {k k' m : ℕ} (hk : k < 5) (hk' : k' < 5) :
    ∀ x ∈ ablk k m ++ ablk k' m, x < 5 * m := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact lt_of_mem_ablk hk hx
  · exact lt_of_mem_ablk hk' hx

theorem eval_addAx_iff (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (add m : ℕ) (ρ : ℕ → Fin n) :
    Eval S (addAx lt add m) ρ ↔
      (∀ a : List (Fin n), a.length = m → ∀ b : List (Fin n), b.length = m →
        ∀ c : List (Fin n), c.length = m →
          (tval n b = 0 → (S add (a ++ b ++ c) ↔ a = c))) ∧
      (∀ a : List (Fin n), a.length = m → ∀ b : List (Fin n), b.length = m →
        ∀ b' : List (Fin n), b'.length = m → ∀ c' : List (Fin n), c'.length = m →
          (tval n b' = tval n b + 1 → (S add (a ++ b' ++ c') ↔
            ∃ c : List (Fin n), ∃ _ : c.length = m,
              S add (a ++ b ++ c) ∧ tval n c' = tval n c + 1))) := by
  simp +contextual only [addAx, Eval, eval_alls, eval_imp, eval_iff,
    eval_exs_ablk, length_ablk, eval_tZero' hlt (ablk_lt_five (by norm_num : 1 < 5)),
    eval_tSucc' hlt (ablk_append_lt_five (by norm_num : 1 < 5) (by norm_num : 3 < 5))
      (by simp),
    eval_tSucc' hlt (ablk_append_lt_five (by norm_num : 2 < 5) (by norm_num : 4 < 5))
      (by simp),
    eval_tEqL (by simp : (ablk 0 m).length = (ablk 2 m).length), List.map_append, map_upds_ablk,
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 1),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 2),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 3),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 2),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 3),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (3 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (4 : ℕ) ≠ 2)]

/-- **The addition axioms pin down addition.** Let the relation symbol $<$ be the standard order of
$\{0, \dots, n - 1\}$. The axioms for addition on $m$-digit numbers hold if and only if, for all
lists $a, b, c$ of $m$ vertices, the addition symbol holds of their concatenation exactly when the
base-$n$ values satisfy $a + b = c$. -/
theorem eval_addAx (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (add m : ℕ) (ρ : ℕ → Fin n) :
    Eval S (addAx lt add m) ρ ↔ ∀ a b c : List (Fin n), a.length = m → b.length = m →
      c.length = m → (S add (a ++ b ++ c) ↔ tval n a + tval n b = tval n c) := by
  rw [eval_addAx_iff hlt]
  constructor
  · rintro ⟨h1, h2⟩
    suffices H : ∀ k (b : List (Fin n)), b.length = m → tval n b = k → ∀ a c : List (Fin n),
        a.length = m → c.length = m → (S add (a ++ b ++ c) ↔ tval n a + k = tval n c) by
      intro a b c ha hb hc
      exact H _ b hb rfl a c ha hc
    intro k
    induction k with
    | zero =>
      intro b hb hb0 a c ha hc
      rw [h1 a ha b hb c hc hb0, add_zero]
      exact ⟨fun h => h ▸ rfl, fun h => tval_inj ha hc h⟩
    | succ k ih =>
      intro b' hb' hb'k a c' ha hc'
      obtain ⟨b, hb, hbk⟩ := exists_tval (n := n) (m := m) (c := k)
        (by have := tval_lt hb'; omega)
      rw [h2 a ha b hb b' hb' c' hc' (by omega)]
      constructor
      · rintro ⟨c, hc, hP, hcc⟩
        rw [ih b hb hbk a c ha hc] at hP
        omega
      · intro h
        obtain ⟨c, hc, hcv⟩ := exists_tval (n := n) (m := m) (c := tval n a + k)
          (by have := tval_lt hc'; omega)
        exact ⟨c, hc, (ih b hb hbk a c ha hc).2 hcv.symm, by omega⟩
  · intro H
    constructor
    · intro a ha b hb c hc hb0
      rw [H a b c ha hb hc, hb0, add_zero]
      exact ⟨fun h => tval_inj ha hc h, fun h => h ▸ rfl⟩
    · intro a ha b hb b' hb' c' hc' hbb
      rw [H a b' c' ha hb' hc']
      constructor
      · intro h
        obtain ⟨c, hc, hcv⟩ := exists_tval (n := n) (m := m) (c := tval n a + tval n b)
          (by have := tval_lt hc'; omega)
        exact ⟨c, hc, (H a b c ha hb hc).2 hcv.symm, by omega⟩
      · rintro ⟨c, hc, hP, hcc⟩
        rw [H a b c ha hb hc] at hP
        omega

/-- **Axioms for multiplication on $m$-digit numbers.** For relation symbols $<$, $+$ and $\times$,
with $\times$ and $+$ read on the concatenation of three $m$-tuples: the sentence saying that
$a \times 0 = c$ exactly when $c$ is zero, and that, when $b'$ is the successor of $b$,
$a \times b' = c'$ exactly when $a \times b = c$ and $c + a = c'$ for some $c$. -/
def mulAx (lt add mul m : ℕ) : NFO :=
  and (alls (ablk 0 m) (alls (ablk 1 m) (alls (ablk 2 m)
      (imp (tZero lt (ablk 1 m) (5 * m))
        (iff (rel mul (ablk 0 m ++ ablk 1 m ++ ablk 2 m)) (tZero lt (ablk 2 m) (5 * m)))))))
    (alls (ablk 0 m) (alls (ablk 1 m) (alls (ablk 3 m) (alls (ablk 4 m)
      (imp (tSucc lt (ablk 1 m) (ablk 3 m) (5 * m))
        (iff (rel mul (ablk 0 m ++ ablk 3 m ++ ablk 4 m))
          (exs (ablk 2 m) (and (rel mul (ablk 0 m ++ ablk 1 m ++ ablk 2 m))
            (rel add (ablk 2 m ++ ablk 0 m ++ ablk 4 m))))))))))

theorem eval_mulAx_iff (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (add mul m : ℕ)
    (ρ : ℕ → Fin n) :
    Eval S (mulAx lt add mul m) ρ ↔
      (∀ a : List (Fin n), a.length = m → ∀ b : List (Fin n), b.length = m →
        ∀ c : List (Fin n), c.length = m →
          (tval n b = 0 → (S mul (a ++ b ++ c) ↔ tval n c = 0))) ∧
      (∀ a : List (Fin n), a.length = m → ∀ b : List (Fin n), b.length = m →
        ∀ b' : List (Fin n), b'.length = m → ∀ c' : List (Fin n), c'.length = m →
          (tval n b' = tval n b + 1 → (S mul (a ++ b' ++ c') ↔
            ∃ c : List (Fin n), ∃ _ : c.length = m,
              S mul (a ++ b ++ c) ∧ S add (c ++ a ++ c')))) := by
  simp +contextual only [mulAx, Eval, eval_alls, eval_imp, eval_iff,
    eval_exs_ablk, length_ablk, eval_tZero' hlt (ablk_lt_five (by norm_num : 1 < 5)),
    eval_tZero' hlt (ablk_lt_five (by norm_num : 2 < 5)),
    eval_tSucc' hlt (ablk_append_lt_five (by norm_num : 1 < 5) (by norm_num : 3 < 5))
      (by simp),
    List.map_append, map_upds_ablk,
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 1),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 2),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 3),
    map_upds_blk_ne _ (by decide : (0 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 2),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 3),
    map_upds_blk_ne _ (by decide : (1 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (3 : ℕ) ≠ 4),
    map_upds_blk_ne _ (by decide : (4 : ℕ) ≠ 2)]

/-- **The multiplication axioms pin down multiplication.** Let the relation symbol $<$ be the
standard order of $\{0, \dots, n - 1\}$, and suppose the addition symbol holds of the concatenation
of lists $a, b, c$ of $m$ vertices exactly when their base-$n$ values satisfy $a + b = c$. Then the
axioms for multiplication on $m$-digit numbers hold if and only if the multiplication symbol holds
of such a concatenation exactly when $a \cdot b = c$. -/
theorem eval_mulAx (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (add mul m : ℕ)
    (hadd : ∀ a b c : List (Fin n), a.length = m → b.length = m → c.length = m →
      (S add (a ++ b ++ c) ↔ tval n a + tval n b = tval n c)) (ρ : ℕ → Fin n) :
    Eval S (mulAx lt add mul m) ρ ↔ ∀ a b c : List (Fin n), a.length = m → b.length = m →
      c.length = m → (S mul (a ++ b ++ c) ↔ tval n a * tval n b = tval n c) := by
  rw [eval_mulAx_iff hlt]
  constructor
  · rintro ⟨h1, h2⟩
    suffices H : ∀ k (b : List (Fin n)), b.length = m → tval n b = k → ∀ a c : List (Fin n),
        a.length = m → c.length = m → (S mul (a ++ b ++ c) ↔ tval n a * k = tval n c) by
      intro a b c ha hb hc
      exact H _ b hb rfl a c ha hc
    intro k
    induction k with
    | zero =>
      intro b hb hb0 a c ha hc
      rw [h1 a ha b hb c hc hb0, mul_zero]
      exact eq_comm
    | succ k ih =>
      intro b' hb' hb'k a c' ha hc'
      obtain ⟨b, hb, hbk⟩ := exists_tval (n := n) (m := m) (c := k)
        (by have := tval_lt hb'; omega)
      rw [h2 a ha b hb b' hb' c' hc' (by omega), mul_add_one]
      constructor
      · rintro ⟨c, hc, hP, hA⟩
        rw [ih b hb hbk a c ha hc] at hP
        rw [hadd c a c' hc ha hc'] at hA
        rw [hP]
        exact hA
      · intro h
        obtain ⟨c, hc, hcv⟩ := exists_tval (n := n) (m := m) (c := tval n a * k)
          (by have := tval_lt hc'; omega)
        exact ⟨c, hc, (ih b hb hbk a c ha hc).2 hcv.symm,
          (hadd c a c' hc ha hc').2 (by rw [hcv]; exact h)⟩
  · intro H
    constructor
    · intro a ha b hb c hc hb0
      rw [H a b c ha hb hc, hb0, mul_zero]
      exact eq_comm
    · intro a ha b hb b' hb' c' hc' hbb
      rw [H a b' c' ha hb' hc', hbb, mul_add_one]
      constructor
      · intro h
        obtain ⟨c, hc, hcv⟩ := exists_tval (n := n) (m := m) (c := tval n a * tval n b)
          (by have := tval_lt hc'; omega)
        exact ⟨c, hc, (H a b c ha hb hc).2 hcv.symm,
          (hadd c a c' hc ha hc').2 (by rw [hcv]; exact h)⟩
      · rintro ⟨c, hc, hP, hA⟩
        rw [H a b c ha hb hc] at hP
        rw [hadd c a c' hc ha hc'] at hA
        rw [hP]
        exact hA

@[simp] theorem free_addAx (lt add m : ℕ) : (addAx lt add m).free = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  simp only [addAx, free, Finset.mem_union] at hx
  rcases hx with hx | hx
  · rw [free_alls, free_alls, free_alls] at hx
    obtain ⟨⟨⟨hx, h2⟩, h1⟩, h0⟩ := hx
    simp only [imp, iff, free, Finset.mem_union, List.mem_toFinset,
      List.toFinset_append] at hx
    have k1 := @free_tZero lt (ablk 1 m) (5 * m) x
    have k2 := @free_tEqL (ablk 0 m) (ablk 2 m) x
    simp only [List.mem_toFinset, List.mem_append] at k1 k2 hx
    tauto
  · rw [free_alls, free_alls, free_alls, free_alls] at hx
    obtain ⟨⟨⟨⟨hx, h4⟩, h3⟩, h1⟩, h0⟩ := hx
    simp only [imp, iff, free, Finset.mem_union, List.mem_toFinset,
      List.toFinset_append] at hx
    rw [free_exs] at hx
    simp only [free, Finset.mem_union, List.mem_toFinset, List.mem_append] at hx
    have k1 := @free_tSucc lt (ablk 1 m) (ablk 3 m) (5 * m) x
    have k2 := @free_tSucc lt (ablk 2 m) (ablk 4 m) (5 * m) x
    simp only [List.mem_toFinset, List.mem_append] at k1 k2
    tauto

@[simp] theorem free_mulAx (lt add mul m : ℕ) : (mulAx lt add mul m).free = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  simp only [mulAx, free, Finset.mem_union] at hx
  rcases hx with hx | hx
  · rw [free_alls, free_alls, free_alls] at hx
    obtain ⟨⟨⟨hx, h2⟩, h1⟩, h0⟩ := hx
    simp only [imp, iff, free, Finset.mem_union, List.mem_toFinset,
      List.toFinset_append] at hx
    have k1 := @free_tZero lt (ablk 1 m) (5 * m) x
    have k2 := @free_tZero lt (ablk 2 m) (5 * m) x
    simp only [List.mem_toFinset] at k1 k2 hx
    tauto
  · rw [free_alls, free_alls, free_alls, free_alls] at hx
    obtain ⟨⟨⟨⟨hx, h4⟩, h3⟩, h1⟩, h0⟩ := hx
    simp only [imp, iff, free, Finset.mem_union, List.mem_toFinset,
      List.toFinset_append] at hx
    rw [free_exs] at hx
    simp only [free, Finset.mem_union, List.mem_toFinset, List.mem_append] at hx
    have k1 := @free_tSucc lt (ablk 1 m) (ablk 3 m) (5 * m) x
    simp only [List.mem_toFinset, List.mem_append] at k1
    tauto

theorem testBit_one_iff (i : ℕ) : Nat.testBit 1 i = true ↔ i = 0 := by
  cases i <;> simp [Nat.testBit_succ]

/-- Adding one to `N` clears the bits below its lowest zero bit `i0` and sets bit `i0`. -/
private theorem testBit_succ_of_low (N i0 : ℕ) (h0 : N.testBit i0 = false)
    (h1 : ∀ i < i0, N.testBit i = true) (i : ℕ) :
    (N + 1).testBit i = true ↔ i = i0 ∨ (i0 < i ∧ N.testBit i = true) := by
  induction i0 generalizing N i with
  | zero =>
    have hN : N % 2 = 0 := by
      have := h0; rw [Nat.testBit_zero] at this; simpa using this
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (N + 1) / 2 = N / 2 by omega]
      simp
  | succ k ih =>
    have hN : N % 2 = 1 := by
      have := h1 0 (by omega); rw [Nat.testBit_zero] at this; simpa using this
    have h0' : (N / 2).testBit k = false := by rw [← Nat.testBit_succ]; exact h0
    have h1' : ∀ i < k, (N / 2).testBit i = true := fun i hi => by
      rw [← Nat.testBit_succ]; exact h1 (i + 1) (by omega)
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (N + 1) / 2 = N / 2 + 1 by omega,
        ih (N / 2) h0' h1' j]
      simp

theorem two_pow_le_of_testBit {N t : ℕ} (h : ∀ i < t, N.testBit i = true) : 2 ^ t ≤ N + 1 := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    have hN : N % 2 = 1 := by
      have := h 0 (by omega); rw [Nat.testBit_zero] at this; simpa using this
    have := ih (N := N / 2) fun i hi => by rw [← Nat.testBit_succ]; exact h (i + 1) (by omega)
    rw [pow_succ]
    omega

/-- **Axioms for binary counting.** For relation symbols $<$ and $B$, the sentence saying that, with
vertices read as their positions in the order, $B(v, i)$ holds for the least vertex $v$ exactly when
$i$ is the least vertex, and that the row of $B$ at the successor of $v$ is the binary increment of
the row at $v$. Its evaluation lemma shows that under the standard order $B(v, i)$ says that bit $i$
of $v + 1$ is set. -/
def cntAx (lt cnt : ℕ) : NFO :=
  and (all 0 (all 2 (imp (isFirst lt 0 4) (iff (rel cnt [0, 2]) (isFirst lt 2 4)))))
    (all 0 (all 1 (imp (succV lt 0 1 4) (ex 3 (and (not (rel cnt [0, 3]))
      (and (all 2 (imp (rel lt [2, 3]) (rel cnt [0, 2])))
        (all 2 (iff (rel cnt [1, 2]) (or (eq 2 3) (and (rel lt [3, 2]) (rel cnt [0, 2])))))))))))

@[simp] theorem free_cntAx (lt cnt : ℕ) : (cntAx lt cnt).free = ∅ := by
  simp only [cntAx, all, imp, iff, isFirst, succV, free]
  decide

theorem eval_cntAx_iff (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (cnt : ℕ) (ρ : ℕ → Fin n) :
    Eval S (cntAx lt cnt) ρ ↔
      (∀ v i : Fin n, v.val = 0 → (S cnt [v, i] ↔ i.val = 0)) ∧
      (∀ v v' : Fin n, v'.val = v.val + 1 → ∃ i0 : Fin n, ¬ S cnt [v, i0] ∧
        (∀ i, i < i0 → S cnt [v, i]) ∧
        ∀ i, (S cnt [v', i] ↔ i = i0 ∨ (i0 < i ∧ S cnt [v, i]))) := by
  simp [cntAx, Eval, eval_isFirst hlt (by norm_num : 0 < 4), eval_isFirst hlt (by norm_num : 2 < 4),
    eval_succV hlt (by norm_num : 0 < 4) (by norm_num : 1 < 4), hlt]

/-- **The counting axioms pin down binary counting.** Let the relation symbol $<$ be the standard
order of $\{0, \dots, n - 1\}$. The axioms for binary counting with the symbol $B$ hold if and only
if, for all vertices $v$ and $i$, $B(v, i)$ holds exactly when bit $i$ of $v + 1$ is set. -/
theorem eval_cntAx (hlt : ∀ a b : Fin n, S lt [a, b] ↔ a < b) (cnt : ℕ) (ρ : ℕ → Fin n) :
    Eval S (cntAx lt cnt) ρ ↔ ∀ v i : Fin n, S cnt [v, i] ↔ Nat.testBit (v.val + 1) i.val := by
  rw [eval_cntAx_iff hlt]
  constructor
  · rintro ⟨h1, h2⟩
    suffices H : ∀ k (v : Fin n), v.val = k → ∀ i : Fin n,
        (S cnt [v, i] ↔ Nat.testBit (v.val + 1) i.val = true) by
      intro v i
      exact H _ v rfl i
    intro k
    induction k with
    | zero =>
      intro v hv i
      rw [h1 v i hv, hv, zero_add, testBit_one_iff]
    | succ k ih =>
      intro v' hv' i
      have hk : k < n := by have := v'.isLt; omega
      obtain ⟨i0, hi0, hlow, hnext⟩ := h2 ⟨k, hk⟩ v' (by simp [hv'])
      have IH := ih ⟨k, hk⟩ rfl
      have h0 : (k + 1).testBit i0.val = false := by
        have := hi0; rw [IH] at this; simpa using this
      have h1' : ∀ j < i0.val, (k + 1).testBit j = true := fun j hj =>
        (IH ⟨j, by omega⟩).1 (hlow ⟨j, by omega⟩ (by rw [Fin.lt_def]; exact hj))
      rw [hnext, IH, hv', testBit_succ_of_low (k + 1) i0.val h0 h1' i.val, Fin.ext_iff,
        Fin.lt_def]
  · intro H
    constructor
    · intro v i hv
      rw [H, hv, zero_add, testBit_one_iff]
    · intro v v' hvv'
      have hex : ∃ t, (v.val + 1).testBit t = false :=
        ⟨v.val + 1, Nat.testBit_lt_two_pow Nat.lt_two_pow_self⟩
      classical
      have ht0 := Nat.find_spec hex
      have ht1 : ∀ i < Nat.find hex, (v.val + 1).testBit i = true := fun i hi => by
        simpa using Nat.find_min hex hi
      have hbound : Nat.find hex < n := by
        have h2 := two_pow_le_of_testBit ht1
        have h3 : Nat.find hex < 2 ^ Nat.find hex := Nat.lt_two_pow_self
        have := v'.isLt
        generalize 2 ^ Nat.find hex = P at h2 h3
        omega
      refine ⟨⟨Nat.find hex, hbound⟩, ?_, ?_, ?_⟩
      · rw [H]; simp [ht0]
      · intro i hi; rw [H]; exact ht1 _ hi
      · intro i
        rw [H, H, hvv', testBit_succ_of_low _ _ ht0 ht1, Fin.ext_iff, Fin.lt_def]

end Std

end Arith

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
