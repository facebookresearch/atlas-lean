/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.Algebra.MvPolynomial.EqPolynomial

/-!
# The table of equality-polynomial values

For a commutative ring $F$ and $r \in F^s$, the $2^s$ values $\widetilde{\mathrm{eq}}(r, b)$,
$b \in \{0, 1\}^s$, of the equality polynomial (`MvPolynomial.eqPolynomial`) can be tabulated by
doubling: the table for $(r_0, \dots, r_{j-1})$ lists the products
$\prod_{i < j} \ell_{b_i}(r_i)$, $b \in \{0, 1\}^j$, where $\ell_1(t) = t$ and
$\ell_0(t) = 1 - t$, and each entry $v$ gives the two entries $v (1 - r_j)$ and $v\, r_j$ of the
table for $(r_0, \dots, r_j)$.

## Main definitions

* `eqTable s r`: the doubling construction, as a `TimeM` computation.

## Main results

* `eqTable_spec`: for a commutative ring $F$, it returns $\widetilde{\mathrm{eq}}(r, b)$ for each
  $b \in \{0, 1\}^s$, in lexicographic order, using exactly
  $2^{s+1} + s - 2 \le 3 \cdot 2^s$ subtractions and multiplications in $F$.

## Cost model

One unit per subtraction or multiplication in the ring: stage $j$ computes $1 - r_j$ once and
multiplies each of the $2^j$ entries by $1 - r_j$ and by $r_j$. Building and reading lists is
free. The first stage multiplies the entry $1$ by $1 - r_0$ and by $r_0$; Thaler's Figure 3.3
leaves out these two products and counts $12$ multiplications for $s = 3$, where this count is
$14$ multiplications and $3$ subtractions.

## Implementation notes

Thaler's memoization procedure (proof of Lemma 3.8, p. 31, and Figure 3.3, p. 32 of the
manuscript cited below), which he credits to Vu, Setty, Blumberg and Walfish (IEEE Symposium on
Security and Privacy, 2013), works over a finite field $\mathbb{F}$ with coordinates numbered
from $1$; its stage $j$ sets $A^{(j)}[(w_1, \dots, w_j)]$ to
$A^{(j-1)}[(w_1, \dots, w_{j-1})] \cdot (w_j r_j + (1 - w_j)(1 - r_j))$.
`eqTable` performs the same doubling over any commutative ring, with coordinates numbered from $0$.

## References

* J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
  Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
  (the version read): Lemma 3.6 (p. 29), and Lemma 3.8 (p. 31) with Figure 3.3 (p. 32).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.EqPolynomialTable

open Cslib.Algorithms.Lean TimeM MvPolynomial

/-- **The points of the Boolean hypercube in lexicographic order.** For a natural number $s$,
`cube s` lists the points $b$ of $\{0, 1\}^s$, as maps `Fin s → Bool`, in lexicographic order with
the coordinate $b_0$ most significant: the list for $s + 1$ replaces each point $b$ of the list for
$s$, in order, by $b$ extended by a last coordinate $0$ and then by $b$ extended by a last
coordinate $1$.

Source: as defined on the repository page `eq-table-spec.md` in the folder
`plonkish-polynomial-iops/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits
J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660 (numbering of the manuscript of 18 July 2023 on the author's homepage:
proof of Lemma 3.8, p. 31) (not read; unverified). -/
def cube : (s : ℕ) → List (Fin s → Bool)
  | 0 => [Fin.elim0]
  | s + 1 => (cube s).flatMap fun b => [Fin.snoc b false, Fin.snoc b true]

variable {F : Type*} [CommRing F]

-- One stage of the doubling: each entry `v` becomes `v * d, v * c`, at two multiplications.
def expand (d c : F) : List F → TimeM ℕ (List F)
  | [] => pure []
  | v :: t => do
    let rest ← expand d c t
    ✓[2] pure (v * d :: v * c :: rest)

/-- **Table of the equality polynomial at a point.** For a commutative ring $F$, a natural number
$s$ and $r = (r_0, \dots, r_{s-1}) \in F^s$, this computation returns a list of elements of $F$
and counts its operations. For $s = 0$ it returns the list $(1)$, at no cost. For $s + 1$ it
computes the list $t$ for $(r_0, \dots, r_{s-1})$, then $d = 1 - r_s$ at a cost of one, and
returns the list that replaces each entry $v$ of $t$ by the two entries $v d$ and $v r_s$, in
order, at a cost of two for each entry of $t$.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): proof of Lemma 3.8, p. 31, and Figure 3.3, p. 32. -/
def eqTable : (s : ℕ) → (Fin s → F) → TimeM ℕ (List F)
  | 0, _ => pure [1]
  | s + 1, r => do
    let t ← eqTable s (Fin.init r)
    ✓ expand (1 - r (Fin.last s)) (r (Fin.last s)) t

-- `cube s` has `2 ^ s` points.
theorem length_cube (s : ℕ) : (cube s).length = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [cube, List.length_flatMap, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, ih, smul_eq_mul, pow_succ]

-- `cube s` lists every point of `{0, 1}^s`.
theorem mem_cube {s : ℕ} (b : Fin s → Bool) : b ∈ cube s := by
  induction s with
  | zero => simp [cube, Subsingleton.elim b Fin.elim0]
  | succ s ih =>
    simp only [cube, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.init b, ih _, ?_⟩
    cases h : b (Fin.last s)
    · left; rw [← h, Fin.snoc_init_self]
    · right; rw [← h, Fin.snoc_init_self]

-- `cube s` lists each point once.
theorem nodup_cube (s : ℕ) : (cube s).Nodup := by
  induction s with
  | zero => simp [cube]
  | succ s ih =>
    rw [cube, List.nodup_flatMap]
    refine ⟨fun b _ => ?_, ih.imp fun {a b} hab => ?_⟩
    · have hne :
          (Fin.snoc (α := fun _ => Bool) b false) ≠ Fin.snoc (α := fun _ => Bool) b true := by
        intro h
        have := congrFun h (Fin.last s)
        simp at this
      simp [hne]
    · have hba : b ≠ a := fun h => hab h.symm
      simp [hba]

-- What one stage returns.
theorem expand_ret (d c : F) (t : List F) :
    (expand d c t).ret = t.flatMap fun v => [v * d, v * c] := by
  induction t with
  | nil => rfl
  | cons v t ih => simp [expand, ih]

-- What one stage costs: two multiplications per entry.
theorem expand_time (d c : F) (t : List F) : (expand d c t).time = 2 * t.length := by
  induction t with
  | nil => rfl
  | cons v t ih => simp [expand, ih]; ring

-- The table lists the values of the equality polynomial in the order of `cube s`.
theorem eqTable_ret (s : ℕ) (r : Fin s → F) :
    (eqTable s r).ret =
      (cube s).map fun b => eval (Sum.elim r fun i => bit F (b i)) (eqPolynomial F (Fin s)) := by
  induction s with
  | zero => simp [eqTable, cube, eqPolynomial]
  | succ s ih =>
    simp only [eqTable, ret_bind, expand_ret]
    rw [ih, cube, List.map_flatMap, List.flatMap_map]
    congr 1
    funext b
    simp [eval_eqPolynomial_snoc]

-- The table has `2 ^ s` entries.
theorem length_eqTable_ret (s : ℕ) (r : Fin s → F) : (eqTable s r).ret.length = 2 ^ s := by
  rw [eqTable_ret, List.length_map, length_cube]

-- The exact cost of the table.
theorem eqTable_time (s : ℕ) (r : Fin s → F) : (eqTable s r).time = 2 ^ (s + 1) + s - 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [eqTable, time_bind, time_tick, expand_time, length_eqTable_ret, ih]
    have h : 2 ≤ 2 ^ (s + 1) := Nat.le_self_pow (by omega) 2
    have h' : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by rw [pow_succ]; ring
    rw [h', pow_succ]
    omega

/-- **Tabulating the equality polynomial in $O(2^s)$ operations.** Let $F$ be a commutative ring,
$s$ a natural number and $r \in F^s$, and read the Boolean values true and false as $1$ and $0$ in
$F$. The list that `eqTable s r` returns consists of the $2^s$ values
$\widetilde{\mathrm{eq}}(r, b)$ of the equality polynomial, one for each $b \in \{0, 1\}^s$: it is
the list of these values in the order of the list `cube s`, which contains every point of
$\{0, 1\}^s$ exactly once (in lexicographic order, $b_0$ most significant). Counting one unit for
each subtraction or multiplication in $F$, the computation costs exactly
$2^{s+1} + s - 2 \le 3 \cdot 2^s$.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): proof of Lemma 3.8, p. 31, which builds the table of the values
$\chi_w(r) = \prod_{i=1}^{v} \bigl(r_i w_i + (1 - r_i)(1 - w_i)\bigr)$ (Equation (3.2), p. 29),
$w \in \{0, 1\}^v$, by this memoization in time $O(2^v)$, for a positive integer $v$ and
$r \in \mathbb{F}^v$ over a finite field $\mathbb{F}$, crediting Vu, Setty, Blumberg and Walfish. -/
theorem eqTable_spec (s : ℕ) (r : Fin s → F) :
    (eqTable s r).ret =
        (cube s).map (fun b => eval (Sum.elim r fun i => bit F (b i)) (eqPolynomial F (Fin s))) ∧
      (cube s).Nodup ∧ (∀ b, b ∈ cube s) ∧
      (eqTable s r).time = 2 ^ (s + 1) + s - 2 ∧ (eqTable s r).time ≤ 3 * 2 ^ s := by
  refine ⟨eqTable_ret s r, nodup_cube s, mem_cube, eqTable_time s r, ?_⟩
  rw [eqTable_time]
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  omega

end Cslib.Crypto.Protocols.EqPolynomialTable
