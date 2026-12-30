/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

/-!
# Word-RAM programs for arithmetic modulo X^r - 1 and n

An element of $R_{n,r} = (\mathbb Z/n\mathbb Z)[X]/(X^r - 1)$ is stored as its $r$ coefficients in
$\{0, \dots, n-1\}$. On a word RAM with $2^w > n^2 + n$, there are programs that multiply in
$O(r^2)$ instructions, compute $p^e$ in $O(r^2 \log(e + 2))$ instructions, and write $X^e + a$ or
test two elements for equality in $O(r)$ instructions. The page's named methods (schoolbook
multiplication and repeated squaring) are not part of the statements. The statements are about
programs of main's word RAM (`Cslib.Computability.Machines.WordRAM.RunsIn`).
-/

namespace WantedExt.ComputerScience.WordRAMPolynomialArithmetic

open Cslib.Computability.Machines.WordRAM

/-- **A word-RAM program for multiplication modulo X^r - 1 and n.** Represent an element of
$R_{n,r} = (\mathbb Z/n\mathbb Z)[X]/(X^r - 1)$ by its $r$ coefficients in $\{0, \dots, n-1\}$. On
a word RAM with $2^w > n^2 + n$, some program multiplies two elements of $R_{n,r}$ in $O(r^2)$
instructions.

Conventions: one word-RAM program `prog` and one constant `C` serve every input. The input words
are, in order, $n$, $r$, the coefficients $p_0, \dots, p_{r-1}$ and $q_0, \dots, q_{r-1}$ (input
size $2r + 2$), at any width `w` and memory size `S` that main's model admits, with
$2^w > n^2 + n$ and at least $3r + 2$ cells. The program halts after `t ≤ C r²` instructions,
leaving the coefficients of $pq$ in the cells $2r + 2, \dots, 3r + 1$: coefficient $k$ is
$\sum_{(i + j) \bmod r = k} p_i q_j \bmod n$. Here $n, r \ge 1$.

Not stated: the page's method guarantee that multiplication by the schoolbook rule (add $p_i q_j$
into coefficient $(i + j) \bmod r$, reducing mod $n$ after each addition) uses $O(r^2)$
instructions. Only the existence of some program meeting the bound is stated.

Source: as stated on the repository page `graph/roadmap/ComputerScience/`
`algebraic-and-numerical-algorithms/primality-and-modular-arithmetic/aks-primality-on-the-word-ram/`
`arithmetic-modulo-x-r-minus-one.md`, which credits M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P*, Annals of Mathematics 160(2), 2004 (not read; unverified) and [D. E. Knuth, *The Art of
Computer Programming, Volume 2: Seminumerical Algorithms* (Sections 4.6 and
4.6.3)][knuth1997seminumerical] (not read; unverified). -/
public theorem_wanted exists_program_mul :
    ∃ (prog : List Instruction) (C : ℕ), ∀ (w S : ℕ → ℕ), (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (n r : ℕ) (p q : ℕ → ℕ), 1 ≤ n → 1 ≤ r → (∀ i < r, p i < n ∧ q i < n) →
        n ^ 2 + n < 2 ^ w (2 * r + 2) → ∀ hS : 3 * r + 2 ≤ S (2 * r + 2),
        ∃ (t : ℕ) (s : State (w (2 * r + 2)) (S (2 * r + 2))),
          RunsIn prog w S (fun k : Fin (2 * r + 2) => BitVec.ofNat _
            (if (k : ℕ) = 0 then n else if (k : ℕ) = 1 then r
              else if (k : ℕ) < r + 2 then p (k - 2) else q (k - r - 2))) t s ∧
          t ≤ C * r ^ 2 ∧
          ∀ k (hk : k < r), (s.mem ⟨2 * r + 2 + k, by omega⟩).toNat =
            (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
              if (i + j) % r = k then p i * q j else 0) % n

/-- **A word-RAM program for powering modulo X^r - 1 and n.** Represent an element of
$R_{n,r} = (\mathbb Z/n\mathbb Z)[X]/(X^r - 1)$ by its $r$ coefficients in $\{0, \dots, n-1\}$. On
a word RAM with $2^w > n^2 + n$, some program computes $p^e$ in $R_{n,r}$ in $O(r^2 \log(e + 2))$
instructions.

Conventions: one word-RAM program `prog` and one constant `C` serve every input. The input words
are $n$, $r$, the exponent $e$ (one word, so $e < 2^w$) and the coefficients of $p$ (input size
$r + 3$), with $2^w > n^2 + n$ and at least $3r + 3$ cells. The program halts after
`t ≤ C r² log₂(e + 2)` instructions (`Nat.log 2`), leaving the coefficients of $p^e$ in the cells
$r + 3, \dots, 2r + 2$. Here $p^e$ is the $e$-fold product of $p$ with the unit $1$, for the
product of `exists_program_mul` (the local `mul`). Here $n, r \ge 1$.

Not stated: the page's method guarantee that computing $p^e$ by repeated squaring uses
$O(r^2 \log(e + 2))$ instructions. Only the existence of some program meeting the bound is
stated.

Source: as stated on the repository page `graph/roadmap/ComputerScience/`
`algebraic-and-numerical-algorithms/primality-and-modular-arithmetic/aks-primality-on-the-word-ram/`
`arithmetic-modulo-x-r-minus-one.md`, which credits M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P*, Annals of Mathematics 160(2), 2004 (not read; unverified) and [D. E. Knuth, *The Art of
Computer Programming, Volume 2: Seminumerical Algorithms* (Sections 4.6 and
4.6.3)][knuth1997seminumerical] (not read; unverified). -/
public theorem_wanted exists_program_pow :
    ∃ (prog : List Instruction) (C : ℕ), ∀ (w S : ℕ → ℕ), (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (n r e : ℕ) (p : ℕ → ℕ), 1 ≤ n → 1 ≤ r → (∀ i < r, p i < n) →
        n ^ 2 + n < 2 ^ w (r + 3) → e < 2 ^ w (r + 3) → ∀ hS : 3 * r + 3 ≤ S (r + 3),
        let mul : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun a b k =>
          (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
            if (i + j) % r = k then a i * b j else 0) % n
        let one : ℕ → ℕ := fun k => if k = 0 then 1 % n else 0
        ∃ (t : ℕ) (s : State (w (r + 3)) (S (r + 3))),
          RunsIn prog w S (fun k : Fin (r + 3) => BitVec.ofNat _
            (if (k : ℕ) = 0 then n else if (k : ℕ) = 1 then r else if (k : ℕ) = 2 then e
              else p (k - 3))) t s ∧
          t ≤ C * r ^ 2 * Nat.log 2 (e + 2) ∧
          ∀ k (hk : k < r), (s.mem ⟨r + 3 + k, by omega⟩).toNat = (mul p)^[e] one k

/-- **Writing X^e + a in the ring of polynomials modulo X^r - 1 and n on the word RAM.**
Represent an element of $R_{n,r} = (\mathbb Z/n\mathbb Z)[X]/(X^r - 1)$ by its $r$ coefficients in
$\{0, \dots, n-1\}$. On a word RAM with $2^w > n^2 + n$, writing the coefficients of $X^e + a$
uses $O(r)$ instructions.

Conventions: one word-RAM program `prog` and one constant `C` serve every input. The input words
are $n$, $r$, $e$ and $a$ (input size $4$), with $a < n$, $e < 2^w$, $2^w > n^2 + n$ and at least
$r + 4$ cells. The program halts after `t ≤ C r` instructions, leaving the coefficients of
$X^e + a$ in the cells $4, \dots, r + 3$. As $X^r = 1$ in $R_{n,r}$, $X^e = X^{e \bmod r}$, so
coefficient $k$ is $([k = e \bmod r] + [k = 0]\, a) \bmod n$. Here $n, r \ge 1$.

Source: as stated on the repository page `graph/roadmap/ComputerScience/`
`algebraic-and-numerical-algorithms/primality-and-modular-arithmetic/aks-primality-on-the-word-ram/`
`arithmetic-modulo-x-r-minus-one.md`, which credits M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P*, Annals of Mathematics 160(2), 2004 (not read; unverified) and [D. E. Knuth, *The Art of
Computer Programming, Volume 2: Seminumerical Algorithms* (Sections 4.6 and
4.6.3)][knuth1997seminumerical] (not read; unverified). -/
public theorem_wanted exists_program_monomialAdd :
    ∃ (prog : List Instruction) (C : ℕ), ∀ (w S : ℕ → ℕ), (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (n r e a : ℕ), 1 ≤ n → 1 ≤ r → a < n →
        n ^ 2 + n < 2 ^ w 4 → e < 2 ^ w 4 → ∀ hS : r + 4 ≤ S 4,
        ∃ (t : ℕ) (s : State (w 4) (S 4)),
          RunsIn prog w S (fun k : Fin 4 => BitVec.ofNat _
            (if (k : ℕ) = 0 then n else if (k : ℕ) = 1 then r else if (k : ℕ) = 2 then e
              else a)) t s ∧
          t ≤ C * r ∧
          ∀ k (hk : k < r), (s.mem ⟨4 + k, by omega⟩).toNat =
            ((if k = e % r then 1 else 0) + (if k = 0 then a else 0)) % n

/-- **Equality testing in the ring of polynomials modulo X^r - 1 and n on the word RAM.**
Represent an element of $R_{n,r} = (\mathbb Z/n\mathbb Z)[X]/(X^r - 1)$ by its $r$ coefficients in
$\{0, \dots, n-1\}$. On a word RAM with $2^w > n^2 + n$, testing two elements for equality uses
$O(r)$ instructions.

Conventions: one word-RAM program `prog` and one constant `C` serve every input. The input words
are laid out as in `exists_program_mul` ($n$, $r$, then the coefficients of $p$ and of $q$), with
$2^w > n^2 + n$ and at least $2r + 3$ cells. The program halts after `t ≤ C r` instructions,
leaving in cell $2r + 2$ the value $1$ if $p = q$ (all coefficients agree) and $0$ otherwise.
Here $n, r \ge 1$.

Source: as stated on the repository page `graph/roadmap/ComputerScience/`
`algebraic-and-numerical-algorithms/primality-and-modular-arithmetic/aks-primality-on-the-word-ram/`
`arithmetic-modulo-x-r-minus-one.md`, which credits M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P*, Annals of Mathematics 160(2), 2004 (not read; unverified) and [D. E. Knuth, *The Art of
Computer Programming, Volume 2: Seminumerical Algorithms* (Sections 4.6 and
4.6.3)][knuth1997seminumerical] (not read; unverified). -/
public theorem_wanted exists_program_eq :
    ∃ (prog : List Instruction) (C : ℕ), ∀ (w S : ℕ → ℕ), (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (n r : ℕ) (p q : ℕ → ℕ), 1 ≤ n → 1 ≤ r → (∀ i < r, p i < n ∧ q i < n) →
        n ^ 2 + n < 2 ^ w (2 * r + 2) → ∀ hS : 2 * r + 3 ≤ S (2 * r + 2),
        ∃ (t : ℕ) (s : State (w (2 * r + 2)) (S (2 * r + 2))),
          RunsIn prog w S (fun k : Fin (2 * r + 2) => BitVec.ofNat _
            (if (k : ℕ) = 0 then n else if (k : ℕ) = 1 then r
              else if (k : ℕ) < r + 2 then p (k - 2) else q (k - r - 2))) t s ∧
          t ≤ C * r ∧
          (s.mem ⟨2 * r + 2, by omega⟩).toNat = if ∀ i < r, p i = q i then 1 else 0

end WantedExt.ComputerScience.WordRAMPolynomialArithmetic
