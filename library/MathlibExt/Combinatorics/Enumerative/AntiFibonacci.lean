/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AntiTribonacci

/-!
# The anti-Fibonacci construction

The triples `(A_n, B_n, C_n)` of the anti-Fibonacci construction and the anti-Fibonacci numbers
`C_n`, from Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve Problems from
the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8, Section 4.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The anti-Fibonacci construction.** For each $n \ge 0$, entry $n$ of the construction is the
triple $(A_{n+1}, B_{n+1}, C_{n+1})$ of natural numbers together with the finite set $U_{n+1}$ of
values used so far. Entry $0$ is $(1, 2, 3)$ with $U_1 = \{1, 2, 3\}$. For $n \ge 1$, $A_{n+1}$ is
the least positive integer not in $U_n$, $B_{n+1}$ is the least positive integer not in
$U_n \cup \{A_{n+1}\}$, $C_{n+1} = A_{n+1} + B_{n+1}$, and
$U_{n+1} = U_n \cup \{A_{n+1}, B_{n+1}, C_{n+1}\}$.

The $C_n$ are the anti-Fibonacci numbers (OEIS A075326 without its initial $0$) and the missing
numbers $A_1, B_1, A_2, B_2, \dots$ are the non-anti-Fibonacci numbers $Y_1, Y_2, \dots$
(OEIS A249031).

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciState : ℕ → (ℕ × ℕ × ℕ) × Finset ℕ
  | 0 => ((1, 2, 3), {1, 2, 3})
  | n + 1 =>
    let s := (antiFibonacciState n).2
    let a := antiTribonacciMex s
    let b := antiTribonacciMex (insert a s)
    ((a, b, a + b), insert (a + b) (insert b (insert a s)))

/-- **First summands of the anti-Fibonacci construction.** For $n \ge 1$, $A_n$ is the first
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction: $A_1 = 1$, and
for $n \ge 2$, $A_n$ is the least positive integer that is not among the values $A_k$, $B_k$,
$C_k$ with $1 \le k < n$. At $n = 0$ the definition gives $A_0 = A_1 = 1$.

In the source's notation $A_n = Y_{2n-1}$, where $Y_1 < Y_2 < \dots$ are the non-anti-Fibonacci
numbers.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciA (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.1

/-- **Second summands of the anti-Fibonacci construction.** For $n \ge 1$, $B_n$ is the second
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction: $B_1 = 2$, and
for $n \ge 2$, $B_n$ is the second smallest positive integer that is not among the values $A_k$,
$B_k$, $C_k$ with $1 \le k < n$. At $n = 0$ the definition gives $B_0 = B_1 = 2$.

In the source's notation $B_n = Y_{2n}$, where $Y_1 < Y_2 < \dots$ are the non-anti-Fibonacci
numbers.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciB (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.2.1

/-- **Anti-Fibonacci numbers.** For $n \ge 1$, the anti-Fibonacci number $X_n = C_n$ is the third
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction, so
$C_n = A_n + B_n$ and $C_1 = 3$. At $n = 0$ the definition gives $C_0 = C_1 = 3$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciC (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.2.2

end

end MetaMathlibExt
