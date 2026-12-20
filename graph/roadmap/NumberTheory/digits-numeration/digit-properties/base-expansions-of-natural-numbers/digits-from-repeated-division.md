# Digits from repeated division

For a base $b\in\mathbb N$ and $n\in\mathbb N$, the digit sequence for $n$ starts with the least significant digit. Zero has the empty sequence in every base. If $b\ge2$ and $n>0$, append the remainder $n\bmod b$, replace $n$ by $\lfloor n/b\rfloor$, and repeat until zero. In base $1$ the sequence consists of $n$ ones; in base $0$ a positive $n$ has the single digit $n$.

Source: Mathlib, [Defs, line 76](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Defs.lean#L76 "Nat.digits").
