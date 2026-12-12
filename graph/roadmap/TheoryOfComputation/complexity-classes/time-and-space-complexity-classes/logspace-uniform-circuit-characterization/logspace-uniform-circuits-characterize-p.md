# Logspace-uniform Boolean circuits characterize textbook polynomial time

Let $L$ be a language of finite bitstrings, including the possible empty
word. Then $L\in\mathsf P_{\mathrm{AB}}$, polynomial time on Arora and
Barak's multitape Turing machines, if and only if there exists a family
$(C_n)_{n\ge 0}$ of single-output Boolean circuits with $n$ inputs,
polynomial size in $n$, and adjacency-matrix logspace uniformity, such that
$C_n(x)=1$ exactly when $x\in L$ for every $x\in\{0,1\}^n$.

## Proof sketch

The forward direction chooses a regular quadratic oblivious simulation and
builds a gate block for each snapshot. The logarithmic-space head schedule
lets the generator compute the connections between the blocks. The reverse
direction generates the circuit description and evaluates it in polynomial
time, in the same textbook model. In particular, dropping uniformity
places $\mathsf P_{\mathrm{AB}}$ inside the textbook's class of languages
with polynomial-size circuits.

## Depends on

- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)
- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)

## Proof depends on

- [A logarithmic-space head schedule for quadratic oblivious simulation](logspace-head-schedule.md)
- [Logspace-uniform circuits from machine snapshots](logspace-uniform-snapshot-circuits.md)
- [Polynomial-time decision from logspace-uniform circuits](polynomial-time-from-logspace-uniform-circuits.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.2.1, Theorem 6.15, p. 112 and the proof of Theorem 6.6, pp. 109–110;
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Theorem 6.7 and Remark 6.8.
