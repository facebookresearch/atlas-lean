# Logspace-uniform Boolean circuits characterize P

Let $L$ be a language of finite bitstrings, including the possible empty
word. Its Boolean characteristic function belongs to the canonical $\mathsf P$
if and only if there exists a family $(C_n)_{n\ge 0}$ of single-output Boolean
circuits with $n$ inputs, polynomial size in $n$, and adjacency-matrix
logspace uniformity, such that $C_n(x)=1$ exactly when $x\in L$ for every
$x\in\{0,1\}^n$.

## Proof sketch

In the textbook multitape model, the forward direction chooses a regular
quadratic oblivious simulation and builds a gate block for each snapshot of
that simulation. The logarithmic-space head schedule lets the generator
compute the connections between the blocks. The reverse direction generates
the circuit description and evaluates it in polynomial time. Transfer both
directions using the time-bounded machine-model comparison; the textbook
result does not itself state a theorem about finite multi-stack machines.

The circuit-to-advice result then sends the forward direction's polynomial
size witnesses into the advice class, giving $\mathsf P\subseteq\mathsf{P/poly}$.

## Depends on

- [The complexity class P](../../the-classes-p-np-and-conp/p.md)
- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)

## Proof depends on

- [A logarithmic-space head schedule for quadratic oblivious simulation](logspace-head-schedule.md)
- [Logspace-uniform circuits from machine snapshots](logspace-uniform-snapshot-circuits.md)
- [Polynomial-time decision from logspace-uniform circuits](polynomial-time-from-logspace-uniform-circuits.md)
- [Polynomial-time agreement of the textbook and multi-stack models](textbook-and-multi-stack-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.2.1, Theorem 6.15, p. 112;
  [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Theorem 6.7 and Remark 6.8. Both editions use textbook multitape polynomial
  time in the characterization.
