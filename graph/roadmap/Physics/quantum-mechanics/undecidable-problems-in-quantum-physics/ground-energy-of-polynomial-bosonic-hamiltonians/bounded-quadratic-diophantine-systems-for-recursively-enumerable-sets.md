# Bounded quadratic Diophantine systems for recursively enumerable sets

Let $A\subseteq\mathbb N$ be a [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set. There are constants $c,k\in\mathbb N$ and a computable map that sends each $u\in\mathbb N$, whose binary representation without leading zeros has $L$ digits ($L=1$ for $u=0$), to polynomials $q_1,\dots,q_r\in\mathbb Z[y_1,\dots,y_m]$ with $m\ge L$ and $r\le L+c$, each of degree at most $2$, with at most $k$ monomials and with coefficients of absolute value at most $k$, such that the system $q_1=\dots=q_r=0$ has a solution in $\mathbb Z_+^m$ exactly when $u\in A$, where $\mathbb Z_+=\mathbb N=\{0,1,2,\dots\}$. The map outputs each $q_i$ as the list of its nonzero coefficients with their exponent tuples.

## Depends on

- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

A good expansion adds pages for the reduction of one polynomial equation to a system of equations of degree at most two through product variables, and for the encoding of a binary numeral by linear equations.

## Sources

- Derived here.
