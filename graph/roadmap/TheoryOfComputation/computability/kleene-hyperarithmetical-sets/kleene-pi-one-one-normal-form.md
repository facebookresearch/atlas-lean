# Kleene's normal form for lightface $\Pi^1_1$ sets

A set $A\subseteq\mathbb N$ is lightface $\Pi^1_1$ if and only if there is a
computable relation $R\subseteq\mathbb N\times\mathbb N^{<\mathbb N}$ such
that, for all $x\in\mathbb N$,

$$
x\in A\quad\Longleftrightarrow\quad
\forall f:\mathbb N\to\mathbb N\;\exists n\in\mathbb N\; R(x,f\upharpoonright n).
$$

Here $f\upharpoonright n$ is the sequence of the first $n$ values of $f$
(and is empty at $n=0$). Computability of $R$ means decidability by a single
algorithm on $x$ and an effective code of the finite sequence, with no oracle
or additional set parameter. The universal quantifier is over **all** total
functions, not just computable ones.

## Depends on

- [Lightface analytical definability at level one](lightface-analytical-definability-level-one.md)
- [Computable predicates](../../degrees-and-hierarchies/turing-reducibility/computable-pred-iff-partrec-char-fun.md)

## Sources

- W. Dean and A. Naibo, *Recursive Functions*, Stanford Encyclopedia of Philosophy, [Spring 2025 archive, §3.6.2](https://plato.stanford.edu/archives/spr2025/entries/recursive-functions/#AnalHier), Proposition 3.11.
- Y. N. Moschovakis, *Hyperarithmetical Sets*, [9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Theorem 3D.2 (the finite-sequence form, with an additional monotonicity conclusion).
