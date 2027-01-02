# Normal form of $\Pi^1_2$ sets by initial segments

A set $P\subseteq\mathbb N$ belongs to [$\Pi^1_2$](is-analytical-pi.md) if and only if there is a decidable relation $R$ between a natural number and two finite sequences of natural numbers such that, for every $x\in\mathbb N$,

$$
x\in P\quad\Longleftrightarrow\quad\forall g:\mathbb N\to\mathbb N\;\exists f:\mathbb N\to\mathbb N\;\forall k\in\mathbb N\;R(x,g\upharpoonright k,f\upharpoonright k),
$$

where $h\upharpoonright k$ is the sequence of the first $k$ values of $h$. Decidability of $R$ means that one algorithm decides it on codes of the number and of the two sequences, without an oracle.

## Depends on

- [The analytical class $\Pi^1_n$](is-analytical-pi.md)
- [Prenex oracle formulas](analytical-formula.md)

## Proof depends on

- [Oracle-computable Boolean matrices](oracle-matrix.md), for the use of finitely many oracle values by a computation that halts
- [Kleene's normal form for lightface $\Pi^1_1$ sets](../../computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md), whose proof is the case of one block of function quantifiers
- [The pairing function is computable](../arithmetical-hierarchy/computable-pair.md), with [The first projection of the pairing function is computable](../arithmetical-hierarchy/computable-unpair-fst.md) and [The second projection of the pairing function is computable](../arithmetical-hierarchy/computable-unpair-snd.md), for coding two functions, or a sequence of functions, by one function

## Expansion

Look for the statement in a textbook on recursion theory and cite it with an exact locator.

## Sources

- H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967, Chapter 16 (not read; unverified): background, for normal forms in the analytical hierarchy.
- The statement in this form and its proof are derived here.
