# Matching one-variable extensions of counting types

Fix an integer $k\ge 1$ and finite structures $\mathcal A,\mathcal B$ with nonempty domains
$A,B$ over the same relational signature. Use the names $x_1,\ldots,x_k$ for both free
and bound variables. In $C^k$ one may use equality and the quantifier $\exists^{\ge n}x_i$
for each integer $n\ge 0$, counting distinct witnesses.

Let $S\subseteq\{1,\ldots,k\}$ and give each $j\in S$ values $a_j\in A$ and $b_j\in B$.
Values may repeat. Agreement at these assignments means that every $C^k$ formula whose free
names lie among the $x_j$ for $j\in S$ has the same truth value in the two structures.

Assume agreement and fix $i\in\{1,\ldots,k\}\setminus S$. There exists a bijection
$f:A\to B$ such that for every $a\in A$ the extended assignments with $x_i$ set to $a$ and
$f(a)$ respectively agree on all $C^k$ formulas with free names indexed by $S\cup\{i\}$.
The same $f$ works for all these formulas.

## Depends on

- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)

## Proof depends on

- Finite conjunctions and negation in counting logic.
- Two finite sets of equal size admit a bijection.

## Expansion

Check the separation of the finitely many types realized in the two structures, including
when there is only one such type. Compare the choice of a single bijection with the game
rule in §2.

## Sources

The extension lemma is derived here. For the game characterization see
M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic Logic
80(3) (2015), 797–844, arXiv:1204.1990v3, §2, pp. 4–5, Theorem 2.2 and the following
paragraph on tuple starts.
