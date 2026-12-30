# Counting logic and bijective play

Fix an integer $k\ge 1$ and finite structures $\mathcal A,\mathcal B$ with nonempty domains
$A,B$ over the same relational signature. Use the names $x_1,\ldots,x_k$ for both free
and bound variables. In $C^k$ one may use equality and the quantifier $\exists^{\ge n}x_i$
for each integer $n\ge 0$, counting distinct witnesses.

Let $0\le s\le k$ be an integer. Choose tuples $(a_1,\ldots,a_s)\in A^s$ and
$(b_1,\ldots,b_s)\in B^s$, allowing repeated entries. Put $S=\{1,\ldots,s\}$.

Start the bijective game with label $j$ on $(a_j,b_j)$ for $j\in S$ and all other labels
unused. Each round, player I names a label and clears its pair, if present. Player II must
announce a bijection $f:A\to B$ before I chooses $a\in A$ for the pair $(a,f(a))$. A win
for II requires a local isomorphism initially and after every round, without a round limit.

Player II has a winning strategy from this position if and only if the structures agree
at these tuples on every $C^k$ formula with free variables among $x_1,\ldots,x_s$.
For $s=0$ this is agreement on sentences and play from the empty board. For $s=k$ the first
move necessarily reuses a label. If $|A|\ne|B|$, neither condition holds.

## Depends on

- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)
- [The counting (bijective) $k$-pebble game](../bijective-game.md)

## Proof depends on

- [Matching one-variable extensions of counting types](matching-one-variable-extensions.md)
- [Counting formulas at winning positions](counting-formulas-at-winning-positions.md)

## Expansion

Check both directions against Theorem 2.2 and the paragraph on tuple starts. Identify an
independent proof in the literature that covers parameters and the order of moves.

## Sources

M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic Logic
80(3) (2015), 797–844, arXiv:1204.1990v3, §2, pp. 4–5, Theorem 2.2 and the following
paragraph on tuple starts.
