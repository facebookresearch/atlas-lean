# Counting formulas at winning positions

Fix an integer $k\ge 1$ and finite structures $\mathcal A,\mathcal B$ with nonempty domains
$A,B$ over the same relational signature. Use the names $x_1,\ldots,x_k$ for both free
and bound variables. In $C^k$ one may use equality and the quantifier $\exists^{\ge n}x_i$
for each integer $n\ge 0$, counting distinct witnesses.

Let $S\subseteq\{1,\ldots,k\}$ and give each $j\in S$ values $a_j\in A$ and $b_j\in B$.
Values may repeat. Agreement at these assignments means that every $C^k$ formula whose free
names lie among the $x_j$ for $j\in S$ has the same truth value in the two structures.

Start the bijective game with label $j$ on $(a_j,b_j)$ for $j\in S$ and all other labels
unused. Each round, player I names a label and clears its pair, if present. Player II must
announce a bijection $f:A\to B$ before I chooses $a\in A$ for the pair $(a,f(a))$. A win
for II requires a local isomorphism initially and after every round, without a round limit.

If player II has a winning strategy from this position then the two assignments agree.
This includes rebinding a name whose label is already on the board.

## Depends on

- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)
- [The counting (bijective) $k$-pebble game](../bijective-game.md)

## Proof depends on

- Induction on formulas and preservation of the sizes of finite sets by a bijection.

## Expansion

Compare the implication with Theorem 2.2 and the tuple convention following it. Check
quantification over a name already assigned and the threshold $n=0$.

## Sources

M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic Logic
80(3) (2015), 797–844, arXiv:1204.1990v3, §2, pp. 4–5, Theorem 2.2 and the following
paragraph on tuple starts.
