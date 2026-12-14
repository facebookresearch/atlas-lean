# Sacks jump theorem

The jumps of computably enumerable degrees are exactly the degrees that are computably enumerable relative to the halting problem and lie above it.

**Theorem (Sacks, 1963).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. For a degree $\mathbf{a}$ let $\mathbf{a}'$ be its jump. A degree $\mathbf{b}$ equals $\mathbf{a}'$ for some c.e. degree $\mathbf{a}$ if and only if $\mathbf{0}' \le \mathbf{b}$ and $\mathbf{b}$ contains a set that is c.e. relative to $K$.

## Expansion

The forward direction holds because the jump of any c.e. set $A$ is c.e. relative to $A \oplus K$, hence relative to $K$, and $A' \ge_T K$. For the converse, given $B \ge_T K$ c.e. in $K$, one builds a c.e. set $A$ with $A' \equiv_T B$: code $B$ into $A'$ by thick subsets (the $e$-th column of $A$ is cofinite iff $e \in B$, using a $\Sigma^0_2$ approximation of $B$), and make $A'$ computable from $B$ by preserving computations $\Phi_e^A(e)$ with restraints whose eventual values $B$ can compute. This is an infinite-injury argument using the thickness lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- The Turing jump and sets c.e. in an oracle
- Thick subsets and the thickness lemma
- Infinite-injury priority constructions

## Depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../post-jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../post-jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Sources

- G. E. Sacks, "Recursive enumerability and the jump operator", *Transactions of the American Mathematical Society* 108 (1963), 223–239, [https://doi.org/10.1090/S0002-9947-1963-0155747-3](https://doi.org/10.1090/S0002-9947-1963-0155747-3) (main theorem).
