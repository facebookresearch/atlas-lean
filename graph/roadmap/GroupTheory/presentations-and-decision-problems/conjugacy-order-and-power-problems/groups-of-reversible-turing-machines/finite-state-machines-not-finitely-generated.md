# Tape-preserving reversible machines on at least two symbols are not finitely generated

Let $d,k\ge 1$ and $n\ge 2$ be integers. Take all tapes $x:\mathbb Z^d\to\{0,\ldots,n-1\}$, a head at any site in $\mathbb Z^d$ and a state in $\{1,\ldots,k\}$. A tape-preserving machine reads the state and a pattern in a fixed finite window relative to the head. It updates the state and translates the head by a vector determined by these inputs, without changing the tape. Require an inverse of the same form.

The group $\mathrm{RFA}(\mathbb Z^d,n,k)$ of all such maps under composition has no finite generating set. In other words, no finite list of these maps and their inverses gives all of them by composition.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Finite State Machines](reversible-finite-state-automata.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [The two machine models are isomorphic for a nontrivial full shift](moving-head-and-moving-tape-isomorphism.md)
- [Independent parities on finitely many periodic tape spaces](finite-state-periodic-parity.md)

## Expansion

Check Theorem 3.5 against the source, in particular the passage between moving-head and centered machines. Isolate the bound on the number of independent signs obtainable from a fixed finite generating set.

## Sources

- S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118, Theorem 3.5 and its proof (pp. 16–17), Definition 3.3 (p. 16) and Corollary 2.18 (p. 13).
