# Recovering a cover from a construction of a critical target

The soundness direction in the block reduction asks for a cover of size at most $2\ell$ from a shortest construction of length $\ell$ of a critical target $A$. Here the set system covers $[n]$, its sets have size at most a fixed $r$, and the starting family consists of the coordinate sets and the sets $W_S=\bigcup_{i\in S}(A\cap V_i)$.

The proof in Lemma 11 first identifies the generator operands used by the construction. It then substitutes block pieces for these generators and uses criticality to rule out a missing index. An expansion should account for the cost of substitution, the case of returning a generator without an operation, and the large-$n$ threshold for fixed $r$.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)
- [Discrete complexity of a set](discrete-complexity-of-a-set.md)
- [Block generators indexed by a set system](cover-indexed-block-generators.md)
- [Critical targets in the block construction](critical-block-targets.md)

## Proof depends on

- [Generator operands in a set construction](generator-operands-in-a-construction.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §3.2, Lemma 11 and Claim 12, p. 22:16.
