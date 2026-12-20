# A cover gives a short union construction

In the block construction for a bounded Set Cover instance $([n],\mathcal S)$, let $A$ be the target and suppose the resulting family $\mathcal B_{\mathcal S}$ consists of nonempty sets, as required for an MDCP instance. If $\operatorname{cover}([n],\mathcal S)=\ell$, then $D(A\mid\mathcal B_{\mathcal S})\le\ell$.

## Proof sketch

Choose a minimum cover $S_1,\ldots,S_\ell$. Each $W_{S_j}$ contains just the pieces of $A$ indexed by $S_j$. Since the indices cover $[n]$, the union of these generators is $A$. This uses at most $\ell$ unions, and if a single generator is the target no operation is needed.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)
- [Discrete complexity of a set](discrete-complexity-of-a-set.md)
- [Block generators indexed by a set system](cover-indexed-block-generators.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Lemma 10 and its proof, p. 22:16.
