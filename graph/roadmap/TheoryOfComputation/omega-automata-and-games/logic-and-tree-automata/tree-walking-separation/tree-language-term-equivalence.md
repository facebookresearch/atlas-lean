# Equivalence of terms in a tree language

Let $L$ be a language of finite ordered trees over a ranked alphabet $\Sigma$. Two $n$-port terms $p,q$ over $\Sigma$ are *$L$-equivalent* when, for every one-port term $C$ and every list of ground $\Sigma$-trees $u_1,\ldots,u_n$,

$$
C\bigl(p(u_1,\ldots,u_n)\bigr)\in L
\quad\Longleftrightarrow\quad
C\bigl(q(u_1,\ldots,u_n)\bigr)\in L.
$$

Thus both the trees put into the ports and the context surrounding the filled term are arbitrary. The one-port term may be just the port; the filling trees may be single leaves.

## Depends on

- [Ranked tree terms and their ports](ranked-tree-terms-with-ports.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, definition immediately preceding Lemma 3.2.
