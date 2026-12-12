# Block generators indexed by a set system

Let $([n],\mathcal S)$ be a bounded Set Cover instance with $n=2^b$, $b\ge 1$. Partition the cube $V=\{0,1\}^{3b}$ into $n$ sets $V_i$ of size $n^2$. Given $A\subseteq V$, put $A_i=A\cap V_i$ and let $\mathcal F$ be the family of coordinate sets $\{v\in V:v_j=1\}$, $1\le j\le 3b$. The set attached to $S\in\mathcal S$ and the resulting family are

$$
W_S=\bigcup_{i\in S} A_i,\qquad
\mathcal B_{\mathcal S}=\mathcal F\cup\{W_S:S\in\mathcal S\}.
$$

Thus the generator for $S$ includes the points of the target in the selected blocks, not every point of those blocks.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §3.2, pp. 22:15–16, construction immediately before Lemma 10.
