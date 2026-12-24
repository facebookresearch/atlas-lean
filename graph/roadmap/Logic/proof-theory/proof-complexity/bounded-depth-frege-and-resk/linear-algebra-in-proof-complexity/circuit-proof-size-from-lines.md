# Bounding $\mathbb P_c$ proof size by the number of lines

For every field $\mathbb F$ and every set $V$ of variables there is a polynomial $q\in\mathbb N[x,y]$ with the following property. Let $s\in\mathbb N$ and let $F,G$ be [arithmetic circuits](circuit-proofs.md) over $\mathbb F$ in variables from $V$, each with at most $s$ nodes. For every $\mathbb P_c(\mathbb F)$ proof of $F=G$ with $k$ lines there is a $\mathbb P_c(\mathbb F)$ proof of the same equation of size at most $q(s,k)$.

Here $k$ counts equations. Size counts the nodes on both sides of every line, summed over the proof. The bound $s$ is on the two circuits in the last equation, not on intermediate circuits.

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, Proposition 2(ii), p. 7) (not read; unverified)][hrubes2015short]. The bound here is an upper bound with natural-number coefficients for each field and variable set.

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
