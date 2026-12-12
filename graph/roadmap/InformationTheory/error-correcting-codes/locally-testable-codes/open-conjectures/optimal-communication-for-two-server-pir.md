# Communication complexity of two-server private information retrieval

Is there a perfectly private, perfectly correct one-round 2-server information-theoretic PIR scheme for $n$-bit databases with total communication $(\log n)^{O(1)}$? The cited refereed schemes use $n^{o(1)}$ bits, while lower bounds for general schemes are only of order $\log n$.

A database $x\in\{0,1\}^n$ is replicated on two servers that do not communicate. A one-round 2-server PIR scheme consists of a randomized query algorithm that, on an index $i\in[n]$, outputs queries $(q_1,q_2)\in Q_1\times Q_2$ and a retained state; deterministic answer functions $a_s(x,q_s)\in A_s$ for $s=1,2$; and a reconstruction function of the state and the two answers. It is perfectly correct if reconstruction returns $x_i$ for every $x$, $i$ and choice of coins, and perfectly private if for each $s\in\{1,2\}$ the distribution of $q_s$ does not depend on $i$. Its communication is

$$
\lceil\log_2|Q_1|\rceil+\lceil\log_2|Q_2|\rceil+\lceil\log_2|A_1|\rceil+\lceil\log_2|A_2|\rceil .
$$

Let $C_2(n)$ be the least communication of such a scheme for databases of length $n\ge2$. The question asks whether $C_2(n)=O((\log n)^{c})$ for some constant $c$, that is, whether there are constants $A$ and $c$ with $C_2(n)\le A(\log_2n)^{c}$ for all $n\ge2$; more broadly, it asks for the order of growth of $C_2(n)$. Privacy is information-theoretic: servers are computationally unbounded, and no cryptographic assumption is made.

## What would settle it

A 2-server scheme with polylogarithmic communication settles it positively. A lower bound $C_2(n)\ge(\log n)^{f(n)}$ with $f(n)\to\infty$, valid for all schemes and not only for restricted classes, settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Chor, Goldreich, Kushilevitz and Sudan give $O(n^{1/3})$ communication, and Dvir and Gopi give $n^{O(\sqrt{\log\log n/\log n})}=2^{O(\sqrt{\log n\log\log n})}$. Ball, Podolskii and Prior (arXiv:2612.15483v1, an unrefereed December 2026 preprint) claim $2^{O((\log\log n)^2)}$; as of 2026-12-12, no refereed acceptance is verified, and this page does not rely on it. For restricted schemes there are strong lower bounds: Wehner and de Wolf show that if the user reads only $b$ bits of each $\ell$-bit answer, the queries have length $\Omega\bigl(n/(2^b\sum_{j\le b}\binom{\ell}{j})\bigr)$, and Razborov and Yekhanin prove $\Omega(n^{1/3})$ for bilinear group-based schemes.

## Depends on

- [Private information retrieval schemes](../../../../ComputerScience/cryptography/signatures-and-protocols/private-information-retrieval/pir-schemes.md)

## Proof depends on

None.

## Background

- [Coalition privacy and the indexed model of private information retrieval, as a statement](../../../../ComputerScience/cryptography/signatures-and-protocols/private-information-retrieval/private-information-retrieval.md)

## Sources

- Benny Chor, Oded Goldreich, Eyal Kushilevitz and Madhu Sudan, "Private Information Retrieval", *Journal of the ACM* 45(6) (1998), https://doi.org/10.1145/293347.293350.
- Zeev Dvir and Sivakanth Gopi, "2-Server PIR with Subpolynomial Communication", *Journal of the ACM* 63(4) (2016), https://doi.org/10.1145/2968443 (poses the optimal communication of 2-server PIR as open).
- Stephanie Wehner and Ronald de Wolf, "Improved Lower Bounds for Locally Decodable Codes and Private Information Retrieval", *ICALP 2005*; arXiv:quant-ph/0403140v2, https://arxiv.org/abs/quant-ph/0403140v2.
- Alexander Razborov and Sergey Yekhanin, "An Omega(n^(1/3)) Lower Bound for Bilinear Group Based Private Information Retrieval", *Theory of Computing* 3 (2007), https://doi.org/10.4086/toc.2007.v003a012.
- Marshall Ball, Vladimir Podolskii and Morgan Prior, "Quasipolynomial-size Private Simultaneous Messages, Improved PIR and LDC", arXiv:2612.15483v1 (2026), https://arxiv.org/abs/2612.15483v1 (unrefereed preprint).
