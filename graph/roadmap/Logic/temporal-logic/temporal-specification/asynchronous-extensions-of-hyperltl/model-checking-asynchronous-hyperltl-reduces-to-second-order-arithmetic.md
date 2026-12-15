# Model checking asynchronous HyperLTL reduces to truth in second-order arithmetic

There is a polynomial-time translation mapping each pair $(\mathcal T, \varphi)$ of a finite transition system $\mathcal T$ and a sentence $\varphi$ of [asynchronous HyperLTL](asynchronous-hyperltl.md) to a sentence $\varphi'$ of second-order arithmetic such that $\mathcal T \models \varphi$ if and only if $(\mathbb N, +, \cdot, <, \in) \models \varphi'$.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

None.

## Expansion

- Define truth in second-order arithmetic: whether a sentence with first-order quantifiers over natural numbers and second-order quantifiers over sets of natural numbers holds in $(\mathbb N, +, \cdot, <, \in)$ (Regaud and Zimmermann, Section 2.2).
- Prove that Cantor's pairing function $\mathrm{pair}(i, j) = \frac12 (i + j)(i + j + 1) + j$ is a bijection $\mathbb N \times \mathbb N \to \mathbb N$ definable in first-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that for a fixed bijection $h$ from the propositions to $\mathbb N$, from every finite transition system $\mathcal T$ one can compute in polynomial time a formula $\alpha_{\mathrm{trc}}(X)$ of second-order arithmetic that holds exactly when $X = \{\mathrm{pair}(i, h(p)) : p \in \sigma(i)\}$ for a trace $\sigma$ of $\mathcal T$ (used without proof in Regaud and Zimmermann, proof of Theorem 4, citing Frenkel, Regaud and Zimmermann).
- Prove that for a fixed bijection $g$ from the trace variables to $\mathbb N$, the sets $\{\mathrm{pair}(g(x), n) : x \in \mathrm{Dom}(\Pi), n \in S_{\Pi(x)}\}$ encoding trace assignments $\Pi$ into traces of $\mathcal T$, where $S_\sigma$ encodes the trace $\sigma$ as above, and the set encoding the empty trace assignment are definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that the sets $\{\mathrm{pair}(g(x), \Pi_{po}(x)) : x \in \mathrm{Dom}(\Pi_{po})\}$ encoding pointer assignments $\Pi_{po}$, and the set encoding the initial pointer assignment, are definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that the sets $\{\mathrm{pair}(i, g(x)) : x \in t(i)\}$ encoding the trajectories $t$ of a formula are definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that on these encodings, looking up whether a proposition holds on the trace of a variable at its current position is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that on these encodings, updating a trace assignment at one variable is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that on these encodings, applying the forward operator $k$ times to a pointer assignment along a trajectory from position $i$ is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, doi:10.4204/EPTCS.454.13; read as arXiv:2606.06091v2, <https://arxiv.org/abs/2606.06091v2>: Section 2.2 and the upper-bound part of the proof of Theorem 4.
