# Robust oblivious amplitude amplification

If $\sin(\pi/2n)\,W$ is $\varepsilon$-close to the projection $\widetilde{\Pi} U$ of a unitary on $\operatorname{img}\Pi$, singular value transformation builds a unitary $\tilde U$ whose projection is $2n\varepsilon$-close to $W$.

Let $n \ge 1$ be odd, let $\varepsilon > 0$, let $U$ be a unitary, let $\Pi$ and $\widetilde{\Pi}$ be orthogonal projectors, and let $W : \operatorname{img}\Pi \to \operatorname{img}\widetilde{\Pi}$ be an isometry such that

$$
\Bigl\|\sin\Bigl(\frac{\pi}{2n}\Bigr) W|\psi\rangle - \widetilde{\Pi}\, U|\psi\rangle\Bigr\| \le \varepsilon \qquad \text{for all } |\psi\rangle \in \operatorname{img}\Pi.
$$

(Gilyén–Su–Low–Wiebe 2019, full version arXiv:1806.01838v1, Theorem 28) There is a unitary $\tilde U$ such that

$$
\bigl\|W|\psi\rangle - \widetilde{\Pi}\, \tilde U|\psi\rangle\bigr\| \le 2n\varepsilon \qquad \text{for all } |\psi\rangle \in \operatorname{img}\Pi,
$$

and $\tilde U$ uses a single ancilla qubit, $n$ uses of $U$ and $U^\dagger$, $n$ uses each of the $\mathrm{C}_\Pi\mathrm{NOT}$ and $\mathrm{C}_{\widetilde\Pi}\mathrm{NOT}$ gates, and $n$ single-qubit gates.

## Proof sketch

For $\varepsilon = 0$, singular value transformation by the Chebyshev polynomial $T_n$ maps $\sin(\pi/2n)$ to $T_n(\sin(\pi/2n)) = \pm 1$; for $\varepsilon > 0$, bound the perturbation of $T_n$ on the singular values.

## Depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Proof depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 28). <https://doi.org/10.1145/3313276.3316366>
