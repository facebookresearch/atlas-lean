# Conservation relations for the archimedean local theta correspondence

Let $F = \mathbb{R}$, and let $U$ be a symplectic space over $\mathbb{R}$, a Hermitian or skew-Hermitian space over $D = \mathbb{C}$ with complex conjugation, or a skew-Hermitian space over the real quaternion algebra $D$ with its main involution. Let $\bar G(U)$, the abelian group $W_U$ of [Witt towers](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md), the sets $\mathrm{Irr}(\bar G(U))$ and genuineness of [occurrence](occurrence-in-enhanced-oscillator-representations.md), the [first occurrence index](first-occurrence-index.md) $n_t(\pi)$ and the infinite cyclic subgroup [$K_U$](cyclic-subgroup-k-u.md) of $W_U$ be as there. Let $d_{D,\epsilon}$ be $4$, $2$ or $1$ according as $U$ is symplectic, Hermitian or skew-Hermitian over $\mathbb{C}$, or quaternionic skew-Hermitian; the $-\epsilon$-Hermitian spaces are then symmetric bilinear, skew-Hermitian or Hermitian over $\mathbb{C}$, or quaternionic Hermitian. For $t \in K_U$ let $|t| \ge 0$ be the integer such that $t$ is $|t|$ times a generator of $K_U$, up to sign.

Let $T \subseteq W_U$ be a coset of $K_U$, and let $\pi \in \mathrm{Irr}(\bar G(U))$ be genuine with respect to one element of $T$, hence with respect to all of them.

1. There are two different elements $t_1, t_2 \in T$ with $n_{t_1}(\pi) + n_{t_2}(\pi) = 2 \dim U + d_{D,\epsilon}$.
2. For all different $t_3, t_4 \in T$,

    $$n_{t_3}(\pi) + n_{t_4}(\pi) \ge 2 \dim U + d_{D,\epsilon}\, |t_3 - t_4|.$$

3. Summing over the two cosets $Q$ of $2K_U$ contained in $T$,

    $$\sum_{Q} \min\{n_t(\pi) : t \in Q\} = 2 \dim U + d_{D,\epsilon}.$$

## Remarks

The source's claims beyond the statement above. When $F = \mathbb{C}$ and $U$ is symplectic, or $F = \mathbb{R}$ and $U$ is quaternionic Hermitian over the real quaternions, $W_U$ consists of two towers, that of the even-dimensional and that of the odd-dimensional enhanced oscillator representations; and for $t \in W_U$ and $\pi \in \mathrm{Irr}(\bar G(U))$ genuine with respect to $t$, $n_t(\pi) \le \dim U$ when $\dim U$ has the parity of the dimensions in $t$, and $n_t(\pi) \le \dim U + 1$ otherwise (§7.2, Case 2, and Theorem 7.3, p. 44).

## Depends on

- [Witt towers of enhanced oscillator representations form an abelian group](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md)
- [Occurrence of a representation in an enhanced oscillator representation](occurrence-in-enhanced-oscillator-representations.md)
- [First occurrence index of a representation in a Witt tower](first-occurrence-index.md)
- [The cyclic subgroup K_U of Witt towers in the archimedean case](cyclic-subgroup-k-u.md)

## Proof depends on

- [Occurrence in the stable range and Kudla's persistence principle](stable-range-occurrence-and-persistence.md)

## Expansion

A good expansion adds, as separate pages, the inputs the source's proof states, with $\pi^\vee$ the contragredient of $\pi$: the bound $n_{t_3}(\pi) + n_{-t_4}(\pi^\vee) \ge 2 \dim U + d_{D,\epsilon}|t_3 - t_4|$ for all different $t_3, t_4 \in T$ (equation (87)); the identity $n_t(\pi) = n_{-t}(\pi^\vee)$ for $t \in T$ (equation (88)); the descriptions of degenerate principal series in Propositions 7.4 and 7.5; and the archimedean counterpart of Proposition 5.6 used in the proof of (84) (p. 46).

## Sources

- B. Sun and C.-B. Zhu, Conservation relations for local theta correspondence, arXiv:1204.2969v3 (2014), <https://arxiv.org/abs/1204.2969v3>; the arXiv listing states that the paper is to appear in J. Amer. Math. Soc. (listing read 2026-12-29): §7.2, Case 3, p. 44, with $d_{D,\epsilon}$ as in equation (4), p. 5; Theorem 7.6 with equations (84) and (85) and the consequence after them, p. 45, and its proof, pp. 45–47.
