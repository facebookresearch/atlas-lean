# Recursively enumerable sets represented with unknowns ranging over squares and polygonal numbers

Here $\mathbb{N} = \{0, 1, 2, \ldots\}$. Let $\mathcal{A} \subseteq \mathbb{N}$ be any [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set. There is a polynomial $P_4(z_0, z_1, \dots, z_{17})$ with integer coefficients such that, for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $P_4(a, z_1, \dots, z_{17}) = 0$ for some $z_1, \dots, z_{17} \in \square$, where $\square = \{x^2 : x \in \mathbb{Z}\}$ is the set of all integer squares.

Moreover, there are polynomials $P_3(z_0, z_1, \dots, z_{18})$, $P_5(z_0, z_1, \dots, z_{18})$ and $P_8(z_0, z_1, \dots, z_{18})$ with integer coefficients such that, for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $P_3(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Tri}$, if and only if $P_5(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Pen}$, and if and only if $P_8(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Octa}$, where

$$
\mathrm{Tri} = \{T_x : x \in \mathbb{Z}\} = \{x(2x + 1) : x \in \mathbb{Z}\}, \qquad \mathrm{Pen} = \{p_5(x) : x \in \mathbb{Z}\}, \qquad \mathrm{Octa} = \{p_8(x) : x \in \mathbb{Z}\},
$$

with $T_x = x(x + 1)/2$, $p_5(x) = x(3x - 1)/2$ and $p_8(x) = x(3x - 2)$.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Every integer is a difference of two squares or two generalized octagonal numbers, up to a factor of two](integers-as-differences-of-squares-and-octagonal-numbers.md)
- [Positive odd integers as sums of two squares and twice a square, and the octagonal analogue](positive-odd-integers-as-sums-of-squares-and-octagonal-numbers.md)
- [Integers as differences and natural numbers as three-term sums of triangular and pentagonal numbers](integers-and-naturals-as-sums-of-triangular-and-pentagonal-numbers.md)

## Expansion

- Define, for a recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$ and a prime $p$, the polynomial $Q_p(z_0, \dots, z_9)$ with integer coefficients such that the polynomial $P_{\mathcal{A}}(a, f, g, h, k, l, w, x, y, m)$ of (5.8) in the proof of Theorem 1.1 equals $Q_p(a, f, g, h, k, l, w, x^2, y, m)$ (Sun, proof of Theorem 1.6).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$, every prime $p$ and every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $Q_p(a, f, g, h, k, l, ps, x^2, y, m) = 0$ for some integers $f, g, h, k, l, m, s, x, y$ with $m \ge 0$ and $s$ a square (stated without proof in Sun, proof of Theorem 1.6, (6.5)).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$, every prime $p$ with $p \ne 2$ and every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $Q_p(a, f, g, h, k, l, p(8t + 1), x^2, y, m) = 0$ for some integers $f, g, h, k, l, m, t, x, y$ with $m \ge 0$ and $t \in \mathrm{Tri}$ (stated without proof in Sun, proof of Theorem 1.6, (6.6)).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$, every prime $p$ with $p \ne 3$ and every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $Q_p(a, f, g, h, k, l, p(3q + 1), x^2, y, m) = 0$ for some integers $f, g, h, k, l, m, q, x, y$ with $m \ge 0$ and $q \in \mathrm{Octa}$ (stated without proof in Sun, proof of Theorem 1.6, (6.7)).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$, every prime $p$ with $p > 3$ and every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $Q_p(a, f, g, h, k, l, p(24r + 1), x^2, y, m) = 0$ for some integers $f, g, h, k, l, m, r, x, y$ with $m \ge 0$ and $r \in \mathrm{Pen}$ (stated without proof in Sun, proof of Theorem 1.6, (6.8)).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$ and every $a \in \mathcal{A}$, $Q_2(a, f, g, h, k, l, 2s, x^2, y, m) = 0$ for some integers $f, g, h, k, l, s, x, y$ with $s$ a square and some odd $m \ge 0$, and $Q_2(a, f, g, h, k, l, 2(3q + 1), x^2, y, m) = 0$ for some integers $f, g, h, k, l, q, x, y$ with $q \in \mathrm{Octa}$ and some odd $m \ge 0$ (Sun, proof of Theorem 1.6).

## Sources

- Zhi-Wei Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. 64 (2021), no. 2, 281–306, https://doi.org/10.1007/s11425-020-1813-5, arXiv:1704.03504v7, Theorem 1.6 and its proof in Section 6.
