# Recursively enumerable sets represented with unknowns ranging over squares and polygonal numbers

Here $\mathbb{N} = \{0, 1, 2, \ldots\}$. Let $\mathcal{A} \subseteq \mathbb{N}$ be any recursively enumerable set. There is a polynomial $P_4(z_0, z_1, \dots, z_{17})$ with integer coefficients such that, for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $P_4(a, z_1, \dots, z_{17}) = 0$ for some $z_1, \dots, z_{17} \in \square$, where $\square = \{x^2 : x \in \mathbb{Z}\}$ is the set of all integer squares.

Moreover, there are polynomials $P_3(z_0, z_1, \dots, z_{18})$, $P_5(z_0, z_1, \dots, z_{18})$ and $P_8(z_0, z_1, \dots, z_{18})$ with integer coefficients such that, for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $P_3(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Tri}$, if and only if $P_5(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Pen}$, and if and only if $P_8(a, z_1, \dots, z_{18}) = 0$ for some $z_1, \dots, z_{18} \in \mathrm{Octa}$, where

$$
\mathrm{Tri} = \{T_x : x \in \mathbb{Z}\} = \{x(2x + 1) : x \in \mathbb{Z}\}, \qquad \mathrm{Pen} = \{p_5(x) : x \in \mathbb{Z}\}, \qquad \mathrm{Octa} = \{p_8(x) : x \in \mathbb{Z}\},
$$

with $T_x = x(x + 1)/2$, $p_5(x) = x(3x - 1)/2$ and $p_8(x) = x(3x - 2)$.

## Depends on

- [Polygonal numbers](../../quadratic-forms-sums-of-squares/waring-figurate/polygonal-numbers/polygonal-number.md)

## Proof depends on

- [Every integer is a difference of two squares or two generalized octagonal numbers, up to a factor of two](integers-as-differences-of-squares-and-octagonal-numbers.md)
- [Positive odd integers as sums of two squares and twice a square, and the octagonal analogue](positive-odd-integers-as-sums-of-squares-and-octagonal-numbers.md)
- [Integers as differences and natural numbers as three-term sums of triangular and pentagonal numbers](integers-and-naturals-as-sums-of-triangular-and-pentagonal-numbers.md)

## Expansion

Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$ the proof of Theorem 1.1(i) constructs the polynomial $P_{\mathcal{A}}$ of (5.8), rewritten as $Q_p$ in the proof of Theorem 1.6 (proof of Theorem 1.1(i)).

Prove that condition (3.4) of Theorem 3.1 holds (Theorem 3.1).

Prove that condition (4.9) of Theorem 4.1 holds (Theorem 4.1).

Prove that Remark 5.1 holds (Remark 5.1).

## Sources

- Zhi-Wei Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. 64 (2021), no. 2, 281–306, https://doi.org/10.1007/s11425-020-1813-5, read in the copy arXiv:1704.03504v7: the statement is Theorem 1.6 there and its proof is in Section 6.
