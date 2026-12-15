# Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for density one of the primes p ≡ 8 mod 9

Let $\zeta_3$ be a primitive cube root of unity, and let $\mathcal{P}_8$ be the set of primes $p \equiv 8 \pmod 9$. For a nonzero integer $b$, $E_b$ is the [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $y^2 = x^3 + b$ over $\mathbb{Q}$.

The set of $p \in \mathcal{P}_8$ such that [Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) over the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) of $\mathbb{Q}(\zeta_3, \sqrt[3]{p})$ is undecidable has [natural density](../../additive-number-theory/natural-and-logarithmic-density/has-density.md) $1$ in $\mathcal{P}_8$:

$$
\lim_{X \to \infty} \frac{\#\{p \le X : p \in \mathcal{P}_8,\ \text{Hilbert's tenth problem over the ring of integers of } \mathbb{Q}(\zeta_3, \sqrt[3]{p}) \text{ is undecidable}\}}{\#\{p \le X : p \in \mathcal{P}_8\}} = 1 .
$$

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)

## Proof depends on

- [Hilbert's tenth problem over Q(ζ3, ∛D) is undecidable when exactly one of a Mordell curve and its two cubic twists has positive rank](h10-over-q-zeta3-cube-root-d-from-mordell-cubic-twists.md)

## Expansion

- Define the set $S$ of primes $\ell \equiv 4, 7 \pmod 9$ such that $3$ is not a cube modulo $\ell$ (Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, proof of Lemma 3.2).
- Prove that $S$ is infinite (stated without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, proof of Lemma 3.2).
- Prove that for every $\ell \in S$, the curve $E_{-432 \ell^2}$ has positive [Mordell–Weil rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $\mathbb{Q}$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, Theorem 1.1 (b)(i), citing Dasgupta and Voight).
- Prove that for primes $q \equiv 4, 7 \pmod 9$ and $r \equiv 8 \pmod 9$ such that $r$ is not a cube modulo $q$, the curves $E_{-432 (qr)^2}$, $E_{-432 (q r^2)^2}$ and $E_{-432 (q^2 r)^2}$ have Mordell–Weil rank $0$ over $\mathbb{Q}$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, Theorem 1.1 (b)(ii), citing Majumdar and Shingavekar).
- Prove that for distinct primes $\ell_1, \dots, \ell_{k+1} \equiv 1 \pmod 3$, the primes $p \in \mathcal{P}_8$ that are cubes modulo $\ell_1, \dots, \ell_k$ and not a cube modulo $\ell_{k+1}$ have natural density $(1/3)^k \cdot (2/3)$ in $\mathcal{P}_8$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, proof of Lemma 3.2).

## Sources

- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; arXiv:2412.04253v2, https://arxiv.org/abs/2412.04253v2: Theorem 1.1 and Lemma 3.2.
