# Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for primes p ≡ 2, 4, 5, 7 mod 9

Let $\zeta_3$ be a primitive cube root of unity. For a nonzero integer $b$, $E_b$ is the [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $y^2 = x^3 + b$ over $\mathbb{Q}$.

For every prime $p$ with $p \equiv 2, 4, 5$ or $7 \pmod 9$, [Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) over the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) of $\mathbb{Q}(\zeta_3, \sqrt[3]{p})$ is undecidable.

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Hilbert's tenth problem over Q(ζ3, ∛D) is undecidable when exactly one of a Mordell curve and its two cubic twists has positive rank](h10-over-q-zeta3-cube-root-d-from-mordell-cubic-twists.md)

## Expansion

- Prove that $E_{-432 \cdot 9^2}$ has [Mordell–Weil rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) $1$ over $\mathbb{Q}$ (stated without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, proof of Lemma 3.1).
- Prove that for every prime $p \equiv 2, 5 \pmod 9$, the curves $E_{-432 (9p)^2}$ and $E_{-432 (9p^2)^2}$ have Mordell–Weil rank $0$ over $\mathbb{Q}$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, Theorem 1.1 (a), citing Sylvester, Section 2).
- Prove that for every positive integer $d$ and every integer $a \equiv 8 \pmod 9$ coprime to $d$, there are infinitely many primes $\ell \equiv a \pmod{9d}$ such that $E_{-432 \ell^2}$ has positive Mordell–Weil rank over $\mathbb{Q}$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, Theorem 1.1 (c), citing Jha, Majumdar and Sury, Theorem B).
- Prove that for primes $q \equiv 4, 7 \pmod 9$ and $r \equiv 8 \pmod 9$ such that $r$ is not a cube modulo $q$, the curves $E_{-432 (qr)^2}$, $E_{-432 (q r^2)^2}$ and $E_{-432 (q^2 r)^2}$ have Mordell–Weil rank $0$ over $\mathbb{Q}$ (used without proof in Jha, Kundu and Majumdar, *Hilbert's 10th problem via Mordell curves*, arXiv:2412.04253v2, Theorem 1.1 (b)(ii), citing Majumdar and Shingavekar).

## Sources

- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; arXiv:2412.04253v2, https://arxiv.org/abs/2412.04253v2: Theorem 1.1 and Lemma 3.1.
