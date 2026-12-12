# Binomial bosonic codes and exact photon-loss recovery

For integers $L, G, D \ge 0$ with $S = L + G$ and $N = \max(L, G, 2D)$, the finite-Fock binomial codewords $|W_\sigma\rangle = \frac{1}{\sqrt{2^{N}}} \sum_{p \equiv \sigma \pmod 2} \sqrt{\binom{N+1}{p}}\,|p(S+1)\rangle$ ($\sigma \in \{0, 1\}$) satisfy the exact Knill–Laflamme conditions for the error set $\{I, a, \dots, a^L, a^\dagger, \dots, (a^\dagger)^G, \hat{n}, \dots, \hat{n}^D\}$.

Let $L, G, D \ge 0$ be integers with $L + G + D \ge 1$, set spacing $S = L + G$ and binomial order $N = \max(L, G, 2D) \ge 1$, and define the two orthonormal finite-energy codewords in the Fock basis of a single bosonic mode:

$$
|W_0\rangle = \frac{1}{\sqrt{2^N}} \sum_{\substack{0 \le p \le N+1 \\ p \text{ even}}} \sqrt{\binom{N+1}{p}}\,|p(S+1)\rangle, \qquad |W_1\rangle = \frac{1}{\sqrt{2^N}} \sum_{\substack{0 \le p \le N+1 \\ p \text{ odd}}} \sqrt{\binom{N+1}{p}}\,|p(S+1)\rangle.
$$

For the simplest single-photon-loss code ($L = 1$, $G = D = 0$, $S = 1$, $N = 1$), $|W_0\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |4\rangle)$ and $|W_1\rangle = |2\rangle$.

(Michael et al. 2016) For every choice of $L, G, D \ge 0$ with $S = L + G$ and $N = \max(L, G, 2D)$:

**(1)** For all integers $0 \le k \le N$, the $k$-th photon-number moments of $|W_0\rangle$ and $|W_1\rangle$ are identical: $\langle W_0 | \hat{n}^k | W_0 \rangle = \langle W_1 | \hat{n}^k | W_1 \rangle$.

**(2)** For all pairs of errors $E_a, E_b$ from $\mathcal{E} = \{a^\ell : 0 \le \ell \le L\} \cup \{(a^\dagger)^g : 0 \le g \le G\} \cup \{\hat{n}^d : 0 \le d \le D\}$, the exact Knill–Laflamme conditions hold:

$$
\langle W_0 | E_a^\dagger E_b | W_1 \rangle = 0, \qquad \langle W_0 | E_a^\dagger E_b | W_0 \rangle = \langle W_1 | E_a^\dagger E_b | W_1 \rangle.
$$

Hence $\mathcal{E}$ is exactly correctable on $\operatorname{span}\{|W_0\rangle, |W_1\rangle\}$ with maximum Fock occupation $(N+1)(S+1)$.

## Proof sketch

Because $\sum_{p \text{ even}} \binom{N+1}{p} = \sum_{p \text{ odd}} \binom{N+1}{p} = 2^N$, both codewords have unit norm and disjoint Fock supports spaced by $S + 1 = L + G + 1$. Since any $E_a^\dagger E_b$ changes photon number by at most $L + G = S < S + 1$, every error product with nonzero net photon-number shift maps both $|W_0\rangle$ and $|W_1\rangle$ into orthogonal Fock sectors, annihilating both diagonal and off-diagonal matrix elements. When $E_a^\dagger E_b$ preserves photon number, it is a polynomial in $\hat{n}$ of degree at most $\max(L, G, 2D) = N$. The binomial identity $\sum_{p=0}^{N+1} (-1)^p \binom{N+1}{p} p^k = 0$ for all $0 \le k \le N$ (the $(N+1)$-st finite difference of any polynomial of degree at most $N$ vanishes) proves that $\langle W_0 | \hat{n}^k | W_0 \rangle - \langle W_1 | \hat{n}^k | W_1 \rangle = 0$ for every $0 \le k \le N$, establishing the Knill–Laflamme conditions identically.

## Expansion

Statement prerequisites:

- [The Knill–Laflamme conditions](../knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)

Proof prerequisites:

- [The Knill–Laflamme conditions](../knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)
- [Orthonormality of harmonic oscillator eigenstates](../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Sources

- M. H. Michael, M. Silveri, R. T. Brierley, V. V. Albert, J. Salmilehto, L. Jiang and S. M. Girvin, *New class of quantum error-correcting codes for a bosonic mode*, Phys. Rev. X 6 (2016), 031006, Section II, equations (5)–(10) and Table I. <https://doi.org/10.1103/PhysRevX.6.031006>
