# Cleve–Gottesman–Lo: threshold quantum secret sharing

Cleve, Gottesman and Lo showed that a threshold scheme sharing an unknown quantum state among $n$ parties, so that any $k$ shares recover it and any $k - 1$ reveal nothing, exists if and only if $n \le 2k - 1$, with pure schemes exactly when $n = 2k - 1$, built from quantum polynomial codes.

**Theorem (Cleve–Gottesman–Lo, 1999).** Let $1 \le k \le n$ and $q \ge 2$, so that the secret space $\mathbb{C}^q$ is nontrivial. A $((k, n))$ quantum threshold scheme is an encoding channel $\mathcal{E} : L(\mathbb{C}^q) \to L(\mathcal{H}_1 \otimes \cdots \otimes \mathcal{H}_n)$ (completely positive and trace-preserving), with finite-dimensional share spaces $\mathcal{H}_i$, such that:

- for every set $S \subseteq [n]$ of $k$ shares there is a decoding channel $\mathcal{D}_S$ with $\mathcal{D}_S \circ \mathrm{tr}_{[n] \setminus S} \circ \mathcal{E} = \mathrm{id}$, applied with an arbitrary reference system;
- for every set $T \subseteq [n]$ of $k - 1$ shares, $\mathrm{tr}_{[n] \setminus T}\, \mathcal{E}(\sigma)$ is the same for all states $\sigma$ on $\mathbb{C}^q$.

The scheme is pure if $\mathcal{E}(\sigma) = V \sigma V^\dagger$ for an isometry $V$. Then:

1. A $((k, n))$ threshold scheme exists if and only if $n \le 2k - 1$.
2. A pure $((k, n))$ threshold scheme exists if and only if $n = 2k - 1$.
3. (Construction.) Let $q$ be a prime with $q > n = 2k - 1$, and let $a_1, \dots, a_n \in \mathbb{F}_q$ be distinct and nonzero. The quantum polynomial code $V$ displayed below is a pure $((k, 2k-1))$ threshold scheme, with each share in $\mathbb{C}^q$.

$$
V|s\rangle = q^{-(k-1)/2} \sum_{f} |f(a_1)\rangle \otimes \cdots \otimes |f(a_n)\rangle, \qquad s \in \mathbb{F}_q,
$$

Here the sum runs over the $q^{k-1}$ polynomials $f \in \mathbb{F}_q[t]$ of degree at most $k - 1$ with $f(0) = s$. For $n < 2k - 1$, discarding (tracing out) $2k - 1 - n$ shares of a $((k, 2k-1))$ scheme gives a $((k, n))$ scheme, which is not pure. A secret of any dimension $q' \ge 2$ is shared by restricting $V$ to a $q'$-dimensional subspace of $\mathbb{C}^q$, for a prime $q$ exceeding both $2k - 1$ and $q'$.

## Expansion

If $n \ge 2k$, two disjoint sets of $k$ shares could each recover an unknown secret, which would clone it and contradict the no-cloning theorem. For a pure scheme, the complement of a set of shares that carries no information about the secret is a set that can recover it; this follows from the Knill–Laflamme erasure conditions. So the complement of any $k - 1$ shares holds at least $k$ shares, forcing $n \ge 2k - 1$, and with part 1, $n = 2k - 1$. For the polynomial code, Lagrange interpolation on distinct points makes any $k$ evaluations determine $f$, and hence $s$, through an invertible linear map. The values of $f$ at any $k - 1$ nonzero points are uniformly distributed for every fixed $s$, as in Shamir's scheme. Quantumly, this means that every set of $k - 1$ positions is erasure-correctable, by Knill–Laflamme. Nonzero evaluation points are essential: a share evaluated at $0$ would hold $f(0) = s$ itself. Tracing out shares keeps recoverability by any $k$ remaining shares and secrecy of any $k - 1$, because these are shares of the $((k, 2k-1))$ scheme.

Key unstated prerequisites needed before this node is ready for formalization:

- The no-cloning theorem for unknown states with an arbitrary reference.
- Erasure correction and the complementarity between correctable sets and sets carrying no information about the code subspace (Knill–Laflamme conditions).
- Quantum Reed–Solomon (polynomial) codes over prime fields, with Lagrange interpolation and the uniformity of $k - 1$ evaluations.

## Depends on

- [No-cloning theorem (linear form)](../../quantum-operations/no-cloning-linear.md)
- [Correctable errors on a quantum code](../../quantum-error-correction/knill-laflamme-conditions/is-correctable.md)

## Proof depends on

- [No-cloning theorem (linear form)](../../quantum-operations/no-cloning-linear.md)
- [Correctable errors on a quantum code](../../quantum-error-correction/knill-laflamme-conditions/is-correctable.md)
- [Shamir threshold secret sharing](../../../ComputerScience/cryptography/signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/shamir-secret-sharing.md)

## Sources

- R. Cleve, D. Gottesman and H.-K. Lo, “How to Share a Quantum Secret”, *Physical Review Letters* 83(3) (1999), 648–651, [doi:10.1103/physrevlett.83.648](https://doi.org/10.1103/physrevlett.83.648) (the threshold theorem $n \le 2k - 1$, the statement that pure threshold schemes have $n = 2k - 1$, and the polynomial-code construction over a prime field with distinct nonzero evaluation points).
