# Robust oracle protocol for Oracle 3-SAT

Oracle 3-SAT has a probabilistic polynomial-time interactive oracle protocol with perfect completeness and soundness at most $1/3$. An interactive oracle protocol is a two-prover protocol in which one prover may answer adaptively while the second prover is restricted to a fixed function, called the oracle.

## Proof sketch

Fix a sufficiently large finite prime field $\mathbb F$. For an Oracle 3-SAT instance $\psi$, the oracle supplies a function $\pi:\mathbb F^m\to\mathbb F$ that purports to be the multilinear extension of a satisfying Boolean oracle. In Phase One, the verifier applies the Babai–Fortnow–Lund multilinearity test. Its soundness gives a multilinear polynomial $A'$ that differs from $\pi$ on at most an $\eta$ fraction of $\mathbb F^m$.

BFL Lemma 7.1 reduces correctness of $A'$ to two vanishing conditions on the Boolean cube. First, the arithmetized clause-violation polynomial must vanish:

$$
P_\psi\bigl(z,i_1,i_2,i_3,A'(i_1),A'(i_2),A'(i_3)\bigr)=0.
$$

Second, the oracle must be Boolean:

$$
A'(i)\bigl(1-A'(i)\bigr)=0.
$$

For independent uniform points $\alpha$ and $\beta$ of the appropriate dimensions, multiply these polynomials by the random multilinear Lagrange weights $e_\alpha$ and $e_\beta$. Each universal vanishing condition then reduces, with Schwartz–Zippel error, to one zero-sum identity over a Boolean cube. The verifier runs the finite-field sum-check protocol on both identities, using $\pi$ in place of $A'$. The final check of the clause identity makes the three direct oracle queries $\pi(i_1)$, $\pi(i_2)$ and $\pi(i_3)$; the final check of the Boolean identity makes the direct query $\pi(i)$.

A satisfying Boolean oracle and an honest prover pass every check. For soundness, each final query point is uniform in $\mathbb F^m$. Thus the probability that any clause query disagrees with $A'$ is at most $3\eta$, and the corresponding probability for the Boolean query is at most $\eta$. Conditioned on agreement, sum-check soundness forces the two random-weight identities for $A'$. If $A'$ is not a Boolean satisfying oracle, at least one of the two cube polynomials is nonzero, and its random-weight reduction rejects except with its Schwartz–Zippel error. Taking the field large enough and the multilinearity parameters small enough, then repeating independently, gives soundness at most $1/3$ while preserving perfect completeness.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)

## Proof depends on

- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [The sum-check protocol](../the-sum-check-protocol.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Section 3.3, Section 4.5, Lemma 7.1, and Section 7.1, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
