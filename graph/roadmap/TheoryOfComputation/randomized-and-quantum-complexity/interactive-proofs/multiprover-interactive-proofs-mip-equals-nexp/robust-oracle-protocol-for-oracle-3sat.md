# Robust oracle protocol for Oracle 3-SAT

Oracle 3-SAT has a probabilistic polynomial-time interactive oracle protocol with perfect completeness and soundness at most $1/3$. An interactive oracle protocol is a two-prover protocol in which one prover may answer adaptively while the second prover is restricted to a fixed function, called the oracle.

## Proof sketch

For an Oracle 3-SAT instance $(B,r,s)$, write $w=(z,b_1,b_2,b_3)$. Lemma 4.3 of Babai–Fortnow–Lund constructs an arithmetization $f$ of $B$ and the integer-coefficient polynomial

$$
g(w,t_1,t_2,t_3)=f(w,t_1,t_2,t_3)^2+\bigl(t_1(t_1-1)\bigr)^2
$$

such that a function $A:\{0,1\}^s\to\mathbb Q$ is a Boolean satisfying oracle exactly when

$$
\sum_{w\in\{0,1\}^{r+3s}}g\bigl(w,A(b_1),A(b_2),A(b_3)\bigr)=0.
$$

The oracle supplies a function $A:I^s\to\mathbb Z$ that purports to be the multilinear extension of such an assignment. In Phase One, the verifier runs the Babai–Fortnow–Lund multilinearity test on $A$. In Phase Two, it applies the interactive-oracle version of sum-check from Lemma 3.5 to

$$
h(w)=g\bigl(w,A(b_1),A(b_2),A(b_3)\bigr).
$$

The final test makes exactly the three direct oracle queries $A(b_1)$, $A(b_2)$ and $A(b_3)$.

A satisfying Boolean oracle and the honest prover make both phases accept with probability one. For soundness, fix $\delta\le 1/4$ and $k\ge4$, with the query domain chosen as in Section 4.5. If a prover–oracle pair wins with probability greater than $\delta+1/k$, apart from the arbitrarily small error of Phase One, then Phase One gives a multilinear $A'$ that $\delta/3$-approximates $A$. The corresponding polynomial $h'$ $\delta$-approximates $h$, so Lemma 3.5(ii) forces the displayed zero-sum identity to hold with $A'$ in place of $A$. Because the summands are squares over the rationals, every summand vanishes; the second square makes $A'$ Boolean on the Boolean cube, and the first makes it satisfy $B$. Choosing the parameters and repeating the protocol reduces soundness to at most $1/3$ without changing perfect completeness.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)

## Proof depends on

- [The sum-check protocol](../the-sum-check-protocol.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Section 3.3, Lemma 3.5, Lemma 4.3, Theorem 4.6, and Section 4.5, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
