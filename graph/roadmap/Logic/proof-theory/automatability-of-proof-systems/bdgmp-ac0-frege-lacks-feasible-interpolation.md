# Bonet–Domingo–Gavaldà–Maciel–Pitassi: bounded-depth Frege lacks feasible interpolation under exponential Diffie–Hellman hardness

Here bounded-depth Frege is $\mathrm{AC}^0$-Frege: proofs of size polynomial in the proved sequent in which every formula has depth at most a fixed constant (as in Bonet, Domingo, Gavaldà, Maciel, and Pitassi 2004, Section 3, Definitions 3.2–3.3, p. 54). The *Diffie–Hellman function* on inputs of bit-length $m$ takes $m$-bit integers $P$, $g \in \mathbb{Z}_P^*$, $X = g^a \bmod P$, and $Y = g^b \bmod P$, and outputs the secret key $g^{ab} \bmod P$.

**Theorem.** Suppose there exists a constant $\delta > 0$ such that the Diffie–Hellman function on inputs of bit-length $m$ cannot be computed by any family of Boolean circuits of size less than $2^{m^\delta}$ (for all sufficiently large $m$). Then $\mathrm{AC}^0$-Frege does not admit [feasible interpolation](feasible-interpolation.md).

## Remarks

The source's claims beyond the statement above.

- *Non-automatizability (corollary).* Under the same Diffie–Hellman hardness assumption, Bonet et al. (2004, Abstract, p. 47, and Section 1.1, p. 49) conclude that bounded-depth Frege is not automatizable, citing Bonet–Pitassi–Raz (2000, Theorem 1.1, p. 1941), which proves that a proof system without feasible interpolation is not automatizable (using substitution of a satisfying assignment into a joint refutation; see [automatability implies feasible interpolation](automatability-implies-interpolation.md)).
- *Systems polynomially simulating bounded-depth Frege.* Every proof system that polynomially simulates bounded-depth Frege, such as Frege, Extended Frege, or Substitution Frege, also lacks feasible interpolation under the same assumption (Bonet et al. 2004, Section 1.2, p. 50).
- *Strength of the hypothesis and factoring Blum integers.* The circuit-size lower bound $2^{m^\delta}$ is stronger than the polynomial-size circuit lower bound assumed for $\mathrm{TC}^0$-Frege in [Bonet–Pitassi–Raz](bpr-frege-non-automatable.md) (Bonet et al. 2004, Section 1.2, p. 50). The source also states that computing the Diffie–Hellman function is at least as hard as factoring Blum integers, citing E. Biham, D. Boneh, and O. Reingold (1999) (not read; unverified), K. McCurley (1988) (not read; unverified), and Z. Shmuely (1985) (not read; unverified) (Bonet et al. 2004, Section 1.2, p. 50, and Section 2, p. 52).
- *Quasipolynomial feasible interpolation.* The source notes that feasible interpolation is defined here in terms of polynomial-size circuits and leaves open whether bounded-depth Frege admits a quasipolynomial-size version of feasible interpolation (Bonet et al. 2004, Section 1.2, p. 51).

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [Bounded-depth Frege proofs](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Polynomial-size TC$^0$-Frege refutations of the split Diffie–Hellman formulas](tc0-frege-refutations-of-diffie-hellman-formulas.md): applied at bit-length $m = (\log n)^k$ with $k > 1/\delta$ to obtain $\mathrm{TC}^0$-Frege refutations of $\mathrm{DH}_m$ of size polynomial in $m$, so that all threshold and parity connectives have fan-in $\operatorname{polylog} n$ (Bonet et al. 2004, proof of Theorem 7.1, p. 65).
- [AC$^0$-Frege simulation of TC$^0$-Frege proofs with polylogarithmic fan-in](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0-frege-simulates-polylog-fanin-tc0-frege.md): applied to the $\mathrm{TC}^0$-Frege refutation of $\mathrm{DH}_m$ to obtain an $\mathrm{AC}^0$-Frege refutation of size polynomial in $n$ for any $\mathrm{AC}^0$ translation of $\mathrm{DH}_m$, which has the same interpolation functions as $\mathrm{DH}_m$ (Bonet et al. 2004, Theorem 6.1, p. 59, and proof of Theorem 7.1, p. 65).

## Sources

- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, ["Non-automatizability of bounded-depth Frege proofs"](https://www.cs.upc.edu/~bonet/revistas/computational_complexity2.pdf), *Computational Complexity* 13 (2004), 47–68, doi:10.1007/s00037-004-0183-5 (author's copy of the published article): Abstract, p. 47, and Section 1, pp. 48–51 (feasible interpolation, automatizability, hypothesis strength, systems polynomially simulating bounded-depth Frege, and quasipolynomial open question); Section 2, pp. 51–52 (Diffie–Hellman key exchange and bit recovery); Section 3, Definitions 3.2–3.3, p. 54 ($\mathrm{TC}^0$-Frege and $\mathrm{AC}^0$-Frege proof families); Section 6, Theorem 6.1, p. 59; Section 7, Theorem 7.1 and proof, p. 65. Note that Theorem 7.1 is stated for the Section 3 $\mathrm{AC}^0$-Frege sequent calculus (described on [AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0-translation-of-polylog-fanin-tc0-formulas.md)) rather than the PK and refutation presentations of [Bounded-depth Frege proofs](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md), and that the statement above makes explicit that the circuit-size lower bound holds for all sufficiently large bit-lengths $m$.
- M. L. Bonet, T. Pitassi, R. Raz, ["On interpolation and automatization for Frege systems"](https://www.cs.upc.edu/~bonet/revistas/siam3.pdf), *SIAM Journal on Computing* 29(6) (2000), 1939–1967, doi:10.1137/S0097539798353230 (author's copy of the published article): Section 1.1, Theorem 1.1 and proof, p. 1941 (a proof system without feasible interpolation is not automatizable).
