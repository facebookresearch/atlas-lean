# Bonet–Pitassi–Raz: Frege and TC$^0$-Frege lack feasible interpolation unless Blum integers are easy to factor

A Blum integer is a product $p_1 p_2$ of primes with $p_1 \equiv p_2 \equiv 3 \pmod 4$.

**Theorem.** Unless the factoring of Blum integers is computable by polynomial-size circuits, neither Frege systems nor $\mathrm{TC}^0$-Frege admit [feasible interpolation](feasible-interpolation.md).

## Proof sketch

The formulas encode the Diffie–Hellman key exchange modulo a number $P$ as an unsatisfiable split formula $DH_n$:
- the shared variables hold the public data $P, g, X, Y$, together with auxiliary values that are computable from them, such as $g^{2^i} \bmod P$;
- the two parts assert that the least significant bit of the exchanged secret key is $0$, respectively $1$.

$\mathrm{TC}^0$-Frege proves the uniqueness of the key, and with it the unsatisfiability of $DH_n$, in polynomial size. This is because the needed arithmetic (iterated addition and multiplication, modular arithmetic and the Chinese remainder theorem) has polynomial-size $\mathrm{TC}^0$-Frege proofs.

An interpolation function computes that bit of the secret key from the public data, and the same holds for every other bit. So feasible interpolation would break the Diffie–Hellman scheme with polynomial-size circuits. For a Blum integer $P$, this would factor $P$, by a reduction of Biham, Boneh and Reingold. Frege p-simulates $\mathrm{TC}^0$-Frege on these formulas, so the same holds for Frege.

## Remarks

The source's claims beyond the statement above.

- *Automatability.* Under the same factoring assumption, $\mathrm{TC}^0$-Frege and every proof system that polynomially simulates it are not automatizable (Abstract, p. 1939, and §6, p. 1951). The source derives this from Theorem 1.1 (p. 1941): a proof system without feasible interpolation is not automatizable. The proof of Theorem 1.1 substitutes a satisfying assignment of one part into a refutation of the whole formula; [Automatability implies feasible interpolation for systems closed under restriction](automatability-implies-interpolation.md) states the implication with closure under restrictions as a hypothesis.
- *Provability problems.* By the same argument and under the same assumption, the $k$-symbol and $k$-line provability problems for $\mathrm{TC}^0$-Frege, Frege and extended Frege systems are not solvable in polynomial time (§1.1, pp. 1941–1942).
- *Uniformity.* The refutations, and the formulas $DH_n$ themselves, are nonuniform: for each length they hardwire the small primes and constants used for iterated products. The source leaves open to what extent the result holds in the uniform $\mathrm{TC}^0$ setting (§4, p. 1948, and §6, p. 1951).
- *Size.* The size of a proof is the sum of the sizes of its sequents (§2, p. 1944).

## Expansion

Separate the two proof prerequisites that still have no page. Neither is the interpolation theorem itself.

- *Factoring reduction.* Breaking the Diffie–Hellman scheme modulo a Blum integer $P$ is at least as hard as factoring $P$. The source invokes this on p. 1943, citing Biham, Boneh and Reingold, and also Shmuely and McCurley. A page for it should rest on a source that proves it.
- *From $\mathrm{TC}^0$-Frege to Frege.* The Frege case of the theorem needs polynomial-size Frege refutations of these formulas, with the threshold connectives written in the Frege language, obtained from their $\mathrm{TC}^0$-Frege refutations by a polynomial simulation of $\mathrm{TC}^0$-Frege by Frege systems. The source states the main result for both systems together (§1.3, p. 1942).

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)

## Proof depends on

- [Polynomial-size TC$^0$-Frege refutations of the split Diffie–Hellman formulas](tc0-frege-refutations-of-diffie-hellman-formulas.md)
- Breaking the Diffie–Hellman scheme modulo a Blum integer is at least as hard as factoring it (source, p. 1943, citing Biham, Boneh and Reingold; Shmuely; McCurley) (no page).
- A polynomial simulation of $\mathrm{TC}^0$-Frege by Frege systems, for the Frege case (the source states that case in §1.3, p. 1942) (no page).

## Sources

- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230. Locators in the [authors' copy of the published article](https://www.cs.upc.edu/~bonet/revistas/siam3.pdf):
  - Abstract, p. 1939: the main result, and the consequence for automatizability;
  - Section 1, pp. 1939–1940: feasible interpolation;
  - Theorem 1.1 and its proof, p. 1941: no feasible interpolation implies not automatizable;
  - Section 1.1, pp. 1941–1942: the provability problems;
  - Section 1.3, p. 1942: the main result for Frege and $\mathrm{TC}^0$-Frege, and Blum integers;
  - p. 1943: the Diffie–Hellman formulas, and the reduction to factoring Blum integers, credited to the three works below;
  - Section 2, p. 1944: proof size;
  - Section 4, p. 1948: the formulas, their auxiliary shared variables, and the hardwired constants;
  - Section 6, p. 1951: the consequence for systems that p-simulate $\mathrm{TC}^0$-Frege, and nonuniformity.
- E. Biham, D. Boneh, O. Reingold, "Generalized Diffie–Hellman modulo a composite is not weaker than factoring", Theory of Cryptography Library, Record 97-14; Cryptology ePrint Archive, Report 1997/014 (not read; unverified). This is the version the source cites. Journal version: "Breaking generalized Diffie–Hellman modulo a composite is no easier than factoring", Information Processing Letters 70 (1999) 83–87 (not read; unverified).
- Z. Shmuely, "Composite Diffie–Hellman public-key generating systems are hard to break", Technical Report 356, Computer Science Department, Technion (1985) (not read; unverified).
- K. McCurley, "A key distribution system equivalent to factoring", Journal of Cryptology 1 (1988) 95–105 (not read; unverified).
