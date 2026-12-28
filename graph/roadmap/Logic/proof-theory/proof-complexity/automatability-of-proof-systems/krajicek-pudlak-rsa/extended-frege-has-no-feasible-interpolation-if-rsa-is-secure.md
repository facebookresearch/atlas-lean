# Krajíček–Pudlák: extended Frege has no feasible interpolation if RSA is secure

**Theorem.** Suppose that RSA cannot be broken by adversaries in $\mathsf{P/poly}$, in this sense: no family of Boolean circuits $C_m$ of size polynomial in $m$ satisfies $C_m(n, e, y) = y^d \bmod n$ for every [RSA key](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/key.md) $(p, q, e, d)$ with odd modulus $n = pq$, $1 < e < n$ and $n < 2^m$, and every $y < n$ coprime to $n$. Then there exists a family of split sequents with polynomial-size extended Frege proofs for which no family of polynomial-size circuits computes interpolation functions. The conclusion concerns this hard family, not every sequent with a short proof. In particular, extended Frege does not admit [feasible interpolation](../feasible-interpolation.md).

The hypothesis concerns $\mathsf{P/poly}$, so it is nonuniform.

## Proof sketch

From RSA, Krajíček and Pudlák define a pair of disjoint $\mathsf{NP}$ sets $A_0, A_1$ by $\Sigma^b_1$-formulas ([the RSA-based disjoint pair](krajicek-pudlak-rsa-disjoint-np-pair.md)). The shared parameters are the public key and the ciphertext, and the witnesses are private. Disjointness is provable in $S^1_2$, while no set in $\mathsf{P/poly}$ separates the two sets under the hypothesis above.

The disjointness is a $\Pi^b_1$ statement provable in $S^1_2$, so its propositional translations have polynomial-size extended Frege proofs. An interpolation circuit for these sequents would separate $A_0$ from $A_1$.

## Depends on

- [Feasible interpolation](../feasible-interpolation.md)
- [Extended Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-frege-system.md)
- [RSA key](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/key.md): the keys in the hypothesis.

## Proof depends on

- [Krajíček–Pudlák: an RSA-based disjoint NP pair, provably disjoint in $S^1_2$](krajicek-pudlak-rsa-disjoint-np-pair.md): with the $\Sigma^b_1$ definitions of modular exponentiation and the greatest common divisor whose existence that page asserts, $S^1_2$ proves the implication $\alpha_0 \to \neg\,\alpha_1$, whose common variables are $n$, $e$ and $y$. Under the hypothesis, no set in $\mathsf{P/poly}$ separates $A_0$ from $A_1$ (Theorem 1).
- [Cook's translation of $S^1_2$-proofs into extended Frege proofs](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/cook-translation-of-s21-into-extended-frege.md): with each $\alpha_i$ replaced by its $\Sigma^b_1$ form, the universal closure of $\alpha_0 \to \neg\,\alpha_1$ becomes a $\Pi^b_1$ sentence that $S^1_2$ proves, so its translations have polynomial-size extended Frege proofs. In them the bits of $n$, $e$ and $y$ are shared and each side's witness bits are private, so an interpolation circuit would separate $A_0$ from $A_1$ (Section 3, Corollary 10 and its proof).

## Related topics

- [Automatability implies feasible interpolation for systems closed under restriction](../automatability-implies-interpolation.md): combined with this restriction argument, the theorem shows that extended Frege is not automatable under the same assumption, provided it is closed under restrictions in the sense used there. That argument is due to Impagliazzo and appears as Theorem 1.1 of Bonet, Pitassi and Raz. Krajíček and Pudlák state the interpolation result.
- [Bonet–Pitassi–Raz: Frege and TC$^0$-Frege lack feasible interpolation unless Blum integers are easy to factor](../bpr-frege-non-automatable.md): Bonet, Pitassi and Raz reach the same conclusion for extended Frege from the hardness of factoring Blum integers, through their result for systems that p-simulate $\mathrm{TC}^0$-Frege.

## Sources

- J. Krajíček, P. Pudlák, "Some consequences of cryptographical conjectures for $S^1_2$ and EF", *Information and Computation* 140(1) (1998) 82–94, doi:10.1006/inco.1997.2674. Numbering and pages are those of the [authors' revised PostScript copy](https://www.karlin.mff.cuni.cz/~krajicek/j-crypto.ps) (TeX output of 11 September 1998); the journal version was not read.
  - Abstract, p. 1.
  - Section 1, p. 3, Theorem 1: the disjoint pair, and that disjointness is provable in $S^1_2$.
  - Section 3, Corollary 10 and its proof, pp. 10–11: under the security of RSA against $\mathsf{P/poly}$ adversaries, a sequence of sequents with polynomial-size $EF$-proofs has no polynomial-size interpolation circuits. The proof translates the $\Pi^b_1$ disjointness statement into propositional logic.
  - The source does not state the security of RSA formally. The hypothesis above is the worst-case reading used on [the RSA-based disjoint pair](krajicek-pudlak-rsa-disjoint-np-pair.md).
- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", *SIAM Journal on Computing* 29(6) (2000) 1939–1967, doi:10.1137/S0097539798353230. Theorem 1.1, p. 1941: a proof system without feasible interpolation is not automatizable.
