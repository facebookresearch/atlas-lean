# Krajíček–Pudlák: an RSA-based disjoint NP pair, provably disjoint in $S^1_2$

All variables range over the natural numbers. Congruences modulo $n$ have their usual meaning, so every congruence holds modulo $1$; $x^0 = 1$ for every $x$, and $\gcd(e, 0) = e$. For $i \in \{0, 1\}$ let $\alpha_i(n, e, y, x, d, r)$ state that $x, d, r < n$ and

$$
x \equiv i \pmod 2,\qquad x^e \equiv y \pmod n,\qquad y^d \equiv x \pmod n,\qquad y^r \equiv 1 \pmod n,\qquad \gcd(e, r) = 1.
$$

Let $A_i$ be the set of triples $(n, e, y)$ for which some $x, d, r$ satisfy $\alpha_i(n, e, y, x, d, r)$. No condition is imposed on $n$ or $e$; in particular $n$ need not be a product of two primes.

**Theorem.**

1. *Disjointness is provable in $S^1_2$.* There are $\Sigma^b_1$ definitions in [Buss's language](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-language.md) of exponentiation modulo $n \ge 2$ and of the greatest common divisor such that:
    - [$S^1_2$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-s2i.md) proves them total and single-valued;
    - $S^1_2$ proves the laws $x^{y+z} \equiv x^y x^z$ and $x^{yz} \equiv (x^y)^z \pmod n$;
    - $S^1_2$ proves that $e$ has an inverse modulo $r$ whenever $\gcd(e, r) = 1$.

    Write $\alpha_0$ and $\alpha_1$ with any such definitions. Then each $\alpha_i$ is $\Delta^b_1$ with respect to $S^1_2$: $S^1_2$ proves it equivalent to a [$\Sigma^b_1$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-sigma-b.md) formula and to a [$\Pi^b_1$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-pi-b.md) formula. The $\Sigma^b_1$ formula $\exists x, d, r < n\ \alpha_i$ defines $A_i$ in [the standard model](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-standard-model.md), and $S^1_2$ proves that $A_0$ and $A_1$ are disjoint:

    $$
    S^1_2 \vdash \forall n\, \forall e\, \forall y\, \forall x_0\, \forall d_0\, \forall r_0\, \forall x_1\, \forall d_1\, \forall r_1\ \bigl(\alpha_0(n, e, y, x_0, d_0, r_0) \to \neg\,\alpha_1(n, e, y, x_1, d_1, r_1)\bigr).
    $$

2. *No separator in $\mathsf{P/poly}$ if RSA is secure.* Suppose that RSA cannot be broken by adversaries in $\mathsf{P/poly}$, in this sense: no family of Boolean circuits $C_m$ of size polynomial in $m$ satisfies $C_m(n, e, y) = y^d \bmod n$ for every [RSA key](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/key.md) $(p, q, e, d)$ with odd modulus $n = pq$, $1 < e < n$ and $n < 2^m$, and every $y < n$ coprime to $n$. Then no set in [$\mathsf{P/poly}$](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ppoly.md) separates $A_0$ from $A_1$. That is, there is no $S \in \mathsf{P/poly}$ with $A_0 \subseteq S$ and $S \cap A_1 = \emptyset$, where triples are coded as binary strings by a fixed polynomial-time pairing.

    Equivalently, the implication $\alpha_0 \to \neg\,\alpha_1$ of part 1, whose only common variables are $n$, $e$ and $y$, has no interpolant in $\mathsf{P/poly}$. Here an interpolant is a set of triples $(n, e, y)$ that contains $A_0$ and is disjoint from $A_1$.

The hypothesis of part 2 is nonuniform: the circuits $C_m$ need not be computable from $m$.

## Remarks

The source's claims beyond the statement above.

- *Bit encryption.* To encrypt one bit with RSA, encrypt a random $x < n$ whose parity is that bit. The source notes that breaking this randomized scheme is as hard as breaking RSA, citing W. Alexi, B. Chor, O. Goldreich and C. P. Schnorr (1988), and builds the pair on it. It adds that non-separability already holds on the triples whose $n$ is a product of two primes (Section 1, p. 3).
- *No primes.* The definition avoids primality, which pairs from other candidate one-way functions need. The reason given is that $S^1_2$ is unlikely to prove Pratt's $\mathsf{NP}$ definition of the primes equivalent to the $\mathsf{coNP}$ one. Write $\mathrm{Composite}(a)$ for $\exists u, v < a\ (u \cdot v = a)$. By Proposition 2, a proof in $S^1_2$ of $\neg A(a) \to \mathrm{Composite}(a)$, for a $\Sigma^b_1$ formula $A$ defining the primes, would give a polynomial-time factoring algorithm (Section 1, p. 4).
- *Variants.* Razborov proposed replacing the two conditions $y^d \equiv x$ and $y^r \equiv 1 \pmod n$ by the single condition $x^r \equiv 1 \pmod n$. Buss noted that $r$ becomes unnecessary once $\gcd(y, n) = 1$ is required. Theorem 3 indicates why a condition of this kind stays: if RSA is secure, $S^1_2$ does not prove $\forall n > 1\, \forall y\, \bigl(\gcd(y, n) = 1 \to \exists r > 0\ (y^r \equiv 1 \pmod n)\bigr)$ (Section 1, p. 5).

## Expansion

Give the prerequisites below their own pages and link them.

- *Modular arithmetic in $S^1_2$.* A $\Sigma^b_1$ definition of exponentiation modulo $n \ge 2$ that $S^1_2$ proves total and single-valued, with the two exponent laws of part 1, which the source asserts without proof (Section 1, p. 3). Also the greatest common divisor in $S^1_2$, with Euclid's algorithm giving an inverse of $e$ modulo $r$ when $\gcd(e, r) = 1$ (proof of Theorem 1, p. 4).
- *The disjointness proof* (Section 1, pp. 3–4). Given $\alpha_0(n, e, y, x_0, d_0, r_0)$ and $\alpha_1(n, e, y, x_1, d_1, r_1)$, the source derives $x_i^{r_0} \equiv (y^{d_i})^{r_0} \equiv (y^{r_0})^{d_i} \equiv 1 \pmod n$ for $i = 0, 1$. With $d'$ an inverse of $e$ modulo $r_0$, it gets $y^{d'} \equiv x_i^{ed'} \equiv x_i \pmod n$, so $x_0 = x_1$, although the two have different parities.
- *Part 2.* The source derives it from the security of RSA bit encryption, which it credits to Alexi, Chor, Goldreich and Schnorr (Section 1, p. 3). Link the page [An oracle for the RSA half predicate inverts RSA](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/half-bit-oracle-inverts-rsa.md), which credits the same work, together with a page showing that a separator of $A_0$ and $A_1$ decides the parity of the plaintext of every unit ciphertext. That page must also handle the ciphertexts $y$ with $0 < y < n$ that share a factor with $n$, which lie in neither $A_i$ when $e > 1$: for them $\gcd(y, n)$ is a prime factor of $n$, and the ciphertext $0$ decrypts to $0$. The half-predicate page assumes an oracle that is correct on all of $\mathbb{Z}/n\mathbb{Z}$.

## Depends on

- [Buss's language of bounded arithmetic](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-language.md)
- [The standard model of Buss's language](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-standard-model.md)
- [Buss's theory $S^i_2$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-s2i.md): the case $i = 1$.
- [The bounded formula classes $\Sigma^b_i$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-sigma-b.md)
- [The bounded formula classes $\Pi^b_i$](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-pi-b.md)
- [RSA key](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/key.md): the keys in the hypothesis of part 2.
- [Polynomial time with polynomial advice](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- $\Sigma^b_1$-definable exponentiation modulo $n$ and the greatest common divisor in $S^1_2$, with the laws and inverses of part 1. These are distinct prerequisites with no page here; see `## Expansion`.
- [An oracle for the RSA half predicate inverts RSA](../../../../../ComputerScience/cryptography/public-key/rsa-cryptosystem/half-bit-oracle-inverts-rsa.md): an exact least-significant-bit oracle decrypts RSA, for part 2.
- The step from a separator of $A_0$ and $A_1$ to such an oracle, with the ciphertexts that are not units handled separately. This is a distinct prerequisite with no page here; see `## Expansion`.

## Sources

- J. Krajíček, P. Pudlák, "Some consequences of cryptographical conjectures for $S^1_2$ and EF", *Information and Computation* 140(1) (1998) 82–94, doi:10.1006/inco.1997.2674. Numbering and pages are those of the [authors' revised PostScript copy](https://www.karlin.mff.cuni.cz/~krajicek/j-crypto.ps) (TeX output of 11 September 1998, 14 pages); the journal version was not read.
  - Introduction, p. 2: interpolants as separating sets.
  - Section 1, p. 3: the sets $A_0$ and $A_1$, the remark that exponentiation modulo $n \ge 2$ is definable in $S^1_2$ with the usual laws, non-separability in $\mathsf{P/poly}$ under the security of RSA against $\mathsf{P/poly}$ adversaries, and Theorem 1.
  - Section 1, pp. 3–4: the proof of Theorem 1, including the implication $\alpha_0 \to \neg\,\alpha_1$ and its interpolants.
  - Section 1, pp. 4–5: the remarks on primes, $\mathrm{Composite}(a)$, Proposition 2, the variants of Razborov and Buss, and Theorem 3.
  - Conventions: the source writes $(e, r)$ for the greatest common divisor and bounds $x, d, r$ in the quantifier defining $A_i$; here the bounds are part of $\alpha_i$, as the implication of part 1 needs. The source does not state the security of RSA formally. Part 2 uses the worst-case reading above, which the usual probabilistic notions imply, since circuits as in the hypothesis invert RSA on every unit ciphertext.
