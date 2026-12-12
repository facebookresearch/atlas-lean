# Kopparty–Saraf–Shpilka: identity testing is equivalent to factoring

Kopparty, Saraf and Shpilka proved that deterministic polynomial identity testing for arithmetic circuits and deterministic factorization of polynomials computed by such circuits are polynomial-time equivalent.

**Theorem (Kopparty–Saraf–Shpilka, 2015).** Consider white-box arithmetic circuits over $\mathbb{Q}$ of size $s$ computing polynomials in $n \le s$ variables of degree at most $s$, all of whose constants are rationals of bit size at most $t$. The following are equivalent: (i) there is a deterministic algorithm that decides, in time polynomial in $s$ and $t$, whether such a circuit computes the zero polynomial; (ii) there is a deterministic algorithm that, given such a circuit computing a nonzero polynomial $f$, outputs in time polynomial in $s$ and $t$ circuits over $\mathbb{Q}$ computing the irreducible factors of $f$ over $\mathbb{Q}$, together with their multiplicities. The source proves analogous statements over the finite fields specified in its Theorem 1, with the output representation and characteristic restrictions stated there; these are not claimed here.

## Expansion

(ii) $\Rightarrow$ (i): given a circuit $C$ of size $s$ for $f \in \mathbb{Q}[x_1, \dots, x_n]$, build the circuit $C'$ for $g = f + y z$ in two fresh variables, of size $s + 3$. If $f = 0$ then $g = yz$ is reducible. If $f \ne 0$, view $g$ as a polynomial in $y$ over the unique factorization domain $\mathbb{Q}[x, z]$: it is linear in $y$ with coefficients $z$ and $f$, and these are coprime because $z$ is irreducible and does not divide $f$, which does not involve $z$; by Gauss's lemma $g$ is irreducible. Since $g \ne 0$ in both cases, one call to the factoring algorithm of (ii) on $C'$ decides whether $f = 0$, in time polynomial in $s$ and $t$.

(i) $\Rightarrow$ (ii): Kopparty, Saraf and Shpilka derandomize Kaltofen's factorization algorithm for polynomials given by circuits. Randomness there is used only to find points at which certain polynomials (discriminants, resultants and coefficients arising in the reduction to bivariate factoring and Hensel lifting) do not vanish; they show that each such polynomial has a circuit of size polynomial in $s$ (with constants of controlled bit size over $\mathbb{Q}$), so a deterministic identity test, used through a search-to-decision argument, finds suitable points. Bivariate and univariate factoring over $\mathbb{Q}$ is done deterministically in polynomial time in the bit size.

Key unstated prerequisites needed before this node is ready for formalization:

- Kaltofen's factorization of polynomials given by circuits and Hensel lifting.
- Circuits for discriminants and resultants of polynomials given by circuits, with bit-size control over $\mathbb{Q}$.
- Search-to-decision for finding non-vanishing points with a deterministic identity test, and deterministic polynomial-time factoring of univariate and bivariate polynomials over $\mathbb{Q}$.
- Gauss's lemma for the irreducibility of $f + yz$.

## Depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Proof depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Sources

- S. Kopparty, S. Saraf and A. Shpilka, "Equivalence of polynomial identity testing and polynomial factorization", Computational Complexity 24(2) (2015), 295–331, [doi:10.1007/s00037-015-0102-y](https://doi.org/10.1007/s00037-015-0102-y) (Theorem 1: the equivalence over $\mathbb{Q}$, with the coefficient bit size as a parameter, and over the specified finite fields).
