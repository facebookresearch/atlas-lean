# The Lasserre sum-of-squares hierarchy over the Boolean cube

Let $p,q_1,\ldots,q_m$ be real polynomials in $n$ variables. To maximize $p$
on the points of $\{0,1\}^n$ satisfying all equations $q_j=0$, first replace
each polynomial by its multilinear reduction
([Multilinearize](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/multilinearize.md)).
By [Multilinearization keeps the values on the Boolean cube](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/eval-multilinearize.md),
this changes no value on the cube.
The order matters: at degree $2$, the equation $x_1^3=0$ would be too large to
impose as written, but its reduction $x_1=0$ fits.

Choose an integer $d\ge 2$ at least as large as every reduced total degree.
The value $\mathrm{SoS}_d$ of the semidefinite relaxation is the supremum
of the values that linear functionals on real polynomials of total degree
at most $d$ assign to the reduced objective. Each such functional must
send $1$ to $1$, be nonnegative on squares of polynomials of degree at most
$d/2$, and vanish on multiples of $x_i^2-x_i$ and of each reduced constraint
whenever the degrees of the factors sum to at most $d$. For a nonempty
feasible set, point evaluation gives a candidate, so $\mathrm{SoS}_d$ is real
or $+\infty$. The definitions also allow an empty feasible set.

- [Feasible set](feasible-set.md)
- [True maximum](feasible-max.md)
- [Admissible degree](admissible.md)
- [Degree-$d$ pseudo-expectation](pseudo-expectation.md)
- [Point evaluation as a pseudo-expectation](of-point.md)
- [Degree-$d$ sum-of-squares (Lasserre) relaxation](sos-value.md)
- [The relaxation value is at least the true maximum](feasible-max-le-sos-value.md)
- [The relaxation value is non-increasing in the degree](sos-value-le-sos-value-of-le.md)
- [A bound on the relaxation value bounds the objective on the feasible set](eval-le-of-sos-value-le.md)
- [Nonnegative functions on the cube are sums of squares of degree at most $2n$](exists-is-sum-sq-eval-eq.md)
- [Exactness at degree $2n + \max_j \deg \tilde q_j$](sos-value-eq-feasible-max.md)
- [Exactness at degree $2n$ without constraints](sos-value-eq-feasible-max-of-unconstrain.md)
- [Sum-of-squares certificates above the relaxation value](exists-mixed-derivation-of-sos-value-lt.md)

For equations and a nonempty feasible set,
[Sum-of-squares certificates above the relaxation value](exists-mixed-derivation-of-sos-value-lt.md)
asks for an identity at every real $c>\mathrm{SoS}_d$. It asks for nothing
at equality. When $c=\mathrm{SoS}_d$ is real,
[A bound on the relaxation value bounds the objective on the feasible set](eval-le-of-sos-value-le.md)
still applies.

## Remarks

The source's claims beyond the statement above.

Fleming, Kothari and Pitassi describe practical solvability in time $n^{O(d)}$
under polynomial bit-length assumptions on the coefficients (§1) (not read; unverified).
Their level $t$ uses total degree $2t$ (Definition 3.44) (not read; unverified).
For their system $P$ of inequalities, the exactness threshold at level
$n+\deg(P)/2$ thus corresponds to total degree $2n+\deg(P)$ (Lemma 3.43)
(not read; unverified).
Their duality claim concerns inequalities (Theorem 3.62) (not read; unverified).

## Sources

- [N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm design*, Foundations and Trends in Theoretical Computer Science 14 (2019)][fleming2019semialgebraic] (not read; unverified). Numbering: ECCC TR19-106, revision 3 (2020), §1, Lemmas 3.35 and 3.43, Definition 3.44 and Theorem 3.62 (not read; unverified).
- [J. B. Lasserre, *Global optimization with polynomials and the problem of moments*, SIAM Journal on Optimization 11 (2001), pp. 796–817][lasserre2001global] (not read; unverified).
- [P. A. Parrilo, *Structured semidefinite programs and semialgebraic geometry methods in robustness and optimization*, PhD thesis, Caltech (2000)][parrilo2000structured] (not read; unverified).

[fleming2019semialgebraic]: https://eccc.weizmann.ac.il/report/2019/106/revision/3/download/
[lasserre2001global]: https://openalex.org/W1967344706
[parrilo2000structured]: https://openalex.org/W2133404041
