# Darmois–Skitovich theorem for independent linear forms

If two linear combinations $L_1 = \sum_{k=1}^d a_k \varepsilon_k$ and $L_2 = \sum_{k=1}^d b_k \varepsilon_k$ of mutually independent real random variables are independent, then every summand $\varepsilon_k$ with $a_k b_k \ne 0$ has a (possibly degenerate) Gaussian distribution.

Let $d \ge 2$, let $\varepsilon_1, \dots, \varepsilon_d$ be mutually independent real-valued random variables on a probability space, and let $a_1, \dots, a_d, b_1, \dots, b_d \in \mathbb{R}$ be deterministic coefficients. Define the two linear forms

$$
L_1 = \sum_{k=1}^d a_k \varepsilon_k, \qquad L_2 = \sum_{k=1}^d b_k \varepsilon_k.
$$

If $L_1$ and $L_2$ are stochastically independent, then for every index $k \in \{1, \dots, d\}$ satisfying $a_k b_k \ne 0$, the random variable $\varepsilon_k$ has a (possibly degenerate) Gaussian distribution.

No moment or density assumptions are required on $\varepsilon_1, \dots, \varepsilon_d$: the proof proceeds via the characteristic-function functional equation $\prod_{k=1}^d \varphi_k(a_k s + b_k t) = \prod_{k=1}^d \varphi_k(a_k s) \varphi_k(b_k t)$ and finite-difference reduction to quadratic logarithms on a neighborhood of the origin, followed by Marcinkiewicz's theorem and analytic continuation.

## Depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Characteristic function of a sum of independent random variables](../../characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)
- [Cramér's decomposition theorem](../../characteristic-functions/cramer-decomposition-theorem/cramer-decomposition.md)

## Sources

- G. Darmois, *Analyse générale des liaisons stochastiques: étude particulière de l'analyse factorielle linéaire*, Revue de l'Institut International de Statistique 21 (1953), 2–8, [DOI:10.2307/1401511](https://doi.org/10.2307/1401511), Section 3.
- V. P. Skitovich, "On a property of the normal distribution", *Doklady Akademii Nauk SSSR* 89 (1953), 217–219.
- A. M. Kagan, Y. V. Linnik, and C. R. Rao, *Characterization Problems in Mathematical Statistics*, John Wiley & Sons, New York (1973), Chapter 3, Theorem 3.1.1 (pp. 89–92).
- P. Comon, *Independent component analysis, a new concept?*, Signal Processing 36 (1994), 287–314, [DOI:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9), Appendix 7.A.7, Theorem 19.
- S. Shimizu, T. Inazumi, Y. Sogawa, A. Hyvärinen, Y. Kawahara, T. Washio, P. O. Hoyer, and K. Bollen, *DirectLiNGAM: A direct method for learning a linear non-Gaussian structural equation model*, Journal of Machine Learning Research 12 (2011), 1225–1248, [JMLR](https://jmlr.org/papers/v12/shimizu11a.html), Section 3.1, Theorem 1.
