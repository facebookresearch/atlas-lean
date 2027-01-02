# TC^0 versus NC^1

It is open whether every language computed by polynomial-size, logarithmic-depth, fan-in-two Boolean circuits ($\mathsf{NC}^1$) is also computed by polynomial-size, constant-depth majority circuits ($\mathsf{TC}^0$); the inclusion $\mathsf{TC}^0 \subseteq \mathsf{NC}^1$ holds, and the separation is conjectured.

Nonuniform $\mathsf{NC}^1$ consists of the languages decided by families $(C_n)$ of circuits with negations and fan-in-two $\wedge$, $\vee$ gates, of size $n^{O(1)}$ and depth $O(\log n)$; nonuniform $\mathsf{TC}^0$ consists of the languages decided by families of size $n^{O(1)}$ and depth $O(1)$ with negations and unbounded fan-in $\wedge$, $\vee$ and majority gates. Every majority gate on $m$ inputs has fan-in-two circuits of depth $O(\log m)$, which gives $\mathsf{TC}^0 \subseteq \mathsf{NC}^1$.

**Question.** Is $\mathsf{TC}^0 = \mathsf{NC}^1$? The conjecture is $\mathsf{TC}^0 \ne \mathsf{NC}^1$.

The question is open both for nonuniform classes and for their uniform versions under the usual uniformity conditions (for the uniform $\mathsf{NC}^k$ classes see [this page](../../../../complexity-classes/time-and-space-complexity-classes/nck.md)). By Barrington's theorem, $\mathsf{NC}^1$ equals the class of languages with polynomial-size branching programs of width $5$, and the word problem over the symmetric group $S_5$ is complete for $\mathsf{NC}^1$, so the conjecture says this word problem is not in $\mathsf{TC}^0$.

## Depends on

- [The class NC^k](../../../../complexity-classes/time-and-space-complexity-classes/nck.md)

## Proof depends on

None.

## What would settle it

Completeness for $\mathsf{NC}^1$ is meant here under $\mathsf{AC}^0$ reductions, under which $\mathsf{TC}^0$ is closed. A separation is a superpolynomial lower bound, for every constant depth, on the size of majority circuits computing an $\mathsf{NC}^1$-complete problem such as the $S_5$ word problem or Boolean formula evaluation. Allender and Koucký show that some $\mathsf{NC}^1$-complete problems have $\mathsf{TC}^0$ circuits of size $n^{1+\varepsilon}$ for every $\varepsilon > 0$ if they are in $\mathsf{TC}^0$ at all, so slightly superlinear lower bounds of that form would already separate the classes. Equality would follow from majority circuits of polynomial size and constant depth for any one $\mathsf{NC}^1$-complete problem.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. For threshold circuits of an arbitrary constant depth, the unconditional bounds are only slightly superlinear in the number of wires ([NP not in $\mathsf{TC}^0$](np-not-in-tc0.md)). For depth two, and for depth three with majority gates, Kane and Williams prove superlinear gate bounds and superquadratic wire bounds. All of these are far from what a separation needs.

## Sources

- D. A. Mix Barrington, "Bounded-width polynomial-size branching programs recognize exactly those languages in NC^1", *Journal of Computer and System Sciences* 38(1) (1989) 150-164, [doi:10.1016/0022-0000(89)90037-8](https://doi.org/10.1016/0022-0000(89)90037-8).
- E. Allender, M. Koucký, "Amplifying lower bounds by means of self-reducibility", *Journal of the ACM* 57(3) (2010), [doi:10.1145/1706591.1706594](https://doi.org/10.1145/1706591.1706594).
- H. Vollmer, *Introduction to Circuit Complexity*, Springer (1999), [doi:10.1007/978-3-662-03927-4](https://doi.org/10.1007/978-3-662-03927-4).
- D. M. Kane, R. Williams, "Super-linear gate and super-quadratic wire lower bounds for depth-two and depth-three threshold circuits", *STOC 2016*, 633-643, [doi:10.1145/2897518.2897636](https://doi.org/10.1145/2897518.2897636).
