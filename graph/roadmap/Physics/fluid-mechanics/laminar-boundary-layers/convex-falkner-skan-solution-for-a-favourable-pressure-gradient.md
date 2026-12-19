# Existence and uniqueness of the convex Falkner–Skan solution for a favourable pressure gradient

For a positive pressure-gradient parameter $\beta$, the Falkner–Skan boundary-value problem has exactly one solution that is convex on $[0, \infty)$.

Let $\beta > 0$. The **Falkner–Skan boundary-value problem** asks for $f \in C^3([0, \infty); \mathbb R)$ with

$$f'''(\eta) + f(\eta)\,f''(\eta) + \beta\big(1 - f'(\eta)^2\big) = 0 \quad (\eta \ge 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1.$$

A solution is **convex** if $f''(\eta) \ge 0$ for every $\eta \ge 0$. The problem has exactly one convex solution.

## Context

For $0 < \beta < 2$, that is $\beta = 2m/(m+1)$ with $m = \beta/(2 - \beta) > 0$, this is the problem that the [Falkner–Skan similarity reduction](falkner-skan-similarity-reduction.md) obtains from Prandtl's boundary-layer equations for the accelerating outer flow $u_1x^m$; the parameters $\beta \ge 2$ come from no outer flow of that reduction, which has $m > -1$. The range $-\frac12 < \beta < 0$ is the subject of [Falkner–Skan solutions for an adverse pressure gradient](falkner-skan-solutions-for-an-adverse-pressure-gradient.md).

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the class $C^3([0, \infty); \mathbb R)$ of the statement.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): local existence and uniqueness for the initial-value problem with $f''(0) = \gamma$, used in the shooting and in the source's Lemma 1; its existence time is uniform on a compact neighbourhood of a point, so finitely many such steps along a reference shot give all nearby shots on a common compact interval, which the openness of the two sets of shooting parameters needs (p. 18).
- [Continuous dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-locally-lipsc.md): at each of those steps, nearby shots stay close to the reference shot, which makes the two sets of shooting parameters open (p. 18).
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): each shot exists as long as $f'' > 0$ and $f' < 1$ (p. 17).
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating the equation gives the identity (11) (p. 12), and integrating (11) once more gives the lower bound $P_\gamma$ by which large shears reach $f' = 1$ (p. 18).
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the two open, disjoint, nonempty sets of failing shears cannot cover $(0, \infty)$, since otherwise the indicator of one of them would be continuous there and take only the values $0$ and $1$ (p. 18).
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): in dimension one, the inverse of $\eta \mapsto y = f'(\eta)^2$ is differentiable on $0 < y < 1$ with derivative $1/\big(2f'(\eta)f''(\eta)\big)$, so the function $v$ with $v(f'(\eta)^2) = f(\eta)$ of the uniqueness proof has $v'(y) = 1/\big(2f''(\eta)\big)$ there (pp. 18–19); it does not apply at $y = 0$, where $d(f'^2)/d\eta = 0$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): at $y = 0$, $v$ is continuous and $v'(y) \to 1/(2f''(0))$ as $y \to 0^+$, so the mean value theorem on $[0, y]$ gives the right derivative $v'(0) = 1/(2f''(0))$ with which the comparison of two solutions starts (p. 18).
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the chain rule in differentiating $v(f'(\eta)^2) = f(\eta)$ to obtain the equation (20) for $v$ (p. 18).
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule for $(ff')' = f'^2 + ff''$ in deriving the identity (11) (p. 12), and in deriving (20).
- [Convergence criterion for monotone real sequences](../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md), applied along $\eta = n$ and extended to $\eta \to \infty$ by monotonicity: for the limiting shot, $f'$ increases to a limit $\ell \le 1$, which the source's Lemma 3 (p. 11) identifies as $1$; directly, $\ell < 1$ would give $f''' \le -\beta(1 - \ell^2) < 0$, against $f'' \ge 0$ (p. 18). In the uniqueness proof, $f''$ is nonnegative and decreasing, so it has a limit, which is $0$ because $\int_0^\infty f'' = 1$; this gives $W(y) \to 0$ as $y \to 1$ (p. 19).
- [Compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md): continues the limiting shot to all of $[0, \infty)$, since on a bounded interval $0 \le f' < 1$ bounds $f$ and $0 < f'' \le f''(0)$ (p. 18).

## Remarks

The source's claims beyond the statement above. Brighi and Hoernel describe the Falkner–Skan equation as governing the boundary layer of the flow around a wedge whose angle is $\pi\beta$ (Section 1, p. 10). Their shooting proof gives a solution with $f''(0) > 0$, $f'' > 0$ and $0 < f' < 1$ on $(0, \infty)$ (pp. 17–18), and for the convex solution they show that $f(\eta) - \eta$ tends to a constant $\mu < 0$, with $\eta + \mu \le f(\eta) \le \eta$ for every $\eta \ge 0$ (Proposition 2, p. 19). They state, as their Theorem 4 with Remark 10, that no convex solution exists when $\beta \le -\frac12$ (p. 19); their proof reaches its identity (22) without showing that $f(\eta)\big(1 - f'(\eta)\big) \to 0$ as $\eta \to \infty$, so the source's proof does not settle this claim. In their conclusion they point out that for positive $\beta$ there may be further solutions whose concavity changes, and that for negative $\beta$ the problem can have several convex solutions, citing earlier work (Section 5, p. 20).

## Sources

- B. Brighi and J.-D. Hoernel, "On a general similarity boundary layer equation", *Acta Mathematica Universitatis Comenianae* 77 (2008), no. 1, 9–22: Section 1, p. 10; Theorem 3, p. 17, for the equation $f''' + ff'' + g(f') = 0$ with $f(0) = 0$, $f'(0) = 0$, $f'(\infty) = 1$ and $g(x) = \beta(1 - x)(1 + x)$, which is positive on $[0, 1)$ and vanishes at $1$, and its proof, pp. 17–19; Proposition 2, Theorem 4 and Remark 10, p. 19; Section 5, p. 20; [journal PDF](https://www.iam.fmph.uniba.sk/amuc/_vol-77/_no_1/_brighi/brighi.pdf).
- W. A. Coppel, "On a differential equation of boundary-layer theory", *Philosophical Transactions of the Royal Society of London A* 253, 101–136 (1960) (not read; unverified), [doi.org](https://doi.org/10.1098/rsta.1960.0019).
- P. Hartman, *Ordinary Differential Equations* (Wiley, 1964), Chapter XIV, Section 6 (not read; unverified).
