# Falkner–Skan solutions for an adverse pressure gradient

This node covers the Falkner–Skan boundary-value problem

$$f''' + ff'' + \beta\big(1 - f'^2\big) = 0 \quad (\eta > 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1,$$

for $-\frac12 < \beta < 0$, with the equation imposed for $\eta > 0$ and the wall data separately, as Wang and Gao do (p. 539). An expansion that asks for $f \in C^3([0, \infty))$, as the convex page does, states that convention; the equation then also holds at $\eta = 0$ by continuity. Its targets are a critical value of $\beta$ for this family, the attached solutions above it and the solutions with reversed flow next to the wall, each stated for a class of solutions that the expansion fixes, since the answers depend on that class. Positive $\beta$, and Brighi and Hoernel's statement that no convex solution exists for $\beta \le -\frac12$, are on [Existence and uniqueness of the convex Falkner–Skan solution for a favourable pressure gradient](convex-falkner-skan-solution-for-a-favourable-pressure-gradient.md).

## Context

With $\beta = 2m/(m+1)$, the range $-\frac12 < \beta < 0$ corresponds to $-\frac15 < m < 0$, the decelerating outer flows $u_1x^m$ of the [Falkner–Skan similarity reduction](falkner-skan-similarity-reduction.md); there $f''(0)$ is the wall shear in similarity variables, which Tong relates to the friction between the wall and the fluid (Section 3.5.3, p. 104).

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion fixes a class of solutions for each statement and proves it from a source:

1. for the class of normal solutions as Wang and Gao define it ($0 < f' < 1$ and $f'' > 0$ on $(0, \infty)$, with no condition on how $f'$ tends to $1$; p. 539), whether a value of $\beta$ in $(-\frac12, 0)$ has more than one such solution, as Brighi and Hoernel's remark on several convex solutions for negative $\beta$ suggests (Section 5, p. 20), and a condition that singles one out, for instance a finite displacement integral $\int_0^\infty \big(1 - f'(\eta)\big)\,d\eta$;
2. in the class fixed in item 1, the set of $\beta$ for which a solution exists, its lower end $\beta^*$ if it has one, and whether the solution there has $f''(0) = 0$; nonexistence below $\beta^*$ in a restricted class leaves the same question open for all normal solutions, a target of its own;
3. in that class, uniqueness of the solution and its monotone dependence on $\beta$;
4. the second branch of solutions with $f''(0) < 0$ and reversed flow next to the wall;
5. in what sense $\beta^*$ marks the onset of laminar separation in this family, which depends on the class chosen.

Wang and Gao state, for normal solutions in the sense of p. 539, that some $\beta^* \in (-\frac12, 0)$ has a positive solution $w$ of their second-order problem (1.6)–(1.7) with $w(0) = 0$ (Proposition 5, p. 548), which the proof of Theorem 4 turns, through (3.1)–(3.2), into a normal solution with $f''(0) = 0$ (pp. 551–552), that each $\beta \ge \beta^*$ has exactly one and each $\beta < \beta^*$ none (Theorems 4 and 6, p. 551), and that $f'(\eta; \beta)$ increases with $\beta$ at each fixed $\eta > 0$ (Theorem 5, p. 551). Their proofs work with the function $w(t) = f''(\eta)$ of $t = f'(\eta)$ (pp. 540–541). An expansion that follows them proves existence, uniqueness, the comparison and nonexistence for the class it fixes, and checks in particular: for which solutions their representation (2.1) of p. 541 holds, and how that relates to the displacement integral, which the substitution $t = f'(\eta)$ turns into $\int_0^1 (1 - t)\,dt/w(t)$; whether, when $w(0) = 0$ as in Proposition 5 (p. 548), the condition (1.7) determines the passage from (1.6) back to (2.2); whether the inverse map of pp. 551–552 is defined, with $\int_0^t ds/w(s)$ convergent at the wall and divergent as $t \to 1$, also when $w(0) = 0$; whether their shooting selection, which picks shots by the condition $w(1) = 0$ (Lemmas 2 and 3, p. 544), and their existence argument produce solutions in the class; the estimates in the proof of Proposition 5, namely the lower bound drawn from (2.12) on p. 548 and the bound near the wall on p. 549; and what remains of each claim outside the class. Schlichting reports Hartree's computed separation at $\beta = -0.199$, $m = -0.091$ (NACA TM 1217, Chapter IX e, pp. 81–82), Wang and Gao give $\beta^* \approx -0.199$ (Remark, p. 549), and Tong finds the vanishing wall shear numerically at $m \approx -0.0904$ and describes the reversed-flow branch (Section 3.5.3, p. 104).

## Sources

- J. Wang and W. Gao, "Uniqueness, existence and nonexistence of normal solutions to a problem in boundary layer theory", *Tohoku Mathematical Journal* 51 (1999), 539–553: the definition of a normal solution, p. 539; (1.3)–(1.7), p. 540; (2.1)–(2.4) and Proposition 1, p. 541; Proposition 5, p. 548; Theorems 1–3 and the Remark, p. 549; Theorems 4–6, p. 551; [doi.org](https://doi.org/10.2748/tmj/1178224718).
- B. Brighi and J.-D. Hoernel, "On a general similarity boundary layer equation", *Acta Mathematica Universitatis Comenianae* 77 (2008), no. 1, 9–22, Section 5, p. 20; [journal PDF](https://www.iam.fmph.uniba.sk/amuc/_vol-77/_no_1/_brighi/brighi.pdf).
- H. Schlichting, *Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*, NACA Technical Memorandum 1217 (April 1949), Chapter IX, Section e, Hartree's solutions, the table and the discussion that follows it, pp. 81–82; [NASA Technical Reports Server](https://ntrs.nasa.gov/citations/20040021320).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 3.5.3, "Boundary Layers with Pressure Gradients", p. 104; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
- W. A. Coppel, "On a differential equation of boundary-layer theory", *Philosophical Transactions of the Royal Society of London A* 253, 101–136 (1960) (not read; unverified), [doi.org](https://doi.org/10.1098/rsta.1960.0019).
- P. Hartman, *Ordinary Differential Equations* (Wiley, 1964), Chapter XIV, Section 6 (not read; unverified).
