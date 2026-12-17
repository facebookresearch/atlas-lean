# Falkner–Skan solutions for an adverse pressure gradient

This node covers the Falkner–Skan boundary-value problem

$$f''' + ff'' + \beta\big(1 - f'^2\big) = 0 \quad \text{on } [0, \infty), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1,$$

for $-\frac12 < \beta < 0$, the decelerating outer flows $u_1x^m$, $m < 0$, of the [Falkner–Skan similarity reduction](falkner-skan-similarity-reduction.md). It covers the critical parameter $\beta^*$ at which the wall shear $f''(0)$ of the attached solution vanishes, the onset of laminar separation in this family, the attached solutions above $\beta^*$, and the solutions with reversed flow next to the wall. Positive $\beta$ and the nonexistence of convex solutions for $\beta \le -\frac12$ are on [Existence and uniqueness of the convex Falkner–Skan solution for a favourable pressure gradient](convex-falkner-skan-solution-for-a-favourable-pressure-gradient.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion states, each from a source that proves it:

1. that for $-\frac12 < \beta < 0$ the convex solutions need not be unique (Brighi and Hoernel, Section 5, p. 20, point to several), so that a uniqueness statement fixes how fast $f'$ tends to $1$, for instance by asking for a finite displacement integral $\int_0^\infty \big(1 - f'(\eta)\big)\,d\eta$;
2. the critical value $\beta^* \in (-\frac12, 0)$: below it no solution with $0 < f' < 1$ and $f'' > 0$ on $(0, \infty)$ exists, and at it such a solution with $f''(0) = 0$ does;
3. for $\beta^* \le \beta < 0$, existence and uniqueness, in the class fixed in item 1, of a solution with $0 < f' < 1$ and $f'' > 0$ on $(0, \infty)$, and its monotone dependence on $\beta$;
4. the second branch of solutions for $\beta^* < \beta < 0$, with $f''(0) < 0$ and reversed flow next to the wall.

Wang and Gao state items 2 and 3 for all solutions with $0 < f' < 1$ and $f'' > 0$ on $(0, \infty)$, with no condition on the approach of $f'$ to $1$ (Theorems 4–6, p. 551). Their proofs use the representation (2.1) of p. 541 for the function $w(t) = f''(\eta)$ of $t = f'(\eta)$; since $\int_0^1 (1 - t)\,dt/w(t) = \int_0^\infty \big(1 - f'(\eta)\big)\,d\eta$, the first integral in (2.1) converges only for solutions with a finite displacement integral, so an expansion that follows them states their results for that class and checks that their existence argument produces solutions in it. Schlichting reports Hartree's computed separation at $\beta = -0.199$, $m = -0.091$ (NACA TM 1217, Chapter IX e, pp. 81–82), Wang and Gao give $\beta^* \approx -0.199$ (Remark, p. 549), and Tong finds the vanishing wall shear numerically at $m \approx -0.0904$ and describes the reversed-flow branch (Section 3.5.3, p. 104).

## Sources

- J. Wang and W. Gao, "Uniqueness, existence and nonexistence of normal solutions to a problem in boundary layer theory", *Tohoku Mathematical Journal* 51 (1999), 539–553: (1.3)–(1.7), p. 540; (2.1)–(2.4) and Proposition 1, p. 541; Proposition 5, p. 548; Theorems 1–3 and the Remark, p. 549; Theorems 4–6, p. 551; [doi.org](https://doi.org/10.2748/tmj/1178224718).
- B. Brighi and J.-D. Hoernel, "On a general similarity boundary layer equation", *Acta Mathematica Universitatis Comenianae* 77 (2008), no. 1, 9–22, Section 5, p. 20; [journal PDF](https://www.iam.fmph.uniba.sk/amuc/_vol-77/_no_1/_brighi/brighi.pdf).
- H. Schlichting, *Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*, NACA Technical Memorandum 1217 (April 1949), Chapter IX, Section e, Hartree's solutions, the table and the discussion that follows it, pp. 81–82; [NASA Technical Reports Server](https://ntrs.nasa.gov/citations/20040021320).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 3.5.3, "Boundary Layers with Pressure Gradients", p. 104; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
- W. A. Coppel, "On a differential equation of boundary-layer theory", *Philosophical Transactions of the Royal Society of London A* 253, 101–136 (1960) (not read; unverified), [doi.org](https://doi.org/10.1098/rsta.1960.0019).
- P. Hartman, *Ordinary Differential Equations* (Wiley, 1964), Chapter XIV, Section 6 (not read; unverified).
