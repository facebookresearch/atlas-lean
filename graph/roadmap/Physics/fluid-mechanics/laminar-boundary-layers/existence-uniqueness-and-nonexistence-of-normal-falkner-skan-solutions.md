# Existence, uniqueness and nonexistence of normal Falkner–Skan solutions

The Falkner–Skan boundary-value problem admits a solution with $0 < f' < 1$ and $f'' > 0$ away from the wall exactly when its pressure-gradient parameter $\beta$ is at least a critical value $\beta^* \in (-\frac12, 0)$; this solution is then unique, and at $\beta = \beta^*$ its wall shear $f''(0)$ vanishes.

For $\beta \in \mathbb R$, the **Falkner–Skan boundary-value problem** asks for $f \in C^3([0, \infty); \mathbb R)$ with

$$f'''(\eta) + f(\eta)\,f''(\eta) + \beta\big(1 - f'(\eta)^2\big) = 0 \quad (\eta > 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1.$$

A solution $f$ is **normal** if $0 < f'(\eta) < 1$ and $f''(\eta) > 0$ for every $\eta > 0$. There is a number $\beta^* \in (-\frac12, 0)$ such that:

1. for every $\beta \ge \beta^*$, the problem has exactly one normal solution;
2. for every $\beta < \beta^*$, no normal solution exists;
3. the normal solution for $\beta = \beta^*$ satisfies $f''(0) = 0$.

With $\beta = 2m/(m+1)$, this is the problem that the [Falkner–Skan similarity reduction](falkner-skan-similarity-reduction.md) obtains from Prandtl's boundary-layer equations for the outer speed $u_1x^m$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Wang and Gao note that the cases $\beta = 0$ and $\beta = \frac12$ are known as the Blasius and the Homann equations (p. 539). Their proof takes the velocity $t = f'(\eta)$ as the independent variable and the shear $w(t) = f''(\eta)$ as the unknown, which turns the problem into a second-order boundary-value problem on $(0, 1)$ with a singularity at $t = 1$, and also at $t = 0$ when $w(0) = 0$ (Section 1, p. 540); in these variables they show that for $\beta \ge 0$ the normal solution has $\sqrt{(4\beta + 1)/6} < f''(0) < \sqrt{(4\beta + 1)/3}$ (Proposition 1(ii), p. 541). They give the numerical value $\beta^* \approx -0.199$, citing Schlichting's book (Remark, p. 549). Schlichting reports Hartree's numerical solutions: the velocity profiles have no inflection points for $\beta > 0$ and have inflection points for $\beta < 0$, and separation occurs at $\beta = -0.199$, that is $m = -0.091$ (NACA TM 1217, Chapter IX e, pp. 81–82). Tong finds numerically that the wall shear vanishes at $m \approx -0.0904$, so that the wall then exerts no friction on the fluid (Section 3.5.3, p. 104). He states that for every $m$ between this value and $0$ there is a second branch of solutions with reversed flow next to the wall, for instance with $f''(0) \approx -0.1$ in his variables at $m = -0.05$. He adds that such reversed-flow layers apparently cannot be produced experimentally in this configuration, the likely reason being that they are believed unstable there (p. 104).

## Sources

- J. Wang and W. Gao, "Uniqueness, existence and nonexistence of normal solutions to a problem in boundary layer theory", *Tohoku Mathematical Journal* 51 (1999), 539–553: the problem (1.1)–(1.2) and the definition of a normal solution, p. 539; the substitution (1.3)–(1.4), p. 540; Proposition 5, p. 548; Theorems 4 and 6, p. 551; and the relation $f''(\eta) = w(f'(\eta))$ of (3.2), p. 552; [doi.org](https://doi.org/10.2748/tmj/1178224718).
- H. Schlichting, *Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*, NACA Technical Memorandum 1217 (April 1949), Chapter IX, Section e, Hartree's solutions, the table and the discussion that follows it, pp. 81–82; [NASA Technical Reports Server](https://ntrs.nasa.gov/citations/20040021320).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 3.5.3, "Boundary Layers with Pressure Gradients", pp. 103–104; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
- W. A. Coppel, "On a differential equation of boundary-layer theory", *Philosophical Transactions of the Royal Society of London A* 253, 101–136 (1960) (not read; unverified), [doi.org](https://doi.org/10.1098/rsta.1960.0019).
- P. Hartman, *Ordinary Differential Equations* (Wiley, 1964), Chapter XIV, Section 6 (not read; unverified).
