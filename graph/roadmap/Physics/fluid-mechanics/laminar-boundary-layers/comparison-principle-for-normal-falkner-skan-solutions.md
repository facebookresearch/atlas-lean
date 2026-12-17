# Comparison principle for normal Falkner–Skan solutions

Along the family of normal Falkner–Skan solutions, a larger pressure-gradient parameter $\beta$ gives a strictly larger velocity profile $f'$ at every point above the wall and a strictly larger wall shear $f''(0)$.

Let $\beta^* \in (-\frac12, 0)$ be the critical parameter of [Existence and uniqueness of normal Falkner–Skan solutions above a critical parameter](existence-and-uniqueness-of-normal-falkner-skan-solutions.md), and for each $\beta \ge \beta^*$ let $f(\cdot\,; \beta) \in C^3([0, \infty); \mathbb R)$ be the unique normal solution of the Falkner–Skan boundary-value problem stated there,

$$f''' + ff'' + \beta\big(1 - f'^2\big) = 0 \quad (\eta > 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1,$$

with $0 < f'(\eta; \beta) < 1$ and $f''(\eta; \beta) > 0$ for every $\eta > 0$ (derivatives are taken in $\eta$). If $\beta_1 > \beta_2 \ge \beta^*$, then

$$f'(\eta; \beta_1) > f'(\eta; \beta_2) \quad \text{for every } \eta > 0, \qquad \text{and} \qquad f''(0; \beta_1) > f''(0; \beta_2).$$

## Depends on

- [Existence and uniqueness of normal Falkner–Skan solutions above a critical parameter](existence-and-uniqueness-of-normal-falkner-skan-solutions.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Wang and Gao also order the shear as a function of the velocity: writing $w(t; \beta)$ for the value of $f''(\cdot\,; \beta)$ at the point where $f'(\cdot\,; \beta) = t$, they show $w(t; \beta_1) \ge w(t; \beta_2)$ for every $t \in [0, 1)$ when $\beta_1 > \beta_2 \ge \beta^*$ (Theorem 2(i), p. 549, with (1.4), p. 540). Tong observes in numerical solutions that, in his variables, the wall shear $f''(0)$ and with it the stress on the wall grow as the outer flow accelerates more strongly, and that decelerating flows have a smaller wall shear and a smaller wall stress than the flat plate (Section 3.5.3, pp. 103–104).

## Sources

- J. Wang and W. Gao, "Uniqueness, existence and nonexistence of normal solutions to a problem in boundary layer theory", *Tohoku Mathematical Journal* 51 (1999), 539–553: Theorem 5, p. 551; Theorem 2(ii), p. 549, read through $w(0) = f''(0)$ from (1.4), p. 540, and (3.2), p. 552; [doi.org](https://doi.org/10.2748/tmj/1178224718).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 3.5.3, "Boundary Layers with Pressure Gradients", pp. 103–104; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
