# Four-probe resistances of a half-plane with four boundary contacts

Take the conductor to be the upper half-plane, of uniform thickness and sheet resistance $R_s$, with four point contacts at real points $a < b < c < d$.

A current $I$ entering the boundary at the real point $p$ spreads into a half-plane, so the potential it produces is

$$u(z) = -\frac{I R_s}{\pi} \ln|z - p| + \text{const},$$

twice the potential of a source in the full plane, since the current is confined to half of it. Superposing a source at one contact and a sink at another and taking differences of the potential at the remaining two contacts gives the two four-probe resistances

$$R_A = \frac{R_s}{\pi} \ln \frac{(c - a)(d - b)}{(c - b)(d - a)}, \qquad R_B = \frac{R_s}{\pi} \ln \frac{(c - a)(d - b)}{(b - a)(d - c)},$$

where $R_A$ is measured with the current entering at $a$ and leaving at $b$, and $R_B$ with it entering at $b$ and leaving at $c$. Both are positive, since each ratio exceeds one.

Exponentiating,

$$\exp\!\Big(-\frac{\pi R_A}{R_s}\Big) + \exp\!\Big(-\frac{\pi R_B}{R_s}\Big) = \frac{(c - b)(d - a) + (b - a)(d - c)}{(c - a)(d - b)},$$

so the van der Pauw relation for the half-plane is exactly the polynomial identity

$$(c - b)(d - a) + (b - a)(d - c) = (c - a)(d - b),$$

which holds for all real $a, b, c, d$: both sides expand to $ad + bc - ac - bd$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The identity is the Ptolemy relation for four points of a line, and it is what makes the van der Pauw relation an identity rather than an approximation. It needs no ordering of $a, b, c, d$; the ordering is what makes the two logarithms positive, so that $R_A$ and $R_B$ are resistances.

## Sources

- L. J. van der Pauw, "A method of measuring specific resistivity and Hall effect of discs of arbitrary shape", *Philips Research Reports* 13, 1–9 (1958), the half-plane computation of the two resistances.
- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Van Der Pauw Theorem* (Hall Effect in Semiconductor), [lab page](https://experimentationlab.berkeley.edu/appendices/SHE-Van-Der-Pauw-Theorem/), for the boundary point-source potential and the reduction to the polynomial identity.
