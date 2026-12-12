# Four-probe resistances of a half-plane with four boundary contacts

Let the upper half-plane carry a homogeneous isotropic conductor of uniform thickness and sheet resistance $R_s>0$, with four point contacts at real points $a<b<c<d$. For a nonzero current $I$ entering at $p$ and leaving at $q$, require the combined potential $u_{pq}$ to tend to a finite constant at infinity. The boundary is insulating away from the point source and sink.

For the source term alone, the current spreads radially through semicircles about $p$, giving the potential

$$u(z) = -\frac{I R_s}{\pi} \ln|z - p| + \text{const},$$

twice the potential of a source in the full plane, since the current is confined to half of it. In the source–sink pair the logarithms combine to give $u_{pq}(z)=(I R_s/\pi)\ln(|z-q|/|z-p|)$ up to a constant, so the limit at infinity is finite. The voltage differences give

$$R_A = \frac{R_s}{\pi} \ln \frac{(c - a)(d - b)}{(c - b)(d - a)}, \qquad R_B = \frac{R_s}{\pi} \ln \frac{(c - a)(d - b)}{(b - a)(d - c)},$$

where $R_A=(u_{ab}(d)-u_{ab}(c))/I$ for current from $a$ to $b$, and $R_B=(u_{bc}(a)-u_{bc}(d))/I$ for current from $b$ to $c$. Both are positive, since each ratio exceeds one.

Exponentiating,

$$\exp\!\Big(-\frac{\pi R_A}{R_s}\Big) + \exp\!\Big(-\frac{\pi R_B}{R_s}\Big) = \frac{(c - b)(d - a) + (b - a)(d - c)}{(c - a)(d - b)},$$

so the van der Pauw relation for the half-plane is exactly the polynomial identity

$$(c - b)(d - a) + (b - a)(d - c) = (c - a)(d - b),$$

which holds for all real $a, b, c, d$: both sides expand to $cd - bc - ad + ab$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The identity is the Ptolemy relation for four points of a line, and it is what makes the van der Pauw relation an identity rather than an approximation. It needs no ordering of $a, b, c, d$; the ordering is what makes the two logarithms positive, so that $R_A$ and $R_B$ are resistances.

## Sources

- L. J. van der Pauw, "A method of measuring specific resistivity and Hall effect of discs of arbitrary shape", *Philips Research Reports* 13, 1–9 (1958), the half-plane computation of the two resistances.
- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Van Der Pauw Theorem* (Hall Effect in Semiconductor), [lab page](https://experimentationlab.berkeley.edu/appendices/SHE-Van-Der-Pauw-Theorem/), for the boundary point-source potential and the reduction to the polynomial identity.
