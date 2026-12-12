# Rayleigh's inflection-point criterion

A parallel shear flow of an ideal fluid between two walls can have an exponentially growing linear disturbance only if its velocity profile has curvature of both signs. In particular, the signed vorticity is stationary somewhere inside the channel; a stationary point alone does not suffice.

Let $h > 0$ and let $U \in C^2([-h, h])$ be real-valued; it is the profile of the base flow $u = U(z)e_x$ in the channel $-h \le z \le h$, whose vorticity has magnitude $|U'(z)|$. Small two-dimensional disturbances proportional to $e^{ik(x - ct)}$, with wavenumber $k > 0$ and complex phase speed $c$, have a vertical velocity amplitude $w(z)$ governed by the Rayleigh equation with impermeable walls,

$$\big(U(z) - c\big)\big(w''(z) - k^2w(z)\big) - U''(z)\,w(z) = 0 \quad (-h \le z \le h), \qquad w(-h) = w(h) = 0 .$$

Suppose that $\operatorname{Im} c \neq 0$ and that $w \in C^2([-h, h]; \mathbb C)$ is a solution that is not identically zero. Then $U''$ takes both positive and negative values on $(-h, h)$. In particular $U''(z_0) = 0$ for some $z_0 \in (-h, h)$.

A disturbance with $\operatorname{Im} c > 0$ grows like $e^{k\operatorname{Im}(c)\,t}$, so a profile with $U''$ of one sign, such as plane Poiseuille flow, has no growing inviscid mode. The condition is necessary, not sufficient.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\operatorname{Im} c \neq 0$ and $U$ is real, $U - c$ never vanishes and the equation reads $w'' - k^2w - U''w/(U - c) = 0$ with continuous coefficients. Multiply by $\bar w$, integrate over $[-h, h]$ and integrate by parts using the boundary conditions:

$$\int_{-h}^{h}\big(|w'|^2 + k^2|w|^2\big)\,dz = -\int_{-h}^{h}\frac{U''\,|w|^2}{U - c}\,dz .$$

The left side is real and positive. The imaginary part of the right side is $-\operatorname{Im}(c)\int U''|w|^2/|U - c|^2\,dz$, so this integral vanishes. If $U''$ had one sign and were not identically zero, the integral would be nonzero, because the zeros of a nonzero solution of a linear second-order equation are isolated; if $U'' \equiv 0$, the equation becomes $w'' = k^2w$ with $w(\pm h) = 0$, whose only solution is zero. Fjørtoft's criterion uses the same integral identity. Howard's semicircle theorem, which confines $c$ to a half-disc, instead uses an identity for $w/(U-c)$. Squire's theorem reduces three-dimensional disturbances to this two-dimensional problem.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 5.4, "Instabilities of Inviscid Shear Flows", Eqs. (5.41)–(5.46) and Squire's theorem, and Section 5.4.1, "Rayleigh's Criterion", Eqs. (5.47)–(5.49), pp. 205–209, with Sections 5.4.2 (Fjortoft's criterion) and 5.4.3 (Howard's semicircle theorem); [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
