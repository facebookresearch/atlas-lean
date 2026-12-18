# Inviscid normal modes of plane Couette flow

For the linear velocity profile of plane Couette flow, with nonzero shear, the Rayleigh equation with impermeable walls (the vertical velocity vanishing at both walls) has no smooth eigenfunction for any complex phase speed. Continuous solutions with a kink are admitted when the factor multiplying the second derivative vanishes at the kink, which forces the phase speed to equal the flow speed there; these modes are neutral, and every height inside the channel is the kink of one of them.

Let $h > 0$, $\alpha \in \mathbb R$ with $\alpha \neq 0$, and $k > 0$, and let $U(z) = \alpha z$ on $[-h, h]$, the profile of plane Couette flow of an ideal fluid between walls at $z = \pm h$. For a two-dimensional disturbance proportional to $e^{ik(x - ct)}$ with complex phase speed $c$, the Rayleigh equation of [Rayleigh's inflection-point criterion](../rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md), with impermeable walls, becomes for this profile

$$(\alpha z - c)\big(w''(z) - k^2w(z)\big) = 0, \qquad w(-h) = w(h) = 0,$$

for the amplitude $w$ of the vertical velocity. Call a function $w : [-h, h] \to \mathbb C$ a kinked solution with phase speed $c$ if it is continuous, not identically zero, vanishes at $z = \pm h$, and there is a finite set $S \subset (-h, h)$ with $\alpha z - c = 0$ for every $z \in S$ such that $w$ is twice differentiable on $[-h, h] \setminus S$ and satisfies the equation there. Then:

1. For every $c \in \mathbb C$, the only solution $w \in C^2([-h, h]; \mathbb C)$ of this problem is $w = 0$.

2. Let $z_c \in (-h, h)$ and $A \in \mathbb C$ with $A \neq 0$, and let

    $$w(z) = \begin{cases} A\,\sinh\big(k(h - z_c)\big)\sinh\big(k(z + h)\big), & -h \le z \le z_c, \\ A\,\sinh\big(k(z_c + h)\big)\sinh\big(k(h - z)\big), & z_c \le z \le h . \end{cases}$$

    Then $w$ is continuous on $[-h, h]$, not identically zero, vanishes at $z = \pm h$, satisfies $w'' = k^2w$ on $[-h, z_c)$ and on $(z_c, h]$, and has one-sided derivatives at $z_c$ that differ. For $c \in \mathbb C$, it is a kinked solution with phase speed $c$ if and only if $c = \alpha z_c$.

3. Consequently, every real $c$ with $|c| < |\alpha|h$ is the phase speed of such a neutral mode, which travels with the flow speed $U(z_c) = \alpha z_c$ at its kink.

## Depends on

- [Rayleigh's inflection-point criterion](../rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)
- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): for real $c$, $|e^{ik(x - ct)}| = 1$, so the kinked modes keep a constant amplitude.

## Remarks

The source's claims beyond the statement above. The source states, without giving the argument, that the next orders of the perturbation expansion do not turn these neutral modes into growing ones (Section 5.4.4, p. 214). Separately, for the viscous problem, in which the disturbance obeys the no-slip conditions at the plates (p. 216), it states that plane Couette flow is linearly stable, at every Reynolds number (pp. 214 and 218). It sets this against experiments and simulations, in which the flow becomes turbulent once the Reynolds number passes roughly 400, set off by disturbances of finite size (pp. 214 and 218).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.4.4, "Couette Flow Revisited", the Rayleigh equation (5.58) for a linear profile, the absence of smooth solutions vanishing at both walls and the continuous family of neutral modes, pp. 213–214, and the closing discussion of Section 5.5.1, p. 218; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
