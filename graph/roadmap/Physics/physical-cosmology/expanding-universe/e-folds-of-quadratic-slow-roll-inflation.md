# E-folds of quadratic slow-roll inflation

With the end point defined by $\epsilon_V=1$, the quadratic potential $V = \tfrac12 m^2\varphi^2$ in the slow-roll system gives a field that falls linearly in time. Starting at $\varphi_i\ge (4\pi G)^{-1/2}$ gives $N = 2\pi G\varphi_i^2 - \tfrac12$ e-folds up to that end point; sixty e-folds require about $3.1$ unreduced Planck masses.

Let $G > 0$, $m > 0$ and $V(\varphi) = \tfrac12 m^2 \varphi^2$. Consider the slow-roll system of a [flat scalar-field cosmology](slow-roll-scalar-field-cosmology.md),

$$
H^2 = \frac{8\pi G}{3} V(\varphi), \qquad 3H\dot\varphi = -V'(\varphi), \qquad H > 0 ,
$$

with initial value $\varphi(0) = \varphi_i > 0$.

1. The solution is $\varphi(t) = \varphi_i - \dfrac{m}{\sqrt{12\pi G}}\, t$ while $\varphi > 0$, and $H(t) = m\sqrt{4\pi G/3}\; \varphi(t)$.
2. $\epsilon_V(\varphi) = \dfrac{1}{4\pi G\varphi^2}$, so the slow-roll accelerating condition $\epsilon_V < 1$ holds exactly while $\varphi > \varphi_e = (4\pi G)^{-1/2}$. The end of inflation is taken at $\epsilon_V(\varphi_e) = 1$.
3. For $\varphi_i > \varphi_e$, the number of e-folds from $\varphi_i$ to $\varphi_e$ is

    $$
    N = \ln\frac{a(t_e)}{a(0)} = 2\pi G\big(\varphi_i^2 - \varphi_e^2\big) = 2\pi G \varphi_i^2 - \frac12 ,
    $$

    reached at $t_e = \sqrt{12\pi G}\, (\varphi_i - \varphi_e)/m$.

4. For $N_0 \ge 0$ and $\varphi_i \ge \varphi_e$ (with $N = 0$ at $\varphi_i = \varphi_e$), $N \ge N_0$ if and only if $\varphi_i \ge \sqrt{(N_0 + \tfrac12)/(2\pi G)}$; for $N_0 = 60$ this is $\varphi_i \ge 3.10\, G^{-1/2}$ to three significant figures. The result does not depend on $m$, which sets only the time scale and the Hubble rate.

The formulas above are exact for the reduced slow-roll system with the specified end point. They are not a prediction for arbitrary solutions of the full field equations: those equations also require an initial velocity, and an initially large kinetic energy need not satisfy the slow-roll assumptions.

## Depends on

- [Slow-roll scalar field cosmology](slow-roll-scalar-field-cosmology.md): the slow-roll system and the parameter $\epsilon_V$

## Proof depends on

- [Slow-roll scalar field cosmology](slow-roll-scalar-field-cosmology.md): the e-fold integral $N = 8\pi G \int V/V'\, d\varphi$

## Expansion

Part 1: $H = m\varphi\sqrt{4\pi G/3}$ for $\varphi > 0$, so $\dot\varphi = -m^2\varphi/(3H) = -m/\sqrt{12\pi G}$, a constant. Part 2: $V'/V = 2/\varphi$. Part 3: $V/V' = \varphi/2$ and $8\pi G \int_{\varphi_e}^{\varphi_i} \varphi/2 \, d\varphi = 2\pi G(\varphi_i^2 - \varphi_e^2)$. Part 4: solve for $\varphi_i$; $\sqrt{60.5/(2\pi)} = 3.103\ldots$, and $N_0 = 0$ gives the threshold $\varphi_e$. Subgoals: the explicit solution of the slow-roll system, the end-of-inflation criterion, and the integral.

## Sources

- David Tong, *Cosmology*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmo.pdf), University of Cambridge, §1.5.3, Eqs. (1.84) and (1.86) (the full system) and Eqs. (1.88)–(1.90) (the slow-roll conditions, started with $\dot\varphi$ small, and the solution $\varphi(t) = \varphi_0 - m^2t/(3\alpha)$ with $\alpha^2 = 4\pi G m^2/3$), in units with $c = 1$; Tong ends inflation at $V \approx \dot\varphi^2$, which gives the constant $-\tfrac13$.
- D. Baumann, "TASI Lectures on Inflation", [arXiv:0907.5424v2](https://arxiv.org/abs/0907.5424v2), §6.3, Eqs. (86)–(89): $\epsilon_V = 2M_{\mathrm{pl}}^2/\varphi^2$, the end point $\epsilon_V = 1$ at $\varphi_e = \sqrt2 M_{\mathrm{pl}}$ and $N = \varphi^2/(4M_{\mathrm{pl}}^2) - \tfrac12$, with the reduced Planck mass $M_{\mathrm{pl}}^2 = 1/(8\pi G)$.
- A. R. Liddle, P. Parsons and J. D. Barrow, "Formalizing the slow-roll approximation in inflation", *Physical Review D* 50 (1994), 7222–7232, [arXiv:astro-ph/9408015v1](https://arxiv.org/abs/astro-ph/9408015v1), §2.1 (the initial velocity is freely specifiable, so the kinetic term can be as large as one wants) and Eq. (2.8) (the attractor $\dot\varphi \simeq -V'/(3H)$).
- A. D. Linde, "Chaotic inflation", *Physics Letters B* 129 (1983), 177–181. [doi:10.1016/0370-2693(83)90837-7](https://doi.org/10.1016/0370-2693%2883%2990837-7)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 9, "Inflation". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-9)
