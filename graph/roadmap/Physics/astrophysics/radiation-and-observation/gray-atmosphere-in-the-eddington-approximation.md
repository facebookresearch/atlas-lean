# Temperature of a gray atmosphere in the Eddington approximation

Let $\tau \ge 0$ be the gray optical depth measured inward from the surface, and let $J, H, K : [0, \infty) \to \mathbb R$ (the zeroth, first and second angular moments of the radiation intensity, respectively) be continuously differentiable and $S : [0, \infty) \to \mathbb R$ (the source function) continuous. Suppose they satisfy the moment equations

$$\frac{dH}{d\tau} = J - S, \qquad \frac{dK}{d\tau} = H,$$

together with radiative equilibrium $J = S$, the Eddington closure $K = J/3$ on $[0, \infty)$, and the surface condition $J(0) = 2H(0)$ (the two-stream Eddington field with no incident radiation). Then $H$ is a constant $H_0$ and

$$J(\tau) = 3H_0\Big(\tau + \frac23\Big) \qquad (\tau \ge 0).$$

If moreover the atmosphere is in local thermodynamic equilibrium, $S = \sigma T^4/\pi$ with $\sigma > 0$ the Stefan–Boltzmann constant and $T > 0$, and $T_{\mathrm{eff}} > 0$ is defined by the flux $4\pi H_0 = \sigma T_{\mathrm{eff}}^4$, then

$$T(\tau)^4 = \frac34\, T_{\mathrm{eff}}^4\Big(\tau + \frac23\Big),$$

so $T(2/3) = T_{\mathrm{eff}}$ and the surface temperature is $T(0) = 2^{-1/4}\, T_{\mathrm{eff}}$.

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf), slides 4 “Moments for some standard Iν(μ)” (the two-stream field, with $K = J/3$ and $H \approx J/2$ when $I_-/I_+ \ll 1$), 7 “Grey atmospheres” (frequency-independent opacity and the transfer equation $\mu\, dI/d\tau = I - S$ with $S = (1-a)B + aJ$), 8 “Moments of the RT equation for GLPP atmospheres” (the moment equations $dH/d\tau = (1-a)(J-B)$ and $dK/d\tau = H$, and radiative equilibrium giving constant $H$ and $S = B = J$), 9 “The Eddington Approximation(s)” (the closure $J = 3K$, the surface approximation $J(0) = 2H(0)$ from the two-stream example, and $J = 3H\tau + 2H$) and 10 “GLPP + Edd. Application #1: Temperature Stratification” ($B = \sigma T^4/\pi$, $F = 4\pi H = \sigma T_{\mathrm{eff}}^4$, $T^4 = \tfrac34 T_{\mathrm{eff}}^4(\tau + \tfrac23)$, $T(\tfrac23) = T_{\mathrm{eff}}$ and $T(0) = 0.841\, T_{\mathrm{eff}}$).
