# Residual intensity of a Milne–Eddington absorption line

In the Milne–Eddington model of a pure-absorption line formed in local thermodynamic equilibrium, with a Planck function linear in continuum optical depth and a depth-independent line-to-continuum opacity ratio $\beta$, the line's residual intensity is $(a + b\mu/(1 + \beta))/(a + b\mu)$.

Let $\tau_c \ge 0$ be the continuum optical depth, $\beta_\nu \ge 0$ the ratio of line to continuum absorption coefficient at frequency $\nu$, constant with depth, so the optical depth at $\nu$ is $\tau_\nu = (1 + \beta_\nu)\tau_c$, and assume no scattering, so the source function in both line and continuum is the Planck function $B = a + b\tau_c$ with $a > 0$, $b \ge 0$. Consider one continuum intensity and a family of line intensities indexed by every real $\beta_\nu \ge 0$. In line optical depth $t$, the source is $B(t/(1+\beta_\nu))$; in continuum optical depth $t$, it is $B(t)$. For every $\mu \in (0,1]$, assume that each intensity is differentiable on $[0,\infty)$, satisfies the transfer equation $\mu\,dI/dt = I-S$ in its own optical depth, with the derivative taken within $[0,\infty)$ and hence the right derivative at the surface, and satisfies $e^{-t/\mu}I(t,\mu)\to 0$ as $t\to\infty$. For a fixed opacity ratio, write $I_\nu(t,\mu)$ for the corresponding line intensity. Then for $\mu \in (0, 1]$ the emergent intensities are

$$I_\nu(0, \mu) = a + \frac{b\mu}{1 + \beta_\nu}, \qquad I_c(0, \mu) = a + b\mu.$$

Use the angular flux convention $F_\nu=2\pi\int_0^1 I_\nu(0,\mu)\mu\,d\mu$ and $F_c=2\pi\int_0^1 I_c(0,\mu)\mu\,d\mu$. Both angular integrands are integrable, and the fluxes are

$$F_\nu=\pi\left(a+\frac{\tfrac23 b}{1+\beta_\nu}\right),\qquad F_c=\pi\left(a+\tfrac23 b\right).$$

Define the residual intensity by $r_\nu(\mu)=I_\nu(0,\mu)/I_c(0,\mu)$ and the residual flux by $R_\nu=F_\nu/F_c$. The residual intensity and residual flux are

$$r_\nu(\mu) = \frac{a + b\mu/(1 + \beta_\nu)}{a + b\mu}, \qquad R_\nu = \frac{a + \tfrac23 b/(1 + \beta_\nu)}{a + \tfrac23 b},$$

and $0 < R_\nu \le 1$. $R_\nu$ is nonincreasing in $\beta_\nu$ on $[0,\infty)$, equals $1$ when $\beta_\nu = 0$ or $b = 0$ (no line without a temperature gradient), and tends to $a/(a + \tfrac23 b) > 0$ as $\beta_\nu \to \infty$: the core of a strong absorption line keeps a finite residual flux.

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf), the Milne–Eddington equation and its pure-absorption case.
- S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México, 2020, [Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf), the Eddington–Barbier relation and the Eddington–Milne model.
