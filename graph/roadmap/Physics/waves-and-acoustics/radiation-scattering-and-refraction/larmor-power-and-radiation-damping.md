# Larmor power and radiation damping of a bound charge

A nonrelativistic point charge $q$ with acceleration $a$ radiates power $q^2a^2/(6\pi\varepsilon_0c^3)$; a charge oscillating as $x_0\cos\omega t$ radiates mean power $q^2\omega^4x_0^2/(12\pi\varepsilon_0c^3)$, so for $m>0$, $\omega>0$ and $x_0\ne0$ a weakly damped bound charge loses oscillation energy at relative rate $\gamma_{\mathrm{rad}} = q^2\omega^2/(6\pi\varepsilon_0mc^3)$.

Setting: a point charge $q$ with trajectory $\mathbf r(t)$ and speed $|\dot{\mathbf r}|\ll c$, observed at distance $r\to\infty$, with the field given by the vacuum Maxwell equations with the point-charge source (retarded solution); outside the charge the field solves the source-free equations of the linked page (the case $\epsilon = \varepsilon_0$, $\mu = \mu_0$, $\sigma = 0$ of [Maxwell's equations in a linear medium](../rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)). The far field is $\mathbf E = \frac{q}{4\pi\varepsilon_0c^2r}\,\hat{\mathbf n}\times(\hat{\mathbf n}\times\ddot{\mathbf r}(t-r/c))$ to leading order in $1/r$ and in $|\dot{\mathbf r}|/c$, and the outgoing Poynting flux through a large sphere gives

$$P = \frac{q^2|\ddot{\mathbf r}|^2}{6\pi\varepsilon_0c^3}.$$

For $\mathbf r = x_0\cos(\omega t)\,\mathbf e_x$ the time average is $\bar P = q^2\omega^4x_0^2/(12\pi\varepsilon_0c^3)$. If the charge is a lightly damped oscillator of mass $m>0$ and frequency $\omega>0$ with $x_0\ne0$ and energy $\mathcal E = \tfrac12m\omega^2x_0^2$, then $\bar P/\mathcal E = \gamma_{\mathrm{rad}}$; in terms of $r_q = q^2/(4\pi\varepsilon_0mc^2)$, $\gamma_{\mathrm{rad}} = \tfrac23r_q\omega^2/c$.

## Depends on

- [Maxwell's equations in a homogeneous linear medium](../rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Proof depends on

- [Maxwell's equations in a homogeneous linear medium](../rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Expansion

This node is to be broken down. A good expansion adds: (1) retarded potentials of a moving point charge in vacuum and their far-field, low-velocity limit, giving the field above; (2) the Poynting theorem with the energy flux $\varepsilon_0c^2\,\mathbf E\times\mathbf B$; (3) the angular integral $\int_{S^2}\sin^2\vartheta\,d\Omega = 8\pi/3$, giving $P$; (4) the time average of $\cos^2$; (5) the energy-balance definition of the damping rate for a weakly damped oscillator, valid when $\gamma_{\mathrm{rad}}\ll\omega$.

- Prove that $\int_{S^2}\sin^2\vartheta\,d\Omega=\int_0^{2\pi}\!\int_0^\pi\sin^3\vartheta\,d\vartheta\,d\varphi=\frac{8\pi}{3}$ (stated without proof in Feynman, Leighton and Sands, 2010, Vol. I, §32-2).
- Prove that for $x(t)=x_0\cos(\omega t)$ the average of $\ddot x(t)^2$ over one period is $\tfrac12\omega^4x_0^2$ (Feynman, Leighton and Sands, 2010, Vol. I, §32-2).
- Prove that for $x(t)=x_0\cos(\omega t)$ with $\ddot x=-\omega^2x$, the averages over one period of $\tfrac12m\dot x^2$ and of $\tfrac12m\omega^2x^2$ are equal (stated without proof in Feynman, Leighton and Sands, 2010, Vol. I, §32-3).
- Prove that for $x(t)=x_0\cos(\omega t)$, twice the average over one period of $\tfrac12m\dot x^2$ is $\tfrac12m\omega^2x_0^2$ (Feynman, Leighton and Sands, 2010, Vol. I, §32-3).
- Prove that if an energy $\mathcal E(t)>0$ satisfies $d\mathcal E/dt=-\gamma\,\mathcal E$ with a constant $\gamma$, then $\mathcal E(t)=\mathcal E(0)\,e^{-\gamma t}$ (stated without proof in Feynman, Leighton and Sands, 2010, Vol. I, §32-3).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 28-2 and 28-3: [Chapter 28](https://www.feynmanlectures.caltech.edu/I_28.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 32-1 to 32-3: [Chapter 32](https://www.feynmanlectures.caltech.edu/I_32.html).
