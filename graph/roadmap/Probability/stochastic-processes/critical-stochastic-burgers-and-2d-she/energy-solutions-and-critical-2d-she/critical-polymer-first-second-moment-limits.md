# First and second moment limits in the critical window

Let $\mathcal{Z}^{(N)}$ be the rescaled partition flow in the $\vartheta$-critical window, and for $t>0$, $\varphi:\mathbb{R}^2\to\mathbb{R}$ and $\psi\in L^\infty(\mathbb{R}^2)$ write

$$
\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)
:=\iint \varphi(x)\psi(y)\,\mathcal{Z}^{(N)}_{0,t}(dx,dy).
$$

Let $g_t(x):=(2\pi t)^{-1}e^{-|x|^2/(2t)}$, let $G_t^{\mathrm{heat}}(x):=\int_0^t g_s(x)\,ds$, and define

$$
g_t(\varphi,\psi):=\iint \varphi(x)g_t(y-x)\psi(y)\,dx\,dy,
\qquad
\|\varphi\|_{G_t}^2:=\iint \varphi(x)G_t^{\mathrm{heat}}(x-x')\varphi(x')\,dx\,dx'.
$$

With $\gamma$ the Euler–Mascheroni constant, define for $r>0$

$$
G^\vartheta(r):=\int_0^\infty
\frac{e^{(\vartheta-\gamma)s}s\,r^{s-1}}{\Gamma(s+1)}\,ds.
$$

For $t>0$ define

$$
K_t^\vartheta(x,x';y,y')
:=\pi g_{t/4}\!\left(\frac{y+y'-x-x'}{2}\right)
\int_{0<r<u<t}g_r(x'-x)G^\vartheta(u-r)g_{t-u}(y'-y)\,dr\,du
$$

and

$$
V_t^\vartheta(\varphi,\psi)
:=\iiiint \varphi(x)\varphi(x')K_t^\vartheta(x,x';y,y')
\psi(y)\psi(y')\,dx\,dx'\,dy\,dy'.
$$

If $\|\varphi\|_{G_t}<\infty$, then

$$
\lim_{N\to\infty}\mathbb{E}[\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)]
=\frac12 g_{t/2}(\varphi,\psi),
$$

and

$$
\lim_{N\to\infty}\mathbb{E}[\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)^2]
=\frac14 g_{t/2}(\varphi,\psi)^2+\frac12V_t^\vartheta(\varphi,\psi).
$$

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)

## Proof depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [Wiener chaos series of the multiplicative SHE started from a point](../../stochastic-heat-equation-and-kpz/she-chaos-series-from-a-point.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Proposition 3.6 and equations (3.39), (3.52)–(3.56). Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
