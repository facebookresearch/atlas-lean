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

Let $Y=(Y_s)_{s\ge0}$ be the Dickman subordinator, the pure-jump Lévy process with Lévy measure

$$
\frac{\mathbf{1}_{(0,1)}(u)}{u}\,du,
$$

and let $f_s(r)$ be the density of $Y_s$. For every $r>0$, define its exponentially weighted Green function by

$$
G^\vartheta(r):=\int_0^\infty e^{\vartheta s}f_s(r)\,ds.
$$

For $0<r\le1$, equation (3.39) evaluates this Green function explicitly as

$$
G^\vartheta(r)=\int_0^\infty
\frac{e^{(\vartheta-\gamma)s}s\,r^{s-1}}{\Gamma(s+1)}\,ds,
$$

where $\gamma$ is the Euler–Mascheroni constant.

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

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Proposition 3.6 and equations (3.37)–(3.39), (3.52)–(3.56). Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
