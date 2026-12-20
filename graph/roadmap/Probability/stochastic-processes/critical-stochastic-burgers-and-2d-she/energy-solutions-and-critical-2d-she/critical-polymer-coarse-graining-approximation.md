# Coarse-graining approximation for critical 2D polymer partition functions

Fix $\vartheta\in\mathbb{R}$ and let $\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)$ be the averaged rescaled partition function in the $\vartheta$-critical window. For $0<\varepsilon<1$, put

$$
K_\varepsilon:=(\log \varepsilon^{-1})^6,
\qquad
M_\varepsilon:=\log\log \varepsilon^{-1}.
$$

Write

$$
\mathbb{Z}_{\mathrm{even}}^3
:=\{(n,z)\in\mathbb{Z}\times\mathbb{Z}^2:n+z_1+z_2\text{ is even}\}.
$$

For a time index $i\in\{1,\ldots,\lfloor\varepsilon^{-1}\rfloor\}$ and a spatial index $a\in\mathbb{Z}^2$, the mesoscopic box of equation (4.1) is

$$
B_{\varepsilon N}(i,a)
:=\left(((i-1)\varepsilon N,i\varepsilon N]
\times((a-(1,1))\sqrt{\varepsilon N},a\sqrt{\varepsilon N}]\right)
\cap\mathbb{Z}_{\mathrm{even}}^3.
$$

A time block is $\vec i=(i,i')$ with $i\le i'$, width $|\vec i|:=i'-i+1$, and distance $\operatorname{dist}(\vec i,\vec j):=j-i'$ for $\vec j=(j,j')$. A space block is $\vec a=(a,a')\in(\mathbb{Z}^2)^2$, with width $|\vec a|:=|a'-a|$ and distance $\operatorname{dist}(\vec a,\vec b):=|b-a'|$ for $\vec b=(b,b')$. The allowed time-space blocks are

$$
\mathbb{T}_\varepsilon
:=\{(\vec i,\vec a):|\vec i|\le K_\varepsilon,
\ |\vec a|\le M_\varepsilon\sqrt{|\vec i|}\}.
$$

For boundary indices $b,c\in\mathbb{Z}^2$, a sequence $(\vec i_1,\ldots,\vec i_r)$ obeys the no-close-triples constraints when

$$
K_\varepsilon\le i_1,
\quad i'_r\le\lfloor\varepsilon^{-1}\rfloor-K_\varepsilon,
\quad |\vec i_j|\le K_\varepsilon,
\quad \operatorname{dist}(\vec i_{j-1},\vec i_j)\ge K_\varepsilon,
$$

and the corresponding sequence $(\vec a_1,\ldots,\vec a_r)$ obeys the diffusive constraints when

$$
|\vec a_j|\le M_\varepsilon\sqrt{|\vec i_j|},
\qquad
\operatorname{dist}(\vec a_{j-1},\vec a_j)
\le M_\varepsilon\sqrt{\operatorname{dist}(\vec i_{j-1},\vec i_j)},
$$

for the applicable indices, together with

$$
|a_1-b|\le M_\varepsilon\sqrt{i_1},
\qquad
|c-a'_r|\le M_\varepsilon
\sqrt{\lfloor\varepsilon^{-1}\rfloor-i'_r}.
$$

Let $q_{m,n}(x,y):=\mathbb{P}(S_n=y\mid S_m=x)$ and
$\xi_N(n,z):=e^{\beta_N\omega(n,z)-\lambda(\beta_N)}-1$. If
$(d,x)\in B_{\varepsilon N}(i,a)$, let

$$
U_{\varepsilon N}(a)
:=\bigcup_{|\widetilde a-a|\le M_\varepsilon}S_{\varepsilon N}(\widetilde a),
$$

where $S_{\varepsilon N}(\widetilde a)$ is the spatial square in
$B_{\varepsilon N}(i,\widetilde a)$. The diffusively truncated point-to-point chaos is zero for $y\notin U_{\varepsilon N}(a)$, while for $y\in U_{\varepsilon N}(a)$ it is

$$
Z^{\mathrm{diff}}_{d,f}(x,y)
:=q_{d,f}(x,y)
+\sum_{k\ge1}\ \sum_{\substack{d<n_1<\cdots<n_k<f\\
z_1,\ldots,z_k\in U_{\varepsilon N}(a)}}
q_{d,n_1}(x,z_1)\xi_N(n_1,z_1)
\prod_{j=2}^k
q_{n_{j-1},n_j}(z_{j-1},z_j)\xi_N(n_j,z_j)
q_{n_k,f}(z_k,y).
$$

Set

$$
X^{\mathrm{diff}}_{d,f}(x,y)
:=\begin{cases}
\xi_N(d,x)\mathbf{1}_{\{y=x\}},&f=d,\\
\xi_N(d,x)Z^{\mathrm{diff}}_{d,f}(x,y)\xi_N(f,y),&f\ge d+1.
\end{cases}
$$

For $(\vec i,\vec a)=((i,i'),(a,a'))\in\mathbb{T}_\varepsilon$, Definition 4.6 and equation (4.11) define the centered coarse-grained disorder variable by

$$
\Theta^{\mathrm{cg}}_{N,\varepsilon}(\vec i,\vec a)
:=\begin{cases}
\displaystyle
\frac{2}{\varepsilon N}
\sum_{\substack{(d,x)\in B_{\varepsilon N}(i,a),\\
(f,y)\in B_{\varepsilon N}(i,a')\\ d\le f}}
X^{\mathrm{diff}}_{d,f}(x,y),&i=i',\\[2ex]
\displaystyle
\frac{2}{\varepsilon N}
\sum_{\substack{(d,x)\in B_{\varepsilon N}(i,a)\\
b\in\mathbb{Z}^2,
 |b-a|\le M_\varepsilon,
(f,y)\in B_{\varepsilon N}(i,b)\\
(f',y')\in B_{\varepsilon N}(i',a')\\
b'\in\mathbb{Z}^2,
 |b'-a'|\le M_\varepsilon,
(d',x')\in B_{\varepsilon N}(i',b')\\
|b'-b|\le M_\varepsilon\sqrt{i'-i}\\
d\le f,
 d'\le f'}}
X^{\mathrm{diff}}_{d,f}(x,y)
q_{f,d'}(y,x')X^{\mathrm{diff}}_{d',f'}(x',y'),&i<i'.
\end{cases}
$$

For locally integrable $\varphi,\psi:\mathbb{R}^2\to\mathbb{R}$ define the cell averages

$$
\varphi_\varepsilon(b):=\int_{(b-(1,1),b]}\varphi(\sqrt\varepsilon x)\,dx,
\qquad
\psi_\varepsilon(c):=\int_{(c-(1,1),c]}\psi(\sqrt\varepsilon y)\,dy.
$$

For a family $\Theta=(\Theta(\vec i,\vec a))_{(\vec i,\vec a)\in\mathbb{T}_\varepsilon}$, equation (4.8) defines the coarse-grained multilinear polynomial

$$
\begin{aligned}
\mathcal{Z}^{\mathrm{cg}}_{\varepsilon,1}(\varphi,\psi\mid\Theta)
:= {}& \frac12 g_{1/2}(\varphi,\psi)\\
&+\frac\varepsilon2
\sum_{1\le r\le(\log\varepsilon^{-1})^2}
\sum_{b,c\in\mathbb{Z}^2}
\sum_{\substack{(\vec i_1,\ldots,\vec i_r)\text{ satisfying the no-close-triples constraints}\\
(\vec a_1,\ldots,\vec a_r)\text{ satisfying the diffusive constraints}}}
\varphi_\varepsilon(b)g_{i_1/2}(a_1-b)\Theta(\vec i_1,\vec a_1)\\
&\qquad\times
\prod_{j=2}^r
g_{(i_j-i'_{j-1})/2}(a_j-a'_{j-1})
\Theta(\vec i_j,\vec a_j)
\,g_{(\lfloor\varepsilon^{-1}\rfloor-i'_r)/2}(c-a'_r)
\psi_\varepsilon(c).
\end{aligned}
$$

For general $t$, $\mathcal{Z}^{\mathrm{cg}}_{\varepsilon,t}$ uses the same definition with $\frac12g_{t/2}(\varphi,\psi)$ replacing $\frac12g_{1/2}(\varphi,\psi)$ and $\lfloor t/\varepsilon\rfloor$ replacing $\lfloor\varepsilon^{-1}\rfloor$ in the terminal constraints and heat kernel. In Theorem 4.7 take $\Theta=\Theta^{\mathrm{cg}}_{N,\varepsilon}$.

For every $T>0$ there is $C=C(T)<\infty$ such that, for all sufficiently small $\varepsilon$,

$$
\limsup_{N\to\infty}
\left\|\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)
-\mathcal{Z}^{\mathrm{cg}}_{\varepsilon,t}
 (\varphi,\psi\mid\Theta^{\mathrm{cg}}_{N,\varepsilon})\right\|_{L^2}^2
\le C\left(
\|\varphi\|_{G_{K_\varepsilon\varepsilon}}^2
+\frac{\|\varphi\|_{G_T}^2}{\sqrt{\log \varepsilon^{-1}}}
\right)\|\psi\|_\infty^2,
$$

uniformly for $0\le t\le T$, $\psi\in L^\infty(\mathbb{R}^2)$, and $\varphi$ with $\|\varphi\|_{G_T}<\infty$. In particular the right-hand side tends to zero as $\varepsilon\downarrow0$.

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)

## Proof depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)

## Expansion

Expand the source's three-step $L^2$ proof in Section 5: Lemma 5.1 imposes the no-close-triples time constraints, Lemma 5.6 imposes the diffusive constraints and truncations, and Lemma 5.8 performs the random-walk-to-heat-kernel replacement.

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Theorem 4.7, Remark 4.5, Definitions 4.1–4.6, equations (4.1)–(4.12), and Sections 5.1–5.3. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
