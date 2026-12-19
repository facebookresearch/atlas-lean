# Critical-window rescaled partition flow for the 2D directed polymer

Let $(S_n)_{n\ge 0}$ be simple symmetric random walk on $\mathbb{Z}^2$, and let $(\omega(n,z))_{n\in\mathbb{N},\,z\in\mathbb{Z}^2}$ be independent identically distributed random variables with $\mathbb{E}[\omega]=0$, $\mathbb{E}[\omega^2]=1$, and log-moment generating function

$$
\lambda(\beta):=\log \mathbb{E}[e^{\beta\omega}]<\infty
$$

for $0\le \beta\le \beta_0$, for some $\beta_0>0$. For integers $0\le M\le N$ and $w,z\in\mathbb{Z}^2$, define the point-to-point partition function

$$
Z^{\beta,\omega}_{M,N}(w,z)
:=\mathbb{E}_S\!\left[\exp\!\left(\sum_{n=M+1}^{N-1}(\beta\omega(n,S_n)-\lambda(\beta))\right)\mathbf{1}_{\{S_N=z\}}\,\middle|\,S_M=w\right].
$$

Let $\mathbb{Z}^2_{\mathrm{even}}:=\{(z_1,z_2)\in\mathbb{Z}^2:z_1+z_2\text{ is even}\}$, let $\llbracket x\rrbracket$ be a nearest point of $\mathbb{Z}^2_{\mathrm{even}}$ to $x\in\mathbb{R}^2$, and put $\llbracket r\rrbracket:=2\lfloor r/2\rfloor$ for $r\in\mathbb{R}$. Define

$$
R_N:=\sum_{n=1}^N\sum_{z\in\mathbb{Z}^2}\mathbb{P}(S_n=z)^2\sim \frac{\log N}{\pi}.
$$

For $\vartheta\in\mathbb{R}$, a sequence $(\beta_N)$ lies in the $\vartheta$-critical window when

$$
e^{\lambda(2\beta_N)-2\lambda(\beta_N)}-1
=\frac{1}{R_N}\left(1+\frac{\vartheta+o(1)}{\log N}\right).
$$

For $0\le s\le t$, its rescaled partition measure is

$$
\mathcal{Z}^{(N)}_{s,t}(dx,dy)
:=\frac{N}{4}\,Z^{\beta_N,\omega}_{\llbracket Ns\rrbracket,\llbracket Nt\rrbracket}
   (\llbracket\sqrt{N}x\rrbracket,\llbracket\sqrt{N}y\rrbracket)\,dx\,dy.
$$

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, equations (1.1), (1.8)–(1.11). Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
