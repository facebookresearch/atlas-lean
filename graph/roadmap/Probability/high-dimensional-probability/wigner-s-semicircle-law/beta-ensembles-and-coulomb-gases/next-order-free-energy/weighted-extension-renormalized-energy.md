# Leblé–Serfaty renormalized energy in the weighted extension

Use $g=-\log|\cdot|$ in the logarithmic cases in dimensions one and two, and $g=|\cdot|^{-s}$ in the Riesz cases with $d\ge1$ and $0<s<d$, $s\ge d-2$. Set $s=0$ in the logarithmic cases. The ambient space is $\mathbb R^{d+k}$, with $X=(x,y)$ and $x\in\mathbb R^d$. In Log2 and higher-dimensional Coulomb ($s=d-2$, $d\ge3$), use $k=0$ and weight $w=1$. In Log1 use $k=1$ and $w=1$. In the other Riesz cases use $k=1$ and $w(y)=|y|^{s-d+1}$. Equivalently the exponent $\gamma$ satisfies $d-2+k+\gamma=s$. Write $c_{d,s}$ for the positive constant in $-\operatorname{div}(w\nabla g)=c_{d,s}\delta_0$, where $g$ uses the ambient distance.

For a locally finite point configuration $\mathcal C$ in $\mathbb R^d$ and background density $m\ge0$, the compatible fields $E$ are the locally $L^p$ fields satisfying

$$
-\operatorname{div}(wE)=c_{d,s}\left(\sum_{x\in\mathcal C}\delta_{(x,0)}-m\,\delta_{\mathbb R^d}\right)
$$

in distributions, where $\delta_{\mathbb R^d}$ denotes Lebesgue measure on the embedded plane $\mathbb R^d\times\{0\}$. Choose $p>1$ with $p<\min(2,2/(\gamma+1),(d+k)/(s+1))$. For $0<\eta<1$, set $f_\eta=g-\min(g,g(\eta))$ and $E_\eta(X)=E(X)-\sum_{x\in\mathcal C}\nabla f_\eta(X-(x,0))$. Here $g(\eta)$ denotes the radial value at radius $\eta$. For a cube $Q_R$ of side $R$ centered at zero in $\mathbb R^d$, with sides parallel to the axes, set

$$
\mathcal W(E,m)=\lim_{\eta\downarrow0}\left(\limsup_{R\to\infty}\frac{1}{R^d}\int_{Q_R\times\mathbb R^k}w|E_\eta|^2-m c_{d,s}g(\eta)\right).
$$

The configuration energy $\mathbb W(\mathcal C,m)$ is $c_{d,s}^{-1}$ times the infimum of $\mathcal W(E,m)$ over compatible fields, with empty infimum $+\infty$. For a point-process law $P$ the corresponding energy $\widetilde{\mathbb W}(P,m)$ is the expectation of $\mathbb W(\mathcal C,m)$ for $\mathcal C$ with law $P$.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](../d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md), for the three interaction regimes.
- [Tagged empirical field and specific relative entropy of point processes](../tagged-empirical-field-and-specific-relative-entropy.md), for the configuration-space convention.

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), §§2.3–2.4, (2.8)–(2.11), §2.6.4, (2.21)–(2.22), and §§2.7.1, 2.7.3–2.7.4, (2.23)–(2.25), pp. 13, 16–18.
