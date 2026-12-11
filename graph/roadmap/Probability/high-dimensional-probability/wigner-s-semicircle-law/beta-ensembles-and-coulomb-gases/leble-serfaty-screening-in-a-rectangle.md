# Screening an electric field in a rectangle

Fix one of the Leblé–Serfaty kernels $g$, with $s=0$ in the logarithmic cases. In the Coulomb cases use $k=0$ and weight $1$; otherwise use $k=1$ and weight $|y|^\gamma$ on $\mathbb R^d\times\mathbb R$, where $d-2+k+\gamma=s$. Write $c_{d,s}$ for the normalization $-\operatorname{div}(|y|^\gamma\nabla g)=c_{d,s}\delta_0$ in the extended space, interpreting the weight as $1$ when $k=0$. Let $Q_R=[-R/2,R/2]^d$. Compatibility means $-\operatorname{div}(|y|^\gamma E)=c_{d,s}(C-\mu\delta_{\mathbb R^d})$ in the cell times $\mathbb R^k$, where $C$ denotes the point-counting measure and the background $\mu(x)\,dx$ lies on $y=0$. Write $E_\eta=E-\sum_{p\in C}\nabla(g-\min(g,g(\eta)))(\cdot-(p,0))$ for the truncated field, with $g(\eta)$ the radial value at $\eta$.

Fix positive lower and upper density bounds $\underline m,\overline m$. There exist $R_0,\eta_0>0$ depending only on $d,\overline m$ and a constant $C_0$ depending only on $d,s,\underline m,\overline m$ as follows. For $M>1$, $0<\varepsilon<1$, require $R>\max(R_0/\varepsilon^2,C_0R_0M/\varepsilon^3)$ and also

$$
R>\begin{cases}
C_0R_0M^{1/2}\varepsilon^{-d-3/2},&k=0,\\
\max\bigl(C_0R_0M^{1/(1-\gamma)}\varepsilon^{(-1-2d+\gamma)/(1-\gamma)},
 R_0\varepsilon^{2\gamma/(1-\gamma)}\bigr),&k=1.
\end{cases}
$$

Take a hyperrectangle $K$ with $Q_R\subseteq K\subseteq Q_{(1+\varepsilon)R}$ and a Hölder density $\mu\in C^{0,\kappa}(K)$ between the two bounds, with $\int_K\mu(x)\,dx$ an integer. Take a point configuration $C$ in $Q_R$, $0<\eta<\min(\eta_0/2,1/2)$, and a compatible $E$ there. Assume the truncated energy on $Q_R\times[-R,R]^k$ is at most $MR^d$. If $k=1$, require also that the integral of $|y|^\gamma|E|^2$ on $Q_R\times(\mathbb R\setminus(-\varepsilon^2 R/2,\varepsilon^2 R/2))$ be at most $\varepsilon^4R^d$.

There is a measurable family of screened configurations $C^{\rm scr}$ in $K$, and a partition of $K$ into an old and a new region. The old region contains all points of $Q_R$ at distance at least $2\varepsilon R$ from its boundary, and the configurations agree on that region. Each $C^{\rm scr}$ has exactly $\int_K\mu\,dx$ points, stays at distance at least $\eta_0$ from $\partial K$, and the points in the new region stay at distance at least $\eta_0$ from every other point. Every ordered distinct pair in $C^{\rm scr}$ with separation at most $2\eta$ is an original pair in the old region. The sum of $g(p-q)$ over such pairs therefore does not increase: some original close pairs can be discarded, and the kernel is nonnegative at these separations. Each screened configuration has a compatible field $E^{\rm scr}$ with zero normal component on $\partial K\times\mathbb R^k$ and

$$
\int_{K\times\mathbb R^k}|y|^\gamma|E^{\rm scr}_\eta|^2\le I+J+\sqrt{IJ},
\quad I=\int_{Q_R\times[-R,R]^k}|y|^\gamma|E_\eta|^2+C_1g(\eta)M\varepsilon R^d,
\quad J=C_1 R^{d+3-\gamma}\|\mu\|_{C^{0,\kappa}(K)}^2,
$$

with a constant $C_1$ depending only on $d,s,\underline m,\overline m$.

## Depends on

- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Proof depends on

- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §2.3 (p. 13); §5.1.1 and Proposition 5.1 (pp. 30–31), equations (5.4)–(5.12) and (5.14), including footnote 13. For the short-pair conclusion use the absence of new close pairs in the proof on p. 32; the equality printed in (5.13) is not needed.
