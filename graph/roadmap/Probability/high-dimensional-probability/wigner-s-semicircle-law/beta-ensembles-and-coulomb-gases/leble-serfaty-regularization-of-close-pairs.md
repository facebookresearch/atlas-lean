# Regularizing close pairs in a finite point configuration

Fix a Leblé–Serfaty interaction kernel $g$ in $\mathbb R^d$, a side length $R>1$, and a rectangle $K$ with $Q_R\subseteq K\subseteq Q_{2R}$, where $Q_R$ is the centered cube of side $R$. For $0<\tau<1$, there is a measurable multivalued map $\Phi^{\rm reg}_{\tau,R}$ on finite configurations in $K$. Each image configuration $C'$ has the same number of points as its input $C$. For fixed $R$ the distance from input to image in the configuration metric of (2.19), which induces vague convergence, tends to zero as $\tau\downarrow0$, uniformly over all inputs in $K$ and all choices of $C'$.

Write $N_\ell(i;C)$ for the count of $C$ in the closed cube with side $\ell$ and center $i$. If $8\tau\le\eta<1/2$, the new short-pair sum satisfies

$$
\sum_{\substack{p\ne q\in C'\\|p-q|\le\eta}}g(p-q)
\le c\,g(\tau)\sum_{i\in6\tau\mathbb Z^d}(N_{12\tau}(i;C)^2-1)_+
+\sum_{\substack{p\ne q\in C\\\tau\le|p-q|\le2\eta}}g(p-q),
$$

where $(a)_+=\max(a,0)$ and $c$ depends only on $d,s$ (with $s=0$ in the logarithmic cases). This estimate does not assert a configuration-independent separation distance.

## Depends on

- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- None.

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §2.6.2, equation (2.19), and §5.3.1, Lemma 5.9 (1)–(3), equations (5.36)–(5.37) (p. 39).
