# The planar Widom–Rowlinson gas in a finite region

Let $R>0$ and $z>0$. In a bounded measurable region $\Lambda\subset\mathbb R^2$,
the two species $A$ and $B$ both have activity $z$. For $m,n\ge 0$ particles at
positions $x=(x_1,\ldots,x_m)$ and $y=(y_1,\ldots,y_n)$, respectively, define

$$
U_{m,n}(x,y)=
\begin{cases}
0 & \text{if }\|x_i-y_j\|_2\ge R\text{ for every }i,j,\\
+\infty & \text{otherwise}.
\end{cases}
$$

There is no restriction within either species. With no exterior particles the
free grand partition function is

$$
\Xi_\Lambda^{\mathrm{WR}}(z)=
\sum_{m,n\ge 0}\frac{z^{m+n}}{m!\,n!}
\int_{\Lambda^m\times\Lambda^n} e^{-U_{m,n}(x,y)}\,dx\,dy .
$$

Use Lebesgue measure, $e^{-\infty}=0$ and unit mass for the empty tuple.
The free law assigns the displayed weights divided by $\Xi_\Lambda^{\mathrm{WR}}(z)$
to the configurations, forgetting the order within each species. For a region
of area zero only the empty configuration has positive probability.

## Depends on

- [Continuum grand-canonical partition function](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): activity and factorial convention, applied separately to each species.
- [Canonical radial weight](../../gibbs-states-and-phase-transitions/continuum-radial-potentials/canonical-radial-weight.md): zero weight for a hard-core violation.
- [Finite Poisson point process](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md): the two reference laws, in unnormalized tuple notation here.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), p. 1040, first paragraph (exclusion distance and equal activities).
- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), p. 14, (14)–(16), and §4.4, p. 21 (product Poisson reference and free boundary).
- D. Dereudre, [*Introduction to the theory of Gibbs point processes*](https://arxiv.org/pdf/1701.08105v2), mini-course (2018), §1.1, pp. 6–7 (Poisson counts and conditional positions).
