# Continuous bounded cohomology of a locally compact group

The continuous bounded cohomology $H^n_{\mathrm{cb}}(G; V)$ of a locally compact group $G$ with coefficients in a separable Banach $G$-module $V$ is realized isometrically by the $G$-invariant continuous bounded homogeneous cochains $C_{\mathrm{b}}(G^{n+1}, V)^G$.

**Definition (Burger–Monod, 1999, 2002).** Let $G$ be a locally compact second countable Hausdorff group and let $V$ be a separable Banach $G$-module (the page assumes $G$ second countable and real scalars; for a general coefficient $G$-module $V$, Burger–Monod 2002 defines $H^n_{\mathrm{cb}}(G; V)$ via the weak-$*$ measurable resolution $L^\infty_{\mathrm{w}^*}(G^{n+1}, V)^G$, which agrees isometrically with $C_{\mathrm{b}}(G^{n+1}, V)^G$ when $V$ is separable). For each integer $n \ge 0$, let $C_{\mathrm{b}}(G^{n+1}, V)$ be the Banach space of continuous bounded maps $f \colon G^{n+1} \to V$ equipped with the supremum norm

$$
\|f\|_\infty = \sup_{(g_0, \dots, g_n) \in G^{n+1}} \|f(g_0, \dots, g_n)\|_V < \infty
$$

and the isometric left $G$-action

$$
(g \cdot f)(g_0, \dots, g_n) = g \cdot f(g^{-1}g_0, \dots, g^{-1}g_n).
$$

The homogeneous coboundary

$$
(\delta^n f)(g_0, \dots, g_{n+1}) = \sum_{i=0}^{n+1} (-1)^i f(g_0, \dots, \widehat{g_i}, \dots, g_{n+1})
$$

restricts to a bounded $G$-equivariant differential on the subcomplex of $G$-invariants $C_{\mathrm{b}}(G^{\bullet+1}, V)^G$. The **$n$-th continuous bounded cohomology** of $G$ with coefficients in $V$ is the quotient space

$$
H^n_{\mathrm{cb}}(G; V) = \frac{\ker\bigl(\delta^n \colon C_{\mathrm{b}}(G^{n+1}, V)^G \to C_{\mathrm{b}}(G^{n+2}, V)^G\bigr)}{\mathrm{im}\bigl(\delta^{n-1} \colon C_{\mathrm{b}}(G^n, V)^G \to C_{\mathrm{b}}(G^{n+1}, V)^G\bigr)}
$$

(with $\mathrm{im}\,\delta^{-1} = \{0\}$), equipped with the quotient $\ell^\infty$-seminorm.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Sources

- Marc Burger and Nicolas Monod, *Bounded cohomology of lattices in higher rank Lie groups*, J. Eur. Math. Soc. 1 (1999), 199–235, [DOI 10.1007/s100970050007](https://doi.org/10.1007/s100970050007); [author PDF](https://people.math.ethz.ch/~burger/pub/1999_Bounded_cohomology_of_lattices.pdf), Section 2, Proposition 2.4, pp. 204–207.
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Introduction and Section 1.7, p. 243.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 1, Definition 1.2 (discrete case).
