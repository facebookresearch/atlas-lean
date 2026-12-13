# Wrapped Floer cohomology via quadratic Hamiltonians and direct limits

The wrapped Floer cohomology $HW^*(L_0, L_1)$ of two conical exact Lagrangians in a Liouville manifold is defined either directly by a single quadratic Hamiltonian $H \sim r^2$ or as the direct limit of linear-slope Floer cohomologies under continuation maps, and the two models are canonically isomorphic.

Let $(\widehat W, \widehat\lambda)$ be a Liouville manifold with $2c_1(\widehat W) = 0$ and let $L_0, L_1 \subset \widehat W$ be exact graded Spin conical Lagrangians over a coefficient field $\mathbb K$ (or $\mathbb Z$).

1. **Quadratic wrapped Floer complex:** Choose a quadratic admissible Hamiltonian $H : \widehat W \to \mathbb R$ ($H(r, y) = r^2$ for $r \ge r_0$) such that all time-$1$ chords in $\mathcal X(L_0, L_1; H)$ are nondegenerate, and a regular cylindrical almost complex structure $J$. The **wrapped Floer cochain complex** $CW^*(L_0, L_1) = \bigoplus_{x \in \mathcal X(L_0, L_1; H)} |\mathfrak o_x|_{\mathbb K}$ carries the differential $\mu^1$ counting rigid index-$1$ perturbed Floer strips modulo $\mathbb R$-translation. Because the geometric energy of a Floer strip from input $x_1$ to output $x_0$ satisfies $E(u) = \mathcal A_H(x_0) - \mathcal A_H(x_1) \ge 0$, the differential $\mu^1$ strictly increases $\mathcal A_H$ on nonconstant strips, and every superlevel set $\{\mathcal A_H \ge c\}$ contains only finitely many chords (since $\mathcal A_H(x) \to -\infty$ as $r \to +\infty$). Hence $\mu^1$ is a finite sum on each generator and satisfies $(\mu^1)^2 = 0$; its cohomology is $HW^*(L_0, L_1) = H^*(CW^*(L_0, L_1), \mu^1)$.

2. **Continuation direct-limit (telescope) model:** Choose a cofinal sequence of linear admissible Hamiltonians $H_1 \le H_2 \le \cdots$ of slopes $w_k \to +\infty$ avoiding the Reeb chord spectrum. Monotone homotopies ($\partial_s H_s \le 0$) induce Floer continuation chain maps $\kappa_k : CF^*(L_0, L_1; H_k) \to CF^*(L_0, L_1; H_{k+1})$ (bounded in $\widehat W$ by the integrated maximum principle). Their homotopy colimit (mapping telescope)

$$
CW^*_{\mathrm{tel}}(L_0, L_1) = \bigoplus_{k=1}^{\infty} CF^*(L_0, L_1; H_k)[q], \qquad q^2 = 0,\; |q| = -1,
$$

with differential $d_{\mathrm{tel}}(x + qy) = \mu^1(x) + (-1)^{|y|}(\kappa_k(y) - y) + q\mu^1(y)$ computes $\varinjlim_{k} HF^*(L_0, L_1; H_k)$.

3. **Comparison isomorphism:** Continuation maps from each linear $H_k$ to the quadratic Hamiltonian $H$ assemble into a canonical quasi-isomorphism $CW^*_{\mathrm{tel}}(L_0, L_1) \xrightarrow{\sim} CW^*(L_0, L_1)$, giving $HW^*(L_0, L_1) \cong \varinjlim_{w \to \infty} HF^*(L_0, L_1; H_w)$.

## Depends on

- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)
- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)

## Proof depends on

- [Integrated maximum principle for wrapped Floer curves](maximum-principle-for-wrapped-floer-solutions.md)
- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)

## Sources

- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, §3.3–3.6, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §2–3, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §4.2, [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
