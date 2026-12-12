# Wrapped Fukaya categories of punctured surfaces via gentle algebras

For any graded marked surface admitting a full formal arc system $\mathcal A$, the arcs generate the partially wrapped Fukaya category and their endomorphism $A_\infty$-algebra is formal and isomorphic to the graded gentle algebra $A(\Gamma)$; for unstopped punctured surfaces, higher $A_\infty$-products count immersed disks bounded by arcs and recover the fully wrapped Fukaya category.

Let $(\Sigma, M, \eta)$ be a graded marked surface over a field $\mathbb K$.

1. **Formality for full formal arc systems (Haiden–Katzarkov–Kontsevich; Lekili–Polishchuk):** Suppose every boundary component of $\Sigma$ carries at least one stop in $M$ and $\mathcal A$ is a full formal arc system cutting $\Sigma$ into disks each containing one stop (with dual ribbon graph $\Gamma$). Then the arcs of $\mathcal A$ generate $\mathcal W(\Sigma, M; \eta)$, all higher $A_\infty$-products $\mu^d$ ($d \ge 3$) vanish on $\bigoplus_{a, b \in \mathcal A} \operatorname{Hom}(a, b)$ (because every immersed polygon would have to cross a stop or collapse to a boundary path), and the endomorphism algebra is strictly isomorphic to the graded gentle algebra $A(\Gamma)$, yielding a triangulated equivalence

$$
D^\pi \mathcal W(\Sigma, M; \eta) \xrightarrow{\;\sim\;} \operatorname{Perf}\bigl(A(\Gamma)\bigr).
$$

2. **Localization to unstopped punctured surfaces and $A_\infty$ gentle categories (Bocklandt; HKK):** Removing stops on boundary components corresponds algebraically to Drinfeld–Verdier localization of $\operatorname{Perf}(A(\Gamma))$ at the boundary arcs around those punctures (equivalently, equipping the quiver of a spanning arc system of the punctured surface $\Sigma \setminus P$ with higher operations $\mu^k$ counting immersed unpunctured $k$-gons bounded by arcs). This yields a combinatorial $A_\infty$ gentle-algebra model computing $D^\pi \mathcal W(\Sigma \setminus P; \eta)$ for every punctured surface of negative Euler characteristic $\chi(\Sigma \setminus P) < 0$.

## Depends on

- [Graded gentle algebras associated to ribbon graphs](graded-gentle-algebras-from-ribbon-graphs.md)
- [Topological Fukaya category as global sections of a ribbon-graph cosheaf](topological-fukaya-category-and-cosheaf-of-ribbon-graphs.md)

## Proof depends on

- [Graded gentle algebras associated to ribbon graphs](graded-gentle-algebras-from-ribbon-graphs.md)
- [Topological Fukaya category as global sections of a ribbon-graph cosheaf](topological-fukaya-category-and-cosheaf-of-ribbon-graphs.md)

## Expansion

An expansion of the gentle-algebra description breaks into:

- **Arc generation and vanishing of $\mu^{\ge 3}$:** proving that cutting $\Sigma$ along $\mathcal A$ leaves only $1$-stop disks (blocking all immersed $(d+1)$-gons for $d \ge 3$) and verifying that boundary-angle compositions obey the gentle quadratic monomial relations;
- **Classification of indecomposable objects (HKK §4):** identifying twisted complexes over $A(\Gamma)$ with graded immersed curves with local systems (string and band modules over gentle algebras);
- **Stop removal and unstopped $A_\infty$-products:** proving that removing a stop induces localization at the corresponding boundary arc (Haiden–Katzarkov–Kontsevich §3.4; Ganatra–Pardon–Shende) and matching Bocklandt's $A_\infty$ gentle-category model on punctured surfaces.

## Sources

- F. Haiden, L. Katzarkov, and M. Kontsevich, *Flat surfaces and stability structures*, Publ. Math. Inst. Hautes Études Sci. 126 (2017), 247–318, §3.4 (Quivers with quadratic monomial relations and localization), [doi:10.1007/s10240-017-0095-y](https://doi.org/10.1007/s10240-017-0095-y).
- Y. Lekili and A. Polishchuk, *Derived equivalences of gentle algebras via Fukaya categories*, Math. Ann. 376 (2020), 187–225, Theorem 1.1 and §2, [doi:10.1007/s00208-019-01894-5](https://doi.org/10.1007/s00208-019-01894-5).
- R. Bocklandt, *Noncommutative mirror symmetry for punctured surfaces*, Trans. Amer. Math. Soc. 368 (2016), 429–469, Theorem 4.2 and §5, [doi:10.1090/tran/6375](https://doi.org/10.1090/tran/6375).
