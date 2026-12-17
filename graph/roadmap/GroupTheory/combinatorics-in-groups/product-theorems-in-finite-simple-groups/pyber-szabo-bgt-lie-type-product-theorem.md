# Pyber–Szabó and Breuillard–Green–Tao product theorem for finite simple groups of Lie type

For every Lie rank $r \ge 1$, there exist constants $\varepsilon(r) > 0$ and $c(r) > 0$ such that every generating subset $A$ of a finite simple group $G$ of Lie type of rank $r$ satisfies either $A^3 = G$ or $|A^3| \ge c(r) |A|^{1 + \varepsilon(r)}$.

For every integer $r \ge 1$, there exist constants $\varepsilon = \varepsilon(r) > 0$ and $c = c(r) > 0$ depending only on the Lie rank $r$ such that for every finite simple group $G$ of Lie type of rank $r$ and every generating subset $A \subseteq G$,

$$A^3 = G \qquad \text{or} \qquad |A^3| \ge c |A|^{1 + \varepsilon}.$$

This simultaneously generalizes Helfgott's product theorems for $\mathrm{SL}_2(\mathbb{F}_p)$ and $\mathrm{SL}_3(\mathbb{F}_p)$ to every untwisted and twisted family of finite simple groups of Lie type of bounded rank, with the full-group endgame $A^3 = G$. Dependence of $\varepsilon$ on the rank $r$ is unavoidable (for example, Pyber and Szabó construct generating sets of size $2^{n-1} + 4$ in $\mathrm{SL}_n(\mathbb{F}_3)$ with $|A^3| < 100 |A|$).

## Depends on

None.

## Proof depends on


- [Larsen–Pink dimensional non-concentration inequality for symmetric subsets](larsen-pink-dimensional-inequality.md)
- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)
- [Nikolov–Pyber triple-product covering theorem for quasirandom groups](nikolov-pyber-triple-product-covering.md)
- [Landazuri–Seitz lower bound on minimal representation degrees of Lie-type simple groups](landazuri-seitz-representation-degree-bound.md)
- [Product theorem for special linear groups](../product-theorem-special-linear.md)
- [Centralizer coset counting in finite groups](centralizer-coset-counting.md)
- [A generating approximate subgroup from small tripling](small-tripling-generating-hull.md)
- [Density transfer under full-group control](full-group-control-density-transfer.md)

## Expansion

1. Use the generating approximate subgroup lemma with $A'=(A\cup A^{-1}\cup\{1\})^3$ and $K=\max\{2,|A|^\varepsilon\}$. Taking $c\le 1$ makes $|A^3|<c|A|^{1+\varepsilon}$ sufficient for the lemma. It gives $|A|\le |A'|\le K^C|A|$ and a $K^C$-approximate subgroup for an absolute constant $C$.
2. Apply escape from proper subvarieties to obtain a regular semisimple element $g$ in a bounded power of $A'$. Identify the maximal torus $T$ in the ambient algebraic group and justify how its points give the centralizer needed for counting in the finite group. Account for twisted families and passage through central quotients.
3. Use the centralizer-coset count for the counting part of the torus lower bound. Supply the general Chevalley characteristic-polynomial map and the conjugacy-class or fiber estimates that turn this count into a quantitative lower bound on the torus intersection, with the bounded powers of $A'$ made explicit. Compare that lower bound with the Larsen–Pink estimate $|A'\cap T|\ll K^{O(1)}|A'|^{r/\dim\mathbf G}$. Justify the propagation and counting of torus intersections needed to force $|A'|\ge |G|^{1-\delta}$ for suitably small $\delta$, or establish the full-group control estimate $|G|\le K^{O_r(1)}|A'|$ that yields density by the control argument.
4. Transfer the resulting density to $A$: use the hull size comparison for a density bound on $A'$, or the density-transfer lemma for full-group control. Choose the growth exponent and constants so that this density, together with the Landazuri–Seitz representation-degree bound, meets the Nikolov–Pyber triple-product covering threshold, accounting for any bounded-order exceptions. Apply covering to the original set to obtain $A^3=G$, not merely $(A')^3=G$.

## Sources

- L. Pyber and E. Szabó, *Growth in finite simple groups of Lie type*, J. Amer. Math. Soc. 29(1) (2016), 95–146, Theorem 4, [DOI: 10.1090/s0894-0347-2014-00821-3](https://doi.org/10.1090/s0894-0347-2014-00821-3).
- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Theorem 2.3 and Corollary 2.4, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- T. Tao, *Expansion in Finite Simple Groups of Lie Type*, Graduate Studies in Mathematics 164, American Mathematical Society (2015), Chapter 4, [DOI: 10.1090/gsm/164](https://doi.org/10.1090/gsm/164).
