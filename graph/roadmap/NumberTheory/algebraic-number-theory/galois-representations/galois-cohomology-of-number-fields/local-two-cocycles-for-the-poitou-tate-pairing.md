# Local two-cocycles for the Poitou–Tate pairing

Let $K$ be a number field and $S$ a finite set of places containing all archimedean places. Write $K_S$ for the maximal extension unramified outside $S$, $G_S=\operatorname{Gal}(K_S/K)$ and $E_S$ for the group of $S$-units in $K_S$. Let $M$ be a finite discrete $G_S$-module with $|M|$ invertible in the ring of $S$-integers of $K$. Put $M^D=\operatorname{Hom}(M,E_S)$. Use continuous cochains and the cup product induced by evaluation $M\times M^D\to E_S$, writing the coefficient groups additively.

Let $\alpha\in Z^1(G_S,M)$ and $\alpha'\in Z^2(G_S,M^D)$ represent classes in $\text{Ш}^1(G_S,M)$ and $\text{Ш}^2(G_S,M^D)$, respectively. A subscript $v$ denotes restriction to the absolute Galois group $G_v$ of $K_v$, using fixed embeddings into $\bar K_v$ and mapping $S$-units into $\bar K_v^\times$.

There exists $\varepsilon\in C^2(G_S,E_S)$ with $d\varepsilon=\alpha\cup\alpha'$. For any such choice and each $v\in S$, choose a local zero-cochain $\beta_v$ in $M$ with $d\beta_v=\alpha_v$. Then

$$
\beta_v\cup\alpha'_v-\varepsilon_v\in Z^2(G_v,\bar K_v^\times).
$$

## Depends on

- [Galois groups with restricted ramification and their modules](galois-groups-with-restricted-ramification.md): the group $G_S$, its local maps, the $S$-units and the dual module.
- [Tate–Shafarevich groups of Galois modules](tate-shafarevich-groups.md)
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md): use evaluation on the coefficient modules and the cochain differential rule.

## Proof depends on

- [Global duality for Galois groups with restricted ramification](global-duality-for-galois-groups-with-restricted-ramification.md): item 2, cohomology of the $S$-units. The precise input is Milne, Corollary 4.18: the $\ell$-primary part of $H^3(G_S,E_S)$ vanishes for every prime $\ell$ dividing $|M|$.

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, Chapter I, [Theorem 4.10(a), pp. 56–57](https://www.jmilne.org/math/Books/ADTnot.pdf#page=64), for the finite module and its dual; [Corollary 4.18, pp. 63–64](https://www.jmilne.org/math/Books/ADTnot.pdf#page=71), and the [explicit description after Remark 4.19, pp. 64–65](https://www.jmilne.org/math/Books/ADTnot.pdf#page=72), for the global primitive and the local differential with the degree-zero cochain first.
