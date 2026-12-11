# Khovanov's universal rank-two Frobenius extension

Khovanov's universal rank-two Frobenius system over $R_{h,t} = \mathbb{Z}[h, t]$ is the algebra $A_{h,t} = R_{h,t}[X]/(X^2 - hX - t)$, unifying standard Khovanov homology, Bar-Natan's equivariant $h$-deformation, and Lee's $t$-deformation in a single graded Frobenius family.

Let $R_{h,t} = \mathbb{Z}[h, t]$ be the bigraded polynomial ring with $\deg_q(h) = -2$ and $\deg_q(t) = -4$. Define the free rank-two $R_{h,t}$-algebra $A_{h,t} = R_{h,t}[X]/(X^2 - hX - t)$ with $\deg_q(1) = +1$ and $\deg_q(X) = -1$, equipped with the structure maps:

- **Unit** $\iota(1) = 1$, **counit** $\varepsilon(1) = 0, \varepsilon(X) = 1$;
- **Multiplication** $m(1 \otimes 1) = 1$, $m(1 \otimes X) = m(X \otimes 1) = X$, $m(X \otimes X) = hX + t$;
- **Comultiplication** $\Delta(1) = 1 \otimes X + X \otimes 1 - h(1 \otimes 1)$, $\Delta(X) = X \otimes X + t(1 \otimes 1)$.

In Bar-Natan's dotted-cobordism category over $R_{h,t}$, this corresponds to keeping the sphere relations ($S$), imposing the deformed dot relation $\bullet^2 = h \bullet + t$, and using the deformed neck-cutting relation $\mathrm{id}_{S^1} = (\mathrm{cup}_\bullet \circ \mathrm{cap}) + (\mathrm{cup} \circ \mathrm{cap}_\bullet) - h(\mathrm{cup} \circ \mathrm{cap})$, giving a graded Frobenius system over $R_{h,t}$ whose specializations recover the standard deformed link homologies. Its three principal specializations are:

1. $(h, t) = (0, 0)$: Khovanov's original graded algebra $A = \mathbb{Z}[X]/(X^2)$;
2. $(h, t) = (h, 0)$ (or $h = 1$ over $\mathbb{F}_2$): Bar-Natan's deformation $A_{\mathrm{BN}} = \mathbb{Z}[h, X]/(X^2 - hX)$;
3. $(h, t) = (0, 1)$ over $\mathbb{Q}$: Lee's filtered deformation $A_{\mathrm{Lee}} = \mathbb{Q}[X]/(X^2 - 1)$.

## Depends on

- [Khovanov's graded rank-two Frobenius algebra](../khovanov-homology/khovanov-graded-frobenius-algebra.md)
- [Bar-Natan local relations: sphere, dot, neck-cutting, torus, and 4Tu](bar-natan-local-relations-and-neck-cutting.md)

## Proof depends on

None.

## Sources

- M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006), 179-190, Section 2 and Section 3, [doi:10.4064/fm190-0-6](https://doi.org/10.4064/fm190-0-6).
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Section 9.3, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
