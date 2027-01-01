# The filtration-one line of the mod-2 Adams spectral sequence

Use the classical mod-$2$ Adams spectral sequence for the sphere spectrum,
with filtration $s$ and internal degree $t$. Write $\mathcal A_2$ for the
mod-$2$ Steenrod algebra and $\xi_1$ for the degree-one polynomial generator
of its Milnor dual. For every integer $t$,

$$
E_2^{1,t}=\operatorname{Ext}_{\mathcal A_2}^{1,t}(\mathbb F_2,\mathbb F_2)
=\begin{cases}
\mathbb F_2\{h_j\} & t=2^j\text{ for an integer }j\ge 0,\\
0 & \text{otherwise}.
\end{cases}
$$

Here $h_j$ is dual to the image of $\operatorname{Sq}^{2^j}$ in the
indecomposables (the positive-degree ideal modulo its square). In the
normalized cobar complex it is represented by $[\xi_1^{2^j}]$.

## Depends on

- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Milnor dual Steenrod algebra](../steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)

## Proof depends on

- [Mod-2 Adem relations](../steenrod-algebra-and-adams-spectral-sequence/adem-relations-mod-two.md)
- [Serre–Cartan admissible basis](../steenrod-algebra-and-adams-spectral-sequence/serre-cartan-admissible-basis.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Proposition 3.1.2 and Theorem 3.4.1(b), pp. 60, 86.
- H. Miller, [*Kervaire invariant one*](https://math.mit.edu/~hrm/papers/bourbaki-kervaire.pdf), Séminaire Bourbaki, exposé 1029, *Astérisque* 348 (2012), 65–98, author's November 2010 PDF, §1.2, p. 1029–04, for the dual description.
