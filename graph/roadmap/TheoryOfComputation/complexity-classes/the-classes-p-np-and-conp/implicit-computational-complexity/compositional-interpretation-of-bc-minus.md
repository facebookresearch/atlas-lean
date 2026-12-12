# Compositional interpretation of BC⁻ in light affine logic

For each definition of $f(\vec x:\vec y)$ in $\mathrm{BC}^-$ there are a paragraph exponent $k\ge 0$ and a light affine term representing $f$, with the $\vec x$ inputs of type $\mathrm{BINT}$, the $\vec y$ inputs of type $§^k\mathrm{BINT}$, and result of type $§^k\mathrm{BINT}$. The interpretation is compositional: the term for a linear safe composition is built from the interpretations of its constituents, and the term for a linear safe recursion from those of its seed and its two step functions.

In a composition the safe variables are partitioned among the component functions. Lifting aligns their modal depths, and contraction identifies repeated normal inputs. In a recursion the recursive result is the only safe input of the step function.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Light affine representation of a numeric function with normal and safe arguments](light-affine-representation-of-sorted-numeric-functions.md)

## Proof depends on

- [Lifting the modal depth of a numeric representation](lifting-light-affine-numeric-representations.md)
- [Contracting normal variables in a light affine numeric representation](contraction-of-normal-light-affine-variables.md)

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Theorem 10 and its proof (pp. 205–207), with Definition 6 (p. 203).
