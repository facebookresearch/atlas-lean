# The smash product of spectra

The smash product $E\wedge F$ in $\mathrm{Sp}$ is the left derived smash
product of symmetric spectra: apply the point-set smash product to
cofibrant models of $E$ and $F$ in the stable model structure. The
point-set product is their tensor product over the sphere symmetric
sequence. It is a
closed symmetric monoidal product with the sphere spectrum $\mathbb S$ as
unit. It preserves colimits in each variable. For pointed simplicial sets
$X,Y$ there is a natural equivalence

$$
\Sigma^\infty X\wedge\Sigma^\infty Y \simeq \Sigma^\infty(X\wedge Y).
$$

On the right, the smash product is that of pointed simplicial sets. The free functor at level zero preserves this smash product.

## Proof sketch

The pushout-product axiom for the stable model structure ensures that the
point-set product preserves stable equivalences between cofibrant models.
The derived function spectrum is right adjoint to smashing with a fixed
spectrum. At the point-set level the free spectrum at level zero carries the
pointed simplicial smash product to the spectrum smash product.

## Depends on

- [The category of spectra](spectra.md)
- [The tensor product of modules over a commutative monoid object](../../../not-yet-classified/tensor/tensor-obj.md)
- [Suspension spectra](suspension-spectra.md)
- [Sphere spectrum](the-stable-infinity-category-of-spectra/stable-spectra-infinity-source/sphere-spectrum.md)
- [The smash product of pointed simplicial sets](../smash-product-of-pointed-simplicial-sets.md)

## Proof depends on

- [Stable weak equivalences of symmetric spectra](the-stable-infinity-category-of-spectra/stable-spectra-infinity-source/is-stable-equivalence.md)

## Sources

- M. Hovey, B. Shipley and J. Smith, [“Symmetric spectra”](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), §2.2 for the point-set product and §5.3, especially Corollaries 5.3.8 and 5.3.10, for the monoidal stable model structure.
- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, §4.1.7 for the derived monoidal structure of a monoidal model category, and Corollary 4.8.2.19 for spectra.
- Hovey, Shipley and Smith, *Symmetric spectra*, Proposition 2.2.6(1), for the point-set comparison at level zero.
