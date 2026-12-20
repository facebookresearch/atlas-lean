# Local sets of the continuum Gaussian free field

Let $h$ be a zero-boundary continuum GFF on $\mathbb H$. Let $A$ be a random nonempty closed set in the compactified closed half-plane, measurable for the Borel sigma-algebra of the Hausdorff topology. The set $A$ is **local** for $h$ if the joint law of $(h,A)$ can be obtained by the following sampling rule:

1. Sample $(A,C)$, where $C$ is a random distribution on $\mathbb H$ whose restriction to $\mathbb H\setminus A$ is harmonic.
2. Given $(A,C)$, sample a zero-boundary GFF on $\mathbb H\setminus A$, using independent zero-boundary fields on its components. Regard it as a distribution $h^A$ on $\mathbb H$ via the Dirichlet subspace for $\mathbb H\setminus A$, and set $h=C+h^A$.

The conditional law of $h^A$ in step 2 depends on $A$, not on $C$. This formulation does not use pointwise values of the field on $A$. For a field with a prescribed deterministic harmonic boundary profile, apply the definition after subtracting that profile; adding it back only shifts the harmonic distribution in step 1.

## Depends on

- [Continuum zero-boundary Gaussian free field](../../random-fields/gaussian-free-field/continuum-gaussian-free-field.md).
- [Domain Markov property of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-domain-markov-property.md), for the Dirichlet subspace used to view a GFF on a subdomain as a distribution on the larger domain.

## Sources

- O. Schramm and S. Sheffield, [*A contour line of the continuum Gaussian free field*](https://doi.org/10.1007/s00440-012-0449-9), *Probability Theory and Related Fields* 157 (2013), 47–80. [Author manuscript](https://arxiv.org/abs/1008.2447v1), §3.3, the Hausdorff-space construction, Lemma 3.9(4), and the definition following Lemma 3.9; §2.1, Proposition 2.2 for the subdomain extension.
