# GSOS laws and coGSOS laws induce unique distributive laws

Let $\Sigma$ and $B$ be endofunctors on sets with [free monad $\Sigma^*$ and cofree comonad $B^\infty$](free-monad-and-cofree-comonad-on-sets.md). A [distributive law](distributive-law-of-a-monad-over-a-comonad.md) $\lambda \colon \Sigma^* B^\infty \Rightarrow B^\infty \Sigma^*$ *extends* a [natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md) $\rho \colon \Sigma B^\infty \Rightarrow B\Sigma^*$ if $\pi\Sigma^* \circ \lambda \circ \iota B^\infty = \rho$. Every GSOS law, that is, every natural transformation $\rho \colon \Sigma(\mathrm{Id} \times B) \Rightarrow B\Sigma^*$, and every coGSOS law, that is, every natural transformation $\rho \colon \Sigma B^\infty \Rightarrow B(\mathrm{Id} + \Sigma)$, gives such a $\rho$ by composing with the evident projections and injections, and there is exactly one distributive law that extends it.

## Depends on

- [Free monad and cofree comonad of a set endofunctor](free-monad-and-cofree-comonad-on-sets.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Distributive law of a monad over a comonad](distributive-law-of-a-monad-over-a-comonad.md)

## Proof depends on

None.

## Expansion

- Prove that two distributive laws $\lambda, \lambda'$ with $\lambda \circ \iota B^\infty = \lambda' \circ \iota B^\infty$ are equal (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 16(a)).
- Prove that two distributive laws $\lambda, \lambda'$ with $\pi\Sigma^* \circ \lambda = \pi\Sigma^* \circ \lambda'$ are equal (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 16(b)).
- Prove that every GSOS law and every coGSOS law yields a distributive law of $\Sigma^*$ over $B^\infty$ (used without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, proof sketch of Theorem 17, citing Turi and Plotkin, *Towards a mathematical operational semantics*, 1997).
- Prove that the distributive law constructed from a GSOS or coGSOS law extends the associated natural transformation $\Sigma B^\infty \Rightarrow B\Sigma^*$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, proof sketch of Theorem 17).

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8); read in arXiv:1408.1458v1, <https://arxiv.org/abs/1408.1458v1>: Section 3, Definition 13, Lemma 16 and Theorem 17 with its proof sketch.
- arXiv:1408.1458v1 (2014), read; published as B. Klin and B. Nachyła, *Distributive laws and decidable properties of SOS specifications*, EXPRESS/SOS 2014, EPTCS 160 (2014), 79–93. The step locators follow the arXiv version.
