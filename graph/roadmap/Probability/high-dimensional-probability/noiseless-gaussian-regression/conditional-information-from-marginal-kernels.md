# Conditional information from marginal kernels

Let $Z$ be a measurable space, $A$ and $B$ standard Borel spaces, and $Q$ a finite measure on $Z \times (A \times B)$. Write $Q_Z$ for its marginal on $Z$, disintegrate $Q$ on $Z$ to obtain its conditional kernel $K(z, d(a,b))$ on the pair, so that $Q$ is the composition-product of $Q_Z$ with $K$, and write $K_A$, $K_B$ for the two coordinate marginals of $K$. Let $R$ be the composition-product of $Q_Z$ with the kernel $z \mapsto K_A(z) \otimes K_B(z)$. If $A \times B$ is nonempty, the conditional information of $Q$ is the extended Kullback–Leibler divergence $D(Q \Vert R) \in [0, \infty]$, in nats; if $A \times B$ is empty, it is $0$. For a probability measure $Q$ this is the conditional mutual information of the two coordinates given $Z$; for a finite measure it is unnormalized.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- Replacing $K_A$ or $K_B$ by a kernel equal to it outside a $Q_Z$-null set does not change $R$ ([composition-products of factor kernels](../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/comp-prod-prod-congr.md), [composition-products of marginals](../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/comp-prod-prod-marginals-congr.md)), so for a finite $Q$ the conditional information is unchanged ([invariance under null-set changes](../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information-eq-kl-div-2.md)), and any finite disintegration of $Q$ may be used in place of $K$ ([any disintegration](../../../InformationTheory/entropy-and-mutual-information/measure-theoretic-conditional-mutual-information/conditional-mutual-information-eq-kl-div-3.md)).

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L96-L103)
