# Invariance of a finite-mixture two-parameter logistic model under a change of ability scale

Let $Z$ be a finite grid with probability mass function $\pi$, $\zeta : Z \to \mathbb{R}$ an ability map, and $f(\theta) = A\theta + B$ with $A > 0$. For items $j$ in a finite index set, transform item parameters by $a_j' = a_j/A$, $b_j' = Ab_j + B$. Since each item's response law is unchanged under this change of ability scale, the law of the response pattern under the mixture $\sum_z \pi(z)\prod_j P(Y_j \mid \zeta(z))$ equals the law under the pushed abilities $f \circ \zeta$ with the transformed items, and so does the law of the total score $\sum_j Y_j$. Mixing over an arbitrary latent ability distribution, rather than a finite grid, is outside this statement.

## Depends on

- [Two-parameter logistic model](../../item-response-and-measurement-models/item-response-models/two-parameter-logistic-model.md)
- [Binding a probability mass function to a family of discrete laws](../../../distributions/discrete/sampling-in-two-stages-with-probability-mass-fun/binding-a-probability-mass-function-to-a-family.md)
- [Pushforward of a probability mass function](pushforward-of-a-probability-mass-function.md)

## Proof depends on

- [Affine invariance of the two-parameter logistic response law](affine-invariance-of-the-two-parameter-logistic-response-law.md)
- [Finite-grid 2PL linking](../../item-response-and-measurement-models/finite-linking/finite-mixture-two-pl-affine.md)

## Expansion

- Equality of the probabilities of each possible total score under the two mixtures, not just equality of their expected scores.

## Sources

The linked two-parameter logistic model fixes the item response convention. The statement about the full distribution of the total score is derived here.
