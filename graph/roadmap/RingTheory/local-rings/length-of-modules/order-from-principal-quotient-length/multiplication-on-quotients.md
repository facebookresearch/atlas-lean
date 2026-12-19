# Multiplication by a nonzerodivisor embeds one quotient module into another

Let $I$ be an ideal of a commutative ring $R$ with identity. If $b\in R$ is a nonzerodivisor, multiplication by $b$ induces an injective $R$-linear map

$$R/I\longrightarrow R/(bI),\qquad r+I\longmapsto br+bI.$$

Here $bI=\{bi:i\in I\}$; the assertion is about a module map, not a ring homomorphism.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), proof, for the multiplication arrow with a principal ideal in the semilocal one-dimensional Noetherian case. The pinned map is injective for any ideal when its multiplier is regular.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.mulQuot_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L59 "Ideal.mulQuot_injective").
