# Injective hull over a quotient local ring

Let $R\to S$ be a surjective map of [local rings](../../local-rings-and-residue-fields/local-ring.md) with kernel $I$.
Let $E$ be an [injective hull](injective-hull.md) of the residue field of $R$ over $R$.
Then the $S$-module

$$
E[I]=\{x\in E: ax=0\text{ for every }a\in I\}
$$

is an injective hull of the residue field of $S$ over $S$.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- [Injective hull of a module](injective-hull.md)

## Expansion

Proof inputs:
- Prove that $\operatorname{Hom}_R(S, E)$ is an injective $S$-module for an injective $R$-module $E$ (Stacks Lemma 47.3.4, tag 08XR, cited in the proof of Lemma 47.7.1).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.1, <https://stacks.math.columbia.edu/tag/08Z2>.
