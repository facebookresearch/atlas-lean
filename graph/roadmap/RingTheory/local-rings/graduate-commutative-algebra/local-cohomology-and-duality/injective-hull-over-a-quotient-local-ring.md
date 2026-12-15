# Injective hull over a quotient local ring

Let $R\to S$ be a surjective map of [local rings](../../local-rings-and-residue-fields/local-ring.md) with kernel $I$.
Let $E$ be an [injective hull](injective-hull.md) of the residue field of $R$ over $R$.
Then the $S$-module

$$
E[I]=\{x\in E: ax=0\text{ for every }a\in I\}
$$

is an injective hull of the residue field of $S$ over $S$.

## Expansion

The result cited as `lemma-hom-injective` in the proof of Stacks Lemma 47.7.1, giving the injectivity of $\operatorname{Hom}_R(S,E)$ as an $S$-module.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- Stacks Lemma 47.7.1, proof: the identification $E[I]=\operatorname{Hom}_R(S,E)$ for $S=R/I$.
- [Injective hull of a module](injective-hull.md)
- Stacks Lemma 47.7.1, proof: the result cited as `lemma-hom-injective` for the injectivity of $\operatorname{Hom}_R(S,E)$ over $S=R/I$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.1 (`lemma-quotient`), <https://stacks.math.columbia.edu>.
