# Power-annihilator filtration of the injective hull

Let $(R,\mathfrak m,\kappa)$ be a [Noetherian](../../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $E$ be an [injective hull](injective-hull.md) of $\kappa$ over $R$.
For each integer $n\ge 1$, put

$$
E_n=E[\mathfrak m^n]=\{x\in E: ax=0\text{ for every }a\in\mathfrak m^n\}.
$$

Then $E_n$ is an injective hull of $\kappa$ over $R/\mathfrak m^n$, and

$$
E=\bigcup_{n\ge 1}E_n.
$$

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- [Injective hull of a module](injective-hull.md)
- [Injective hull over a quotient local ring](injective-hull-over-a-quotient-local-ring.md)

## Expansion

Proof inputs:
- Prove that $E[\mathfrak m^\infty] = \bigcup_{n \ge 1} E_n$ is an injective $R$-module (Stacks Lemma 47.3.9, tag 08XW, cited in the proof of Lemma 47.7.3).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.3, <https://stacks.math.columbia.edu/tag/08Z4>.
