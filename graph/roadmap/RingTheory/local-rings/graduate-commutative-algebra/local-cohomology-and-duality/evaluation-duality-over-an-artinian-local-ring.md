# Evaluation duality over an Artinian local ring

Let $(R,\mathfrak m,\kappa)$ be an Artinian [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $E$ be an [injective hull](injective-hull.md) of $\kappa$.
For every finite $R$-module $M$, the evaluation map

$$
M\longrightarrow\operatorname{Hom}_R(\operatorname{Hom}_R(M,E),E),
\qquad x\longmapsto(\varphi\longmapsto\varphi(x))
$$

is an isomorphism. In particular, $R=\operatorname{Hom}_R(E,E)$.

## Expansion

- The notions of an Artinian ring and a finite $R$-module used in the statement of Stacks Lemma 47.6.2.
- The existence of a nonzero map $Rx\to\kappa$ for $0\ne x\in M$, used in the proof of Stacks Lemma 47.6.2.
- The length comparison cited as `lemma-finite` in the proof of Stacks Lemma 47.6.2: $M$ and $\operatorname{Hom}_R(\operatorname{Hom}_R(M,E),E)$ have the same length.
- The implication that an injective map between modules of the same finite length is an isomorphism, used in the proof of Stacks Lemma 47.6.2.
- The identification $\operatorname{Hom}_R(R,E)=E$ in the specialization $M=R$ in the proof of Stacks Lemma 47.6.2.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- [Injective hull of a module](injective-hull.md)
- Stacks Lemma 47.6.2, proof: a nonzero map $Rx\to\kappa$ and its extension to a map $M\to E$ not vanishing on $x$, for $0\ne x\in M$.
- Stacks Lemma 47.6.2, proof: the implication that an injective map between modules of the same finite length is an isomorphism.
- Stacks Lemma 47.6.2, proof: the specialization $M=R$, using $\operatorname{Hom}_R(R,E)=E$.
- Stacks Lemma 47.6.2, proof: the length comparison cited as `lemma-finite`.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.6 (Duality over Artinian local rings), Lemma 47.6.2 (`lemma-evaluate`), <https://stacks.math.columbia.edu>.
