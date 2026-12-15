# Endomorphisms of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a Noetherian local ring and $E$ an
[injective hull](injective-hull.md) of $\kappa$. Then the ring $\operatorname{Hom}_R(E, E)$ is
canonically isomorphic to the $\mathfrak m$-adic completion $\widehat R = \varprojlim_n R/\mathfrak m^n$.

## Proof sketch

Write $E = \bigcup_n E_n$ with $E_n = \{x \in E : \mathfrak m^n x = 0\}$, the injective hull of
$\kappa$ over $R/\mathfrak m^n$. Over the Artinian ring $R/\mathfrak m^n$ one has
$\operatorname{Hom}(E_n, E_n) = R/\mathfrak m^n$, and $\operatorname{Hom}_R(E, E) =
\varprojlim_n \operatorname{Hom}_R(E_n, E_n)$.

## Expansion

- The result cited as `lemma-hom-injective` in the proof of Stacks Lemma 47.7.1: the injectivity assertion for the Hom module over the quotient local ring.
- The result cited as `lemma-injective-module-divide` in the proof of Stacks Lemma 47.7.3: the injectivity of $\bigcup_{n\ge 1}E_n$ as an $R$-submodule containing $\kappa$.
- The length comparison cited as `lemma-finite` in the proof of Stacks Lemma 47.6.2.
- The Artinian local ring hypothesis, with residue field $\kappa$, for $R/\mathfrak m^n$ used when the proof of Stacks Lemma 47.7.5 invokes Lemma 47.6.2.
- The identification of $R$-linear and $R/\mathfrak m^n$-linear endomorphisms of $E_n$ in the proof of Stacks Lemma 47.7.5.
- The filtration-preservation and inverse-limit identifications in the proof of Stacks Lemma 47.7.5.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [The adic completion of a module as compatible residues](../../adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md)

## Proof depends on

- [Injective hull over a quotient local ring](injective-hull-over-a-quotient-local-ring.md)
- [Power-annihilator filtration of the injective hull](injective-hull-as-union-of-power-annihilators.md)
- [Evaluation duality over an Artinian local ring](evaluation-duality-over-an-artinian-local-ring.md)
- Stacks Lemma 47.7.5, proof: the Artinian local ring hypothesis for $R/\mathfrak m^n$ in the application of Lemma 47.6.2.
- Stacks Lemma 47.7.5, proof: preservation of $E_n=E[\mathfrak m^n]$ by endomorphisms of $E$.
- Stacks Lemma 47.7.5, proof: the identification $\operatorname{Hom}_R(E_n,E_n)=\operatorname{Hom}_{R/\mathfrak m^n}(E_n,E_n)$.
- Stacks Lemma 47.7.5, proof: the restriction identification $\operatorname{Hom}_R(E,E)=\varprojlim_n\operatorname{Hom}_R(E_n,E_n)$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemmas 47.7.3 and
  47.7.5, <https://stacks.math.columbia.edu/tag/08Z1>.
