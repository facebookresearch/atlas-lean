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

Proof inputs:
- Prove that $R/\mathfrak m^n$ is an Artinian local ring with residue field $\kappa$ for every $n \ge 1$, where the proof of Stacks Lemma 47.7.5 applies Lemma 47.6.2 to it.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [The adic completion of a module as compatible residues](../../adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md)

## Proof depends on

- [Injective hull over a quotient local ring](injective-hull-over-a-quotient-local-ring.md)
- [Power-annihilator filtration of the injective hull](injective-hull-as-union-of-power-annihilators.md)
- [Evaluation duality over an Artinian local ring](evaluation-duality-over-an-artinian-local-ring.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemmas 47.7.3 and
  47.7.5, <https://stacks.math.columbia.edu/tag/08Z1>.
