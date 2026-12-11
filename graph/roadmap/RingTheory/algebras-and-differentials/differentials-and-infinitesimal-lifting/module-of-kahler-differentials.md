# Module of Kähler differentials

Let $R$ be a commutative ring and $S$ a commutative $R$-algebra. Let $J$ be the kernel of the
multiplication map $S \otimes_R S \to S$. The *module of Kähler differentials* of $S$ over $R$ is

$$
\Omega_{S/R} = J/J^2,
$$

a module over $S \otimes_R S$ and so over $S$. The class $d s$ of $1 \otimes s - s \otimes 1$
defines an $R$-derivation $d : S \to \Omega_{S/R}$ ([`KaehlerDifferential.D`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L226 "KaehlerDifferential.D")).

## Remarks

- The derivation $d$ is universal: for every $S$-module $M$, composition with $d$ identifies the $S$-linear maps
  $\Omega_{S/R} \to M$ with the $R$-derivations $S \to M$ ([`KaehlerDifferential.linearMapEquivDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L355 "KaehlerDifferential.linearMapEquivDerivation");
  Stacks Lemma 10.131.3).
- The elements $d s$ generate $\Omega_{S/R}$ as an $S$-module ([`KaehlerDifferential.span_range_derivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L251 "KaehlerDifferential.span_range_derivation")).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.131 (Differentials), Definition 10.131.2 and
  Lemmas 10.131.3 and 10.131.13, <https://stacks.math.columbia.edu/tag/00RM>.
