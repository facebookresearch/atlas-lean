# Testing an associated prime by embedding a cyclic quotient

Let $R$ be a Noetherian commutative ring with identity, $M$ an $R$-module and $I$ an ideal of $R$. Then $I$ is an associated prime of $M$ if and only if $I$ is prime and there exists an injective $R$-linear map

$$R/I\longrightarrow M.$$

Here an associated prime is a prime of the form $\sqrt{\operatorname{Ann}_R(x)}$ with $x\in M$. There is no finite generation hypothesis on $M$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 2013 edition, <https://web.mit.edu/18.705/www/13Ed.pdf>, Definition (17.1) and Lemma (17.2), p. 101, for a prime ideal and association defined by the annihilator of an element over a commutative ring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isAssociatedPrime_iff_exists_injective_linearMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L253 "isAssociatedPrime_iff_exists_injective_linearMap"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").
