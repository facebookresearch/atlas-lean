# The radical of an ideal localized at a minimal prime over it

Let $I$ be an ideal of a commutative semiring $R$ with identity, and let
$\mathfrak p$ be a prime ideal minimal over $I$. Let $A$ be any localization of $R$
at the complement of $\mathfrak p$. Then

$$
\sqrt{IA}=\mathfrak p A.
$$

Both extended ideals are taken along $R\to A$ and the radical is formed in $A$.
The hypothesis does not require $I$ to be radical or $R$ to be Noetherian.

## Sources

- The Stacks Project Authors, [Tag 00EU](https://stacks.math.columbia.edu/tag/00EU), the case of the zero ideal in a commutative ring: elements of the localized maximal ideal are nilpotent; the general ideal and semiring formulation is not stated there; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4542-L4557).
- Pinned formal statement: [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Localization.lean#L208 "IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes").
