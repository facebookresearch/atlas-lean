# Derivable functions between multiset types

The derivable functions are the functions between [multiset types](multiset-types.md) obtained from a few prime functions, such as multiset union, by pairing, copairing, mapping over a multiset and composition.

Write $\{\!\{A_1, \dots, A_n\}\!\}$ for the multiset with elements $A_1, \dots, A_n$. The *prime functions* are the following functions, for all multiset types $\Sigma$, $\Sigma_1$ and $\Sigma_2$:

- $\mathsf{union} \colon \mathsf{M}\mathsf{M}\Sigma \to \mathsf{M}\Sigma$, multiset union;
- $\mathsf{add} \colon \Sigma \times \mathsf{M}\Sigma \to \mathsf{M}\Sigma$, adding one element to a multiset;
- $\mathsf{choices} \colon \mathsf{M}\Sigma \to \mathsf{M}(\Sigma \times \mathsf{M}\Sigma)$, which sends $\{\!\{A_1, \dots, A_n\}\!\}$ to $\{\!\{(A_1, B_1), \dots, (A_n, B_n)\}\!\}$, where $B_i = \{\!\{A_1, \dots, A_n\}\!\} - \{\!\{A_i\}\!\}$ removes one occurrence of $A_i$;
- $\mathsf{de\text{-}singleton} \colon \mathsf{M}\Sigma \to 1 + \Sigma$, which sends a singleton multiset to its unique element and every other multiset, the empty one included, to the unique element of $1$;
- $\mathsf{empty} \colon 1 \to \mathsf{M}1$, the constant empty multiset;
- the identity $\mathrm{id} \colon \Sigma \to \Sigma$;
- the projections $\pi_i \colon \Sigma_1 \times \Sigma_2 \to \Sigma_i$ and the coprojections $\iota_i \colon \Sigma_i \to \Sigma_1 + \Sigma_2$, for $i = 1, 2$;
- $\mathsf{dist} \colon \Sigma \times (\Sigma_1 + \Sigma_2) \to \Sigma \times \Sigma_1 + \Sigma \times \Sigma_2$, distributing the product over the coproduct.

The *combinators* form, from $f_1 \colon \Sigma \to \Gamma_1$ and $f_2 \colon \Sigma \to \Gamma_2$, the pairing $\langle f_1, f_2 \rangle \colon \Sigma \to \Gamma_1 \times \Gamma_2$; from $f_1 \colon \Sigma_1 \to \Gamma$ and $f_2 \colon \Sigma_2 \to \Gamma$, the copairing $[f_1, f_2] \colon \Sigma_1 + \Sigma_2 \to \Gamma$; from $f \colon \Sigma \to \Gamma$, the mapping $\mathsf{M}f \colon \mathsf{M}\Sigma \to \mathsf{M}\Gamma$; and from $f \colon \Sigma_1 \to \Sigma_2$ and $g \colon \Sigma_2 \to \Sigma_3$, the sequential composition $f ; g \colon \Sigma_1 \to \Sigma_3$, which applies $f$ first. The source gives these combinators and the primes other than $\mathsf{choices}$ and $\mathsf{de\text{-}singleton}$ by type and name only, leaving their definitions to the reader: pairing sends $x$ to $(f_1(x), f_2(x))$, copairing applies $f_i$ to an element of $\Sigma_i$, and mapping applies $f$ to each element of a multiset, keeping multiplicities.

The *derivable functions* are the least class of functions that contains the prime functions and is closed under the combinators. A *derivation* of a function is an expression that builds it from prime functions by the combinators.

## Depends on

- [Multiset types as classes of structures](multiset-types.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 4, Example 5 (de-singleton), Example 6 (choices), the paragraph before Definition 4.1 (the other primes and the combinators given by type and name), and Definition 4.1 (prime functions, combinators, derivable functions); Section 6, Theorem 6.1 (functions given as derivations).
