# Undecidability of Lambek calculi with a subexponential allowing contraction

Kanovich, Kuznetsov, Nigam and Scedrov state that if at least one subexponential of the signature allows non-local contraction, derivability in the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) is undecidable: in the multiplicative fragment with the unit (Theorem 8), in the multiplicative fragment without the unit (Theorem 12) and in the multiplicative-additive calculus (Corollary 13). Weakening and exchange need not be allowed for the contractive label.

- [Formulas encoding a word rewriting system under a subexponential](rewriting-rule-formulas.md)
- [Cut elimination for the multiplicative-additive Lambek calculus with subexponentials](cut-elimination.md)
- [A subexponential allowing contraction encodes an r.e.-complete word rewriting system in the Lambek calculus with the unit](rewriting-encoding.md)
- [The multiplicative Lambek calculus with subexponentials and the unit is undecidable when a subexponential allows contraction](undecidability-with-unit.md)
- [The multiplicative-additive Lambek calculus with subexponentials is undecidable when a subexponential allows contraction](multiplicative-additive-undecidability.md)

The proof encodes word rewriting (semi-Thue) systems, following earlier proofs for non-commutative linear logic with an exponential that allows all structural rules, by Lincoln, Mitchell, Scedrov and Shankar, by Kanazawa and by de Groote. By a classical result of Markov and Post (Theorem 9 of the source), some word rewriting system has an r.e.-complete derivability relation. Its rules become formulas under a subexponential that allows contraction, and the unit simulates the weakening that this subexponential need not allow (Lemma 10). The source also states the result without the unit (Theorem 12, p. 24) and passes to the multiplicative-additive calculus as a conservative extension (Corollary 13, p. 24).

The source further states that cyclic linear logic with subexponentials is undecidable when $\mathcal{C} \neq \varnothing$ (Corollary 14, p. 24); the multiplicative-additive calculus embeds faithfully into that logic (Corollary 4, p. 15). When $\mathcal{C} = \varnothing$, it states that derivability is in PSPACE for cyclic linear logic with subexponentials and in NP for its fragment without additive connectives and constants (Theorem 15, p. 25), and in PSPACE for $\mathrm{SMALC}_\Sigma$ and in NP for $\mathrm{SLC}_\Sigma$ (Corollary 16, p. 26).

## Sources

M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators refer to that preprint: Section 5, Corollary 4, p. 15; Section 7, pp. 21–24 (Theorems 8, 9 and 12, Lemmas 10 and 11, and Corollaries 13 and 14); and Section 8, Theorem 15 and Corollary 16, pp. 25–26.
