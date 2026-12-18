# A subexponential allowing contraction encodes an r.e.-complete word rewriting system in the Lambek calculus with the unit

**Lemma (Kanovich, Kuznetsov, Nigam and Scedrov).** Let $\Sigma = \langle \mathcal{I}, \preceq, \mathcal{W}, \mathcal{C}, \mathcal{E} \rangle$ be a subexponential signature of the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) and let $s \in \mathcal{C}$, a label that allows non-local contraction. Let $P$ be a word rewriting system over an alphabet $\mathfrak{A}$ whose letters are distinct variables, with [derivability](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/derives.md) $\Rightarrow^*$, such that the set $\{\langle \gamma, \delta \rangle \mid \gamma \Rightarrow^* \delta\}$ is [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md), as in Theorem 9 of the source. The page assumes that pairs of words over $\mathfrak{A}$ are coded by natural numbers through a coding under which the letters, concatenation and pairing are computable on codes, the two words of a pair and their letters are computable from its code, and the set of codes is decidable; a set of pairs is m-complete when the set of codes of its members is. The page assumes that $P$ has [nonempty sides](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md) and that every product, $a_1 \cdot \ldots \cdot a_l$ included, is bracketed to the left, as on [Formulas encoding a word rewriting system under a subexponential](rewriting-rule-formulas.md). Let $\Phi$ be the sequence encoding $P$ under ${!}^s$ defined there, for any enumeration of $\mathcal{B}_P$. Let $\gamma = a_1 \ldots a_l$ and $\delta = b_1 \ldots b_k$ be words over $\mathfrak{A}$, where $\delta$ may be empty. The page assumes that $\gamma$ is nonempty, so that $a_1 \cdot \ldots \cdot a_l$ is a formula. Then $\gamma \Rightarrow^* \delta$ if and only if the sequent

$$
\Phi, b_1, \ldots, b_k \to a_1 \cdot \ldots \cdot a_l
$$

is derivable in $\mathrm{SLC}^{\mathbf{1}}_\Sigma$.

## Remarks

Lemma 10 of the source (p. 22) takes arbitrary words $\gamma = a_1 \ldots a_l$ and $\delta = b_1 \ldots b_k$ over $\mathfrak{A}$ and lists equivalent conditions, the first two being that $\gamma \Rightarrow^* \delta$, and that $\Phi, b_1, \ldots, b_k \to a_1 \cdot \ldots \cdot a_l$ is derivable in $\mathrm{SLC}^{\mathbf{1}}_\Sigma$. Just before it (p. 22) the source fixes $P$ as the word rewriting system of Theorem 9 and $s \in \mathcal{C}$ as the label of a subexponential permitting non-local contraction (and possibly weakening and/or exchange as well). Theorem 9 (p. 21) supplies a word rewriting system $P$ for which $\{ \langle \gamma, \delta \rangle \mid \gamma \Rightarrow^* \delta \}$ is r.e.-complete, hence undecidable.

The page adds the coding of pairs of words; the source does not fix one. The page adds that $P$ has nonempty sides, that every product is bracketed to the left and that $\gamma$ is nonempty; the source writes the products without brackets, does not treat rules with an empty side and takes arbitrary words.

## Depends on

- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)
- [Formulas encoding a word rewriting system under a subexponential](rewriting-rule-formulas.md)
- [Derivations in a string rewriting system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/derives.md)
- [Rewriting systems with nonempty sides](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [Cut elimination for the multiplicative-additive Lambek calculus with subexponentials](cut-elimination.md)

## Sources

- M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators and quotes refer to that preprint: Section 7, Theorem 9, p. 21, Lemma 10 and the definitions before it, p. 22, and its proof, pp. 22–24.
