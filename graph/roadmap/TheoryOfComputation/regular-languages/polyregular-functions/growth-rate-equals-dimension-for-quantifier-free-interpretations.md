# Growth rate equals dimension for quantifier-free interpretations on trees

A quantifier-free interpretation on the trees of a tree grammar, with a nonempty output, can be rewritten as a first-order interpretation whose dimension is exactly the exponent of its growth rate.

Let $\mathcal{T}$ be a [tree grammar](tree-grammar.md), with its trees regarded as structures through their [Simon structure](simon-structure-of-a-tree.md), and let $\Gamma$ be a finite alphabet. The [growth rate](growth-rate-of-a-string-function.md) of a function on $\mathcal{T}$ measures an input tree by its number of leaves.

**Lemma (Bojańczyk).** For every [quantifier-free interpretation](quantifier-free-interpretation.md) $g \colon \mathcal{T} \to \Gamma^*$ with at least one nonempty output one can compute some $k \in \{0, 1, \dots\}$ such that $g$ is a first-order interpretation of dimension $k$ and has growth rate $\Theta(n^k)$.

## Depends on

- [Growth rate of a string-to-string function](growth-rate-of-a-string-function.md)
- [Quantifier-free and linear MSO interpretations](quantifier-free-interpretation.md)
- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Proof depends on

- [Basis lemma for quantifier-free types over tree grammars](basis-lemma-for-quantifier-free-types.md)
- [Quantifier-free and linear MSO interpretations](quantifier-free-interpretation.md)
- [Tree grammar](tree-grammar.md)

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.3, Lemma 2.6 and its proof from the Basis Lemma (splitting each universe formula into finitely many quantifier-free types, reducing the dimension of each component to the size of a basis, and reading the growth rate off the independence of the basis), with the remark after the lemma that the growth rate of $g$ counts input trees by their number of leaves.
