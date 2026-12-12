# Growth rate of a string-to-string function

The growth rate of a function between strings records how long its outputs can be, as a function of the length of the input.

Let $\Sigma$ and $\Gamma$ be finite alphabets and $f \colon \Sigma^* \to \Gamma^*$ a function. The *growth rate* of $f$ is the function that maps $n \in \{0, 1, \dots\}$ to the maximal length $|f(w)|$ of an output over all inputs $w \in \Sigma^*$ of length at most $n$. The statements $\mathcal{O}(n^k)$ and $\Theta(n^k)$ about a growth rate have their usual meaning as $n \to \infty$; for $k = 0$, growth rate $\mathcal{O}(n^0)$ means that the output length is bounded.

For a function $g$ whose inputs are the trees of a [tree grammar](tree-grammar.md), the length of an input tree is its number of leaves, and the growth rate of $g$ maps $n \in \{1, 2, \dots\}$ to the maximal length of an output over all input trees with at most $n$ leaves, or to $0$ if no tree has at most $n$ leaves.

**Remarks.** The source's claims beyond the statement above. Section 2.3, in the proof of Theorem 2.3 after Lemma 2.6: "The yield operation is length-preserving if we define the length of a tree to be the number of leaves."

## Depends on

- [Tree grammar](tree-grammar.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 1 (the growth rate of a string-to-string function, as the maximal output size for inputs of length at most $n$) and Section 2.3 (the length of a tree as its number of leaves).
