# Growth rate of a string-to-string function

The growth rate of a function between strings records how long its outputs can be, as a function of the length of the input.

Let $\Sigma$ and $\Gamma$ be finite alphabets and $f \colon \Sigma^* \to \Gamma^*$ a function. The *growth rate* of $f$ is the function that maps $n \in \{0, 1, \dots\}$ to the maximal length $|f(w)|$ of an output over all inputs $w \in \Sigma^*$ of length at most $n$. The maximum exists because there are finitely many such inputs. The statements $\mathcal{O}(n^k)$ and $\Theta(n^k)$ about a growth rate have their usual meaning as $n \to \infty$; for $k = 0$, growth rate $\mathcal{O}(n^0)$ means that the output length is bounded.

The same definition is used for a function $g$ whose inputs are the trees of a [tree grammar](tree-grammar.md), with the length of an input tree taken to be its number of leaves: for $n \in \{1, 2, \dots\}$, the growth rate of $g$ maps $n$ to the maximal length of an output over all input trees with at most $n$ leaves. Every tree has a leaf, so $n = 0$ is left out, and the maximum exists because the trees of a tree grammar have bounded height, so only finitely many of them have at most $n$ leaves. With this convention the operation that sends a tree to the string of its leaf labels (see [Simon structure of a tree](simon-structure-of-a-tree.md)) is length-preserving.

## Depends on

- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 1 (the growth rate of a string-to-string function, as the maximal output size for inputs of length at most $n$) and Section 2.3 (the length of a tree as its number of leaves, for which the yield operation is length-preserving).
