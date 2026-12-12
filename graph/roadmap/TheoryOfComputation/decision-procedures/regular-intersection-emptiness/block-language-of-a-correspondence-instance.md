# The block language of a correspondence instance

Let $A = a_1, \dots, a_k$ and $B = b_1, \dots, b_k$ be the two lists of a correspondence instance over $\Sigma$, and let $\epsilon$ be a padding symbol outside $\Sigma$. For each index $i$ let the *block* of $i$ be the letter-by-letter interleaving of $a_i$ and $b_i$, each padded at its end with $\epsilon$ symbols to the common length $\max(1, |a_i|, |b_i|)$. The *block language* of the instance is

$$(\mathrm{block}_1 \mid \cdots \mid \mathrm{block}_k)^+,$$

a regular language over $\Sigma \cup \{\epsilon\}$ computed from the instance by a total computable function. Each of its words is the shuffle of two regular expressions that use only concatenation, the first spelling $a_{i_1} \cdots a_{i_m}$ and the second $b_{i_1} \cdots b_{i_m}$ for one index sequence $i_1, \dots, i_m$ with $m \ge 1$, both padded with $\epsilon$ symbols.

## Depends on

- [Shuffled regular-expression equivalence](shuffled-regular-expression-equivalence.md)
- [Regular expressions as strings](regular-expressions-as-strings.md)

## Proof depends on

None.

## Remarks

The length each block is padded to is $\max(1, |a_i|, |b_i|)$ here, where the source pads only the shorter of $a_i$ and $b_i$ and then argues that both halves of a word are nonempty strings. That argument fails for the pair $(\varepsilon, \varepsilon)$, which is a solution on its own: without the lower bound its block is empty. With the lower bound its block is $\epsilon\epsilon$, whose two halves are each the one-symbol expression $\epsilon$, denoting $\{\varepsilon\}$, so the instance is positive as it should be. The lower bound is this repository's modification of the construction, not the source's.

Padding the concatenated words rather than each block would not give a regular language: for the single pair $(a, aa)$ it would give the words $(aa)^m(\epsilon a)^m$, while the blocks give $(aa\epsilon a)^+$.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): the proof of Theorem 4 (the regular expression defining $L_{\mathrm{Reg}}$).
