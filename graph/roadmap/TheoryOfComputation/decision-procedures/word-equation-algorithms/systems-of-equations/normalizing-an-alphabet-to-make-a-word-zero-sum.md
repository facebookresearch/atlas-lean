# Renaming letters to make a chosen word zero-sum

Let $\Gamma$ be a finite alphabet. Let $n\ge0$ and $u,v_1,\dots,v_n\in\Gamma^*$, and suppose that for every $i$ the [Parikh vector](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-vector.md) of $v_i$ is not a real multiple of that of $u$. Then there are an alphabet $\Delta$ of integers and a bijection between $\Gamma$ and $\Delta$, inducing an isomorphism $g:\Gamma^*\to\Delta^*$, such that the [sum](sums-and-prefix-sum-words.md) of $g(u)$ is $0$ and the sum of each $g(v_i)$ is nonzero.

## Depends on

- [Sums and prefix sum words of words over a numeric alphabet](sums-and-prefix-sum-words.md)
- [Parikh vector of a word](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-vector.md)

## Proof depends on

None.

## Sources

- Aleksi Saarela, *Studying word equations by a method of weighted frequencies*, Fundamenta Informaticae 162(2–3) (2018), 223–235, https://doi.org/10.3233/FI-2018-1722; read in the author's copy, https://amsaar.gitlab.io/articles/sa18fi.pdf (Section 2 for Parikh vectors; Section 4, Lemma 4.1 and its proof).
