# EDT0L subset of a monoid

Let $A$ be a finite alphabet, $M$ a monoid and $\pi:A^*\to M$ a monoid homomorphism. A subset $L\subseteq M$ is **EDT0L with respect to $\pi$** if and only if $\pi$ is surjective and there is a presentation of the following form.

A finite alphabet $C$ contains a copy of $A$ and a start letter $\#\in C$, which may be a terminal. A finite automaton has transitions labelled by endomorphisms of $C^*$, each fixing every letter of $A$. Let $R$ consist of the composites along accepting paths, in the order of the labels as in the [free-monoid definition](edt0l-language.md): the last label acts first, and the empty path contributes the identity. Every $\varphi\in R$ must satisfy $\varphi(\#)\in A^*$, and

$$
L=\{\pi(\varphi(\#)) : \varphi\in R\}.
$$

Here the embedded terminal words are identified with words in $A^*$. If there is no accepting path, the image is empty.

## Sources

- [V. Diekert, A. Jeż, M. Kufleitner and A. Thumm, *Solutions of Word Equations over Partially Commutative Structures*, arXiv:1603.02966v4 (2026), §§2.4.3–2.4.4, Definition 3](https://arxiv.org/abs/1603.02966v4).
