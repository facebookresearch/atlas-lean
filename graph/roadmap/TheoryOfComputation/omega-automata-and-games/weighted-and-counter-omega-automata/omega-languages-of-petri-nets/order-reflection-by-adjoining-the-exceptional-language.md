# Order reflection by adjoining the exceptional language

Let $\Sigma$ be a finite alphabet with at least two letters and let $A,B,0$ be three distinct letters outside $\Sigma$. Let $h$ be the alternating block coding over $\Gamma=\Sigma\cup\{A,B,0\}$ and $\mathcal L=\mathcal L_1\cup\mathcal L_2$ its exceptional language. For arbitrary languages $U,V\subseteq\Sigma^\omega$, write $h(U)=\{h(x):x\in U\}$. Then

$$
h(U)\cup\mathcal L\subseteq h(V)\cup\mathcal L\quad\Longleftrightarrow\quad U\subseteq V,
$$

and

$$
h(U)\cup\mathcal L=h(V)\cup\mathcal L\quad\Longleftrightarrow\quad U=V.
$$

In particular, both equivalences hold for $U=L(\mathcal A)$ and $V=L(\mathcal A')$ when $\mathcal A,\mathcal A'$ are real-time Büchi one-counter automata over $\Sigma$. If the input alphabet already uses the names $A,B,0$, use fresh symbols $A',B',0'$ for the coding.

## Depends on

- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)
- [The exceptional language of the block coding](words-outside-the-coding.md)
- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md): only for the specialization to accepted languages.

## Proof depends on

- [Block coding is bijective onto its image and avoids the exceptional language](block-coding-is-bijective-onto-its-image-and-avoids-the-exceptional-language.md): the preimage of $h(V)\cup\mathcal L$ under $h$ is exactly $V$. Disjointness from the image suffices, without requiring $\mathcal L$ to exhaust its complement.
- [Image containment and preimages](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/characterising-the-range-of-a-function/image-containment-and-preimages.md): test whether $h(U)$ lies in $h(V)\cup\mathcal L$ by taking the preimage of the latter set.

## Sources

The equivalences for arbitrary languages and their proof are derived here.

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088, [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, p. 252 for the coding, §5, p. 263 for the fixed alphabet, and §6, proof of Theorem 6.1, p. 264 (not read; unverified) for the two equivalences for $\mathcal A_z,\mathcal A_{z'}$ and the corresponding automata $\mathcal P_{g(z)},\mathcal P_{g(z')}$ accepting $h(L(\mathcal A_z))\cup\mathcal L$ and $h(L(\mathcal A_{z'}))\cup\mathcal L$.
