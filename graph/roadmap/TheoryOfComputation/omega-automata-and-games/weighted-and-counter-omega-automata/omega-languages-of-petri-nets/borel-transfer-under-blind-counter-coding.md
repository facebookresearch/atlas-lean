# Borel classes under the four-blind-counter translation

Fix the finite one-counter alphabet $\Sigma$ (at least two letters) and the extended alphabet $\Gamma=\Sigma\cup\{A,B,0\}$ with three fresh symbols. Let $g$ be the source's computable injective translation from indices of real-time Büchi one-counter automata $\mathcal A_z$ with a zero test to indices of real-time Büchi four-blind-counter automata $\mathcal P_{g(z)}$, with language $h(L(\mathcal A_z))\cup\mathcal L$ for the alternating code $h$ and padding-error language $\mathcal L$.

For a fixed countable ordinal $\alpha\ge2$, take $\mathcal C$ to mean $\boldsymbol\Sigma^0_\alpha$, $\boldsymbol\Pi^0_\alpha$, or the Borel sets. Writing $\mathcal C(X^\omega)$ for the chosen class in the prefix topology on $X^\omega$, one has, for every $z$,

$$
L(\mathcal A_z)\in\mathcal C(\Sigma^\omega)\quad\Longleftrightarrow\quad L(\mathcal P_{g(z)})\in\mathcal C(\Gamma^\omega).
$$

## Depends on

- [Effective translation to four blind counters](four-blind-counter-index-translation.md)
- [Borel classes of infinite words](borel-classes-of-infinite-words.md)

## Proof depends on

- [The padding code has effectively closed range](effective-closedness-of-the-padding-code.md)
- [Padding errors form an effectively open set disjoint from the code](effective-openness-of-padding-errors.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), proof of Theorem 5.2, equivalences (1) and (2); §4 immediately after Lemma 4.5 (closed code image and disjoint open error language).
