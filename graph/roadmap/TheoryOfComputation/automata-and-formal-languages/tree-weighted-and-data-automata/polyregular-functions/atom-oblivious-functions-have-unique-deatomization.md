# An atom-oblivious function has a unique deatomization

Let $A$ be a countably infinite alphabet of atoms and $\Sigma,\Gamma$ finite ordinary alphabets. A function $f\colon (\Sigma\sqcup A)^*\to(\Gamma\sqcup A)^*$ is *atom-oblivious* if $f(\pi(w))=\pi(f(w))$ for every input $w$ and every map $\pi\colon A\to A$, extended letterwise by fixing ordinary letters. The maps need not be injective: in particular, they can merge atoms. Commuting with permutations alone is not the condition.

Choose fresh symbols for two brackets and a unit letter $a$. An atom representation is any injection $\alpha$ from $A$ to blocks of the form $\langle a^m\rangle$ for $m\ge 0$. Extend it to words by replacing atoms by their blocks and leaving ordinary letters unchanged. A *deatomization* of $f$ is a function $\overline{f}$ on words of ordinary input letters and complete atom blocks, returning words of ordinary output letters and complete atom blocks, such that $\overline{f}(\alpha(w))=\alpha(f(w))$ for **every** representation $\alpha$ and every input $w$.

**Fact.** Every atom-oblivious $f$ has exactly one deatomization. To obtain its value, assign a different temporary atom to each block occurrence, apply $f$, and replace the output atoms by their corresponding blocks. Commutation with maps that merge atoms is what allows two equal blocks to have been assigned different temporary atoms.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.2, “Atom-oblivious functions” and “Deatomization”, footnote 7, and Fact 3.9.
