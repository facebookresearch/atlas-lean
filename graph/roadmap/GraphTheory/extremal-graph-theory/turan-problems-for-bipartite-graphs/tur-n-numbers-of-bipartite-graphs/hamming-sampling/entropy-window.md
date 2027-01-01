# The entropy window for Hamming sampling

Let $h$ be binary entropy in bits. Set $\tau=(\sqrt{3}-1)/2$ and $\kappa=3/2-(3/4)\log_2 3$. The endpoints $L=\kappa+\tau\log_2 3$ and $U=2h(\tau)-1$ satisfy

$$
U-L=W,\qquad W=\frac14\log_2\!\left(\frac{97+56\sqrt{3}}{192}\right)>0.
$$

The midpoint $\beta=(L+U)/2$ lies strictly between $L$ and $U$, with $0<\beta<1$. Write $s=W/8$ for the entropy slack; $s>0$. The exponent gain $g=W/(8(1-\beta))$ is positive, so the extremal exponent $\gamma=3/2+g$ satisfies $\gamma>3/2$.

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, [Entropy in bits and the window parameters](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L120-L130), [Positivity of the certified width](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2095-L2100), [Entropy endpoints and their midpoint](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2191-L2196), [Equality of the entropy window width and the certified width](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2198-L2212), [Strict midpoint inequalities](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2231-L2237), [Midpoint bounds, entropy slack and positive exponent gain](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2276-L2294), [Extremal exponent](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8579-L8580).
- [Binary entropy in bits, radius fraction and width](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9384-L9394)
- [Positivity of the certificate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11358-L11368)
- [Entropy identity at the radius fraction](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11409-L11418)
- [Endpoints, exact width and midpoint inequalities](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11457-L11503)
- [Midpoint bounds, slack and positive exponent gain](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11524-L11560)
- [Extremal exponent](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18125-L18131)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
