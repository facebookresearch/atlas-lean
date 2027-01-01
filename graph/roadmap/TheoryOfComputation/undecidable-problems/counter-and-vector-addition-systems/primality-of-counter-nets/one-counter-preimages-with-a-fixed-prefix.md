# One-counter preimages with a fixed prefix

Let $\Gamma$ and $\Delta$ be finite alphabets, $v\in\Gamma^*$ a fixed word, and $h:\Delta^*\to\Gamma^*$ a word morphism. If $\mathcal V$ is a one-counter net over $\Gamma$, a one-counter net over $\Delta$ can be constructed with language

$$
\{w\in\Delta^*:v h(w)\in L(\mathcal V)\}.
$$

Both nets start with counter zero, use integer effects, and read one letter per transition. The word $v$ and the images of letters may be empty.

## Depends on

- [Counter nets](counter-nets.md)
- [Inverse image under a word morphism](../../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/word-morphism-preimage.md)

## Proof depends on

- A finite transition table has only finitely many control paths on a fixed word, including paths that would need positive starting credit.
- A path with effects $e_1,\ldots,e_m$ is feasible from credit $c$ exactly when $c\ge\max_{0\le i\le m}(-\sum_{j=1}^i e_j)$, using zero for the empty sum.

## Expansion

Check the initial-state and transition conventions against the source. Store bounded credit in the finite control and leave the rest in the counter. For each letter image bound the largest deficit of any prefix of its paths, not just the deficit at the end.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, *Dimension-Minimality and Primality of Counter Nets*, DOI 10.1007/978-3-031-57231-9_11, for the net model. The bounded-credit construction is derived here.
