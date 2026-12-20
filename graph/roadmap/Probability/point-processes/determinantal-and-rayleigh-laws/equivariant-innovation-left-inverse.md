# Pointwise equivariant left inverse of the innovation map

Let $\Gamma$ be a countable group and $\mathcal C=C([0,\infty),\mathbb R)$ with its compact-open Borel structure. Use the left shift on coordinate fields, $(g\cdot y)_i=y_{g^{-1}i}$. Let $b:[0,\infty)\times\mathbb R^\Gamma\to[0,1]^\Gamma$ be measurable and satisfy $b(t,g\cdot x)=g\cdot b(t,x)$. Suppose some $L\ge0$ satisfies

$$
\bigl(\forall j,\ |x_j-x'_j|\le D\bigr)\quad\Longrightarrow\quad
|b_i(t,x)-b_i(t,x')|\le LD
$$

for all $D\ge0$, $t,x,x'$ and $i$. For $y\in\mathcal C^\Gamma$ define the innovation map by

$$
\mathcal I(y)_i(t)=y_i(t)-\int_0^t b_i(s,y(s))\,ds,
\qquad y(s)=(y_j(s))_{j\in\Gamma}.
$$

Then $\mathcal I$ is a measurable embedding and admits a measurable left inverse $Z:\mathcal C^\Gamma\to\mathcal C^\Gamma$ satisfying $Z(g\cdot w)=g\cdot Z(w)$ for every $g,w$. One can take $Z$ to be the inverse on the range of $\mathcal I$ and the field of all-zero paths off that range. Surjectivity is not asserted.

## Depends on

- [Left shifts and equivariant factors](binary-law-generating-models.md)

## Proof depends on

- [Uniqueness for a bounded coordinate drift in a Volterra equation](bounded-drift-volterra-uniqueness.md)

## Sources

- OpenAI Math, [`InnovationInverse.lean`, lines 18–129](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/InnovationInverse.lean#L18-L129), `innovation_measurableEmbedding`, `inverseOnImage_leftTranslate` and `exists_equivariant_innovation_leftInverse`; [`DecoderUniqueness.lean`, lines 43–99](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/DecoderUniqueness.lean#L43-L99), uniqueness of the bounded-drift decoder.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof, which uses this inverse in [`factor_of_reference_innovation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/InnovationSampler.lean#L18-L51).
