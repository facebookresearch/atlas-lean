# Uniqueness for a bounded coordinate drift in a Volterra equation

Let $I$ be any index set, let $L\ge 0$, and let $b(t,x)\in[0,1]^I$ for $t\ge 0$ and $x\in\mathbb R^I$. Suppose that, whenever $D\ge 0$ and $|x_j-x'_j|\le D$ for all $j$, one has $|b_i(t,x)-b_i(t,x')|\le LD$ for every $i$. Fix an input field $w=(w_i(t))$. If two fields $z,z'$ both satisfy

$$
z_i(t)=w_i(t)+\int_0^t b_i(s,z(s))\,ds\qquad(i\in I,\ t\ge 0)
$$

with interval-integrable coordinate drift terms on every $[0,t]$, then $z_i(t)=z'_i(t)$ for all $i,t$. The equation uses the same input $w$ in both runs. No boundedness of the path fields is assumed, and existence of a solution is not part of the assertion.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI Math, [`DecoderUniqueness.lean`, lines 43–119](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/DecoderUniqueness.lean#L43-L119), `uniform_volterra_unique` and `bounded_drift_decoder_unique`.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof, which uses the uniqueness theorem in [`innovation_injective`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/InnovationInverse.lean#L18-L45).
