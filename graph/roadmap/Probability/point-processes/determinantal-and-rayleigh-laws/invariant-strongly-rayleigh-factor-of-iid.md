# Invariant strongly Rayleigh laws are factors of IID

Let $\Gamma$ be a countable group and $\mu$ a probability law on $\{0,1\}^\Gamma$ invariant under the left shifts $(g\cdot x)_h=x_{g^{-1}h}$. Suppose every finite marginal is strongly Rayleigh: for every finite $F\subseteq\Gamma$, the polynomial

$$
G_F(z)=\mathbb E_\mu\!\left[\prod_{j\in F:X_j=1} z_j\right]
$$

is nonzero whenever all coordinates of $z\in\mathbb C^F$ have positive imaginary part. There is a measurable map $\Phi:[0,1]^\Gamma\to\{0,1\}^\Gamma$ such that

$$
\Phi(g\cdot u)=g\cdot\Phi(u)\quad\text{for every }g\in\Gamma,\ u\in[0,1]^\Gamma,
\qquad \Phi_*\bigl(\mathrm{Unif}[0,1]^{\otimes\Gamma}\bigr)=\mu.
$$

This does not require amenability or finite generation. The equivariance is pointwise on the entire label space, not just almost everywhere under the input law. The documented check of the cited external Lean theorem is dated 10 October 2026.

## Depends on

- [Finite generating polynomials, left shifts and factors of IID](binary-law-generating-models.md)

## Proof depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Countable observation drift for strongly Rayleigh laws](rayleigh-group-observation-drift.md)
- [The product Wiener law of the observation innovations](iid-brownian-observation-innovations.md)
- [Pointwise equivariant left inverse of the innovation map](equivariant-innovation-left-inverse.md)

## Sources

- OpenAI Math, [`OAI.Problem336AdditiveD139.strongly_rayleigh_group_factor`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/Main.lean#L39-L46); [`GroupFactorProof.lean`, lines 42–54](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupFactorProof.lean#L42-L54), finite-response bridge; [`PathSamplerTransfer.lean`, lines 42–81](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/PathSamplerTransfer.lean#L42-L81), integer-time asymptotic readout and transfer to IID labels.
- [Fixed Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/StronglyRayleighDPP.json) and its [documented Lean and nanoda check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671), run 38051470892. [Earlier Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L147-L151) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md).
- OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf), preprint of 25 September 2026, Theorem 1.3.
- R. Lyons, [*Determinantal probability: basic properties and conjectures*](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf), Proc. ICM 2014, §5.2, Theorem 5.5, for the earlier determinantal Bernoulli result in the amenable case; [arXiv:1406.2707](https://arxiv.org/abs/1406.2707).
