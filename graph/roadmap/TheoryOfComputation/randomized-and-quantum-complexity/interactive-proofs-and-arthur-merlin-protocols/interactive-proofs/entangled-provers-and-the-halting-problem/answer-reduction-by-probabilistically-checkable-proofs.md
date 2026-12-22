# Answer reduction through oracularization and probabilistically checkable proofs

There is a polynomial-time transformation mapping a tuple $(\mathcal{V}, \lambda, \mu, \sigma)$, where $\lambda, \mu, \sigma$ are positive integers and the verifier $\mathcal{V} = (S, D)$ is in normal form with $\ell$ levels and has a decider in the timeout-counter form defined in Section 3.1 (a counter halts it, rejecting, at a timeout bound that its description determines), to a normal form verifier $\mathcal{V}^{\mathrm{AR}}$, and there are universal constants $C_{\mathrm{AR}}$ (a positive integer), $a > 0$ and $0 < b < 1$, with the following properties (Ji–Natarajan–Vidick–Wright–Yuen, arXiv:2001.04383v4, Theorem 10.30). Suppose that the description of $D$ has length at most $\sigma$ and that, for all $n \ge 2$, the decider halts within $(2^{\lambda n})^\mu$ steps and the sampler within $(\lambda n)^\mu$ steps on every input with index $n$. In that case $\mathcal{V}^{\mathrm{AR}}$ has $\max\{\ell + 2, 5\}$ levels, and its sampler and decider run in time $\mathrm{poly}((\lambda n)^\mu, \sigma)$. Under these hypotheses and for all $n \ge C_{\mathrm{AR}}$, the transformation preserves value-$1$ projective, consistent, commuting (PCC) strategies (if $\mathcal{V}_n$ has one, so does $\mathcal{V}^{\mathrm{AR}}_n$) and satisfies the soundness bound: for every $\varepsilon > 0$, if $\omega^*(\mathcal{V}^{\mathrm{AR}}_n) > 1 - \varepsilon$, then $\omega^*(\mathcal{V}_n) \ge 1 - \delta(\varepsilon, n)$ where $\delta(\varepsilon, n) = \sigma^a \bigl((\lambda n)^{\mu a} \varepsilon^b + (\lambda n)^{-\mu b}\bigr)$.

## Proof sketch

Oracularization lets one prover receive both questions and return both answers, so the decision predicate becomes a function of a single answer string. The provers are then asked to encode a probabilistically checkable proof of proximity that the decider accepts, and the verifier reads only a constant number of locations, tested by a low-degree test whose quantum soundness controls entangled cheating. Composition with the PCP theorem shrinks the decision time to polylogarithmic.

## Remarks

The source's claims beyond the statement above. When the paper proves its compression theorem, it applies this theorem to the verifier that question reduction returns, with a gap $\varepsilon_1(n)$ fixed at that step. It chooses $\mu$ so that $(\lambda n)^{-\mu b} < \varepsilon_1(n)/(2\sigma^a)$ for all $n \ge 2$, sets $\varepsilon_2(n) = \bigl(\varepsilon_1(n)/(3\sigma^a (\lambda n)^{\mu a})\bigr)^{1/b}$ and states that $\delta(\varepsilon_2(n), n) < \varepsilon_1(n)$ (arXiv:2001.04383v4, proof of Theorem 12.1, after (186), p. 187, and at (189), p. 188).

## Depends on

- [Conditionally linear question distributions](conditionally-linear-question-distributions.md)
- [Synchronous two-prover games](synchronous-two-prover-games.md)

## Proof depends on

- [Question reduction by introspection](question-reduction-by-introspection.md)
- [The PCP theorem: NP = PCP(O(log n), O(1))](../../../../pcp-and-inapproximability/pcp-theorem.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021) (not read; unverified); arXiv:2001.04383v4, Section 3.1, Definition 5.30, Theorem 10.30 and the proof of Theorem 12.1. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 20 December 2026).
- Anand Natarajan, John Wright, "NEEXP is contained in MIP*", FOCS (2019); arXiv:1904.05870.
