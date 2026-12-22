# Question reduction by introspection

There is a polynomial-time transformation mapping a triple $(\mathcal{V}, \lambda, \ell)$, where $\mathcal{V}$ is any pair of Turing machines and $\lambda, \ell$ are positive integers, to a normal form verifier $\mathcal{V}^{\mathrm{intro}}$ with $5$ levels. Its sampler runs in time $\mathrm{poly}(n, \lambda, \ell)$, which bounds the length of the questions at index $n$ (polylogarithmic in $N = 2^n$), and its decider is in the timeout-counter form defined in Section 3.1 (a counter halts it, rejecting, at a timeout bound that its description determines) with timeout bound $\mathrm{poly}(2^{\lambda n}, \ell)$, hence running time $\mathrm{poly}(2^{\lambda n}, \ell)$. For every $\ell$ there are constants $a > 0$ and $0 < b < 1$ that depend on $\ell$, such that for every $\lambda$-bounded normal form verifier $\mathcal{V} = (S, D)$ with $\ell$ levels (the descriptions of $S$ and $D$ have length at most $\lambda$ and, for $n \ge 2$, each of $S$ and $D$ halts within $n^\lambda$ steps on every input with index $n$; Definition 5.32) and every $n$ (Ji–Natarajan–Vidick–Wright–Yuen, arXiv:2001.04383v4, Theorem 8.3):

- *(Completeness)* if $\mathcal{V}_{2^n}$ has a value-$1$ projective, consistent, commuting (PCC) strategy, then so does $\mathcal{V}^{\mathrm{intro}}_n$;
- *(Soundness)* for every $\varepsilon > 0$, if $\omega^*(\mathcal{V}^{\mathrm{intro}}_n) > 1 - \varepsilon$, then $\omega^*(\mathcal{V}_{2^n}) \ge 1 - \delta(\varepsilon, n)$ where $\delta(\varepsilon, n) = a\bigl((\lambda n)^a \varepsilon^b + (\lambda n)^{-b}\bigr)$.

## Proof sketch

Instead of sending the provers their questions, the verifier commands them to sample the questions themselves by measuring shared EPR pairs in a basis prescribed by the conditionally linear structure of the sampler. The Pauli basis test certifies that the provers' measurements are the honest Pauli measurements, so the self-sampled questions are distributed correctly and cannot be adapted by a cheating prover. Conditional linearity is what makes the two provers' samples jointly simulable by local Pauli measurements.

## Remarks

The source's claims beyond the statement above. When the paper proves its compression theorem, it applies this theorem with $\ell = 9$ and, for the constants $a$ and $b$ of that case, sets $\varepsilon_1(n) = (8a(\lambda n)^a)^{-1/b}$; it shows that $\delta(\varepsilon_1(n), n) < 1/2$ for all $n \ge (4a)^{1/b}$ (arXiv:2001.04383v4, proof of Theorem 12.1, (183) and (184), pp. 186 to 187).

## Depends on

- [Conditionally linear question distributions](conditionally-linear-question-distributions.md)
- [Synchronous two-prover games](synchronous-two-prover-games.md)
- [Uniformly generated families of two-prover one-round games](uniformly-generated-game-families.md)

## Proof depends on

- [Pauli basis test with polylogarithmic question length](introspectable-pauli-basis-test.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021) (not read; unverified); arXiv:2001.04383v4, Section 3.1, Definitions 5.30 and 5.32, Theorem 8.3, Remark 8.7 and the proof of Theorem 12.1. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 20 December 2026).
