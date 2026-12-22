# Pauli basis test with polylogarithmic question length

For every $n$ there is a synchronous game $\mathrm{PB}_n$ with conditionally linear question distribution, questions of length $\mathrm{polylog}(n)$ and answers of length $\mathrm{poly}(n)$, sampled and decided in time $\mathrm{poly}(n)$, such that

- (completeness) the honest strategy that shares $n$ EPR pairs and answers question type $W \in \{X, Z\}$ by measuring all $n$ qubits in the corresponding Pauli basis wins with probability $1$;
- (soundness) every strategy winning with probability $1 - \varepsilon$ is, up to a local isometry on each prover, $\delta$-close in the state-dependent norm to the honest strategy tensored with an auxiliary state, where $\delta \le a\,(\log(n)^{a}\,\varepsilon^{b} + \log(n)^{-b})$ for universal constants $a \ge 1$ and $0 < b \le 1$.

## Proof sketch

Answers are interpreted as evaluations of low individual degree polynomials over a field of characteristic $2$ encoding the $n$-bit Pauli measurement outcomes. The quantum soundness of the low-degree (tensor code) test shows that near-optimal provers measure according to a single global projective measurement with outcomes in the code. The test also asks for single bits computed from the outcomes, and for honest provers a bit of $X$ type and a bit of $Z$ type are two-outcome measurements that either commute or anticommute; commutation is tested by asking for both bits at once, and anticommutation by means of the Magic Square game of Section 7.2 (arXiv:2001.04383v4, Section 7.3.1). In the analysis (Appendix A) the rigidity of that game (Theorem 7.10) gives approximate anticommutation, the $X$ and $Z$ observables are extended by EPR pairs so that they commute approximately and merged into a single strategy for the classical test of low individual degree (Section 7.1), the soundness of that test (Theorem 7.8) is applied, and the result is pulled apart into $X$ and $Z$ observables that obey the Pauli relations exactly and stay close to those of the provers.

## Depends on

- [Conditionally linear question distributions](conditionally-linear-question-distributions.md)
- [Synchronous two-prover games](synchronous-two-prover-games.md)

## Proof depends on

- [Quantum soundness of the low individual degree test](../entangled-nonlocal-games/quantum-low-individual-degree-test/quantum-soundness-of-low-individual-degree-test.md)
- [Projective strategies suffice (Naimark dilation)](../entangled-nonlocal-games/projective-strategies-suffice.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021) (not read; unverified); arXiv:2001.04383v4, Sections 7.1 to 7.3, Theorems 7.8, 7.10 and 7.14 and Appendix A. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 20 December 2026).
- Anand Natarajan, Thomas Vidick, "Low-degree testing for quantum states, and a quantum entangled games PCP for QMA", FOCS (2018); arXiv:1801.03821.
- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "Quantum soundness of testing tensor codes", Discrete Analysis (2022), FOCS (2021); arXiv:2111.08131.
