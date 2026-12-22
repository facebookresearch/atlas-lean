# The halting problem reduces to the entangled value gap problem

There is a polynomial-time computable map sending a Turing machine $M$, given by its description, to a two-prover one-round game $G_M$ (with conditionally linear questions), where the family $(G_M)_M$ indexed by these descriptions is uniformly generated, such that

- if $M$ halts on the empty input then $\omega^*(G_M) = 1$;
- if $M$ does not halt then $\omega^*(G_M) \le 1/2$.

## Proof sketch

By the recursion theorem build a normal form verifier $\mathcal{V}^M$ that on index $n$ runs $M$ for $n$ steps, accepts if $M$ has halted, and otherwise executes $\mathrm{Compress}(\mathcal{V}^M, \lambda)$ at index $n$, i.e. simulates its own behaviour at index $2^n$ (the parameter $\lambda$ is chosen below). If $M$ halts at time $t$ then index $n \ge t$ is accepting and value $1$ propagates down to the index $C_0$ by completeness of compression, where $C_0$ is the universal constant of the compression theorem. If $M$ never halts, a value above $1/2$ at the index $C_0$ would force strategies of ever growing dimension at indices $2^{C_0}, 2^{2^{C_0}}, \dots$, contradicting finiteness of the dimension, so the index $C_0$ has value at most $1/2$; take $G_M = \mathcal{V}^M_{C_0}$. The parameter $\lambda$ of the compression is computed from the description of $M$ in polynomial time and is polynomial in its length, chosen so that $\mathcal{V}^M$ is $\lambda$-bounded (Lemma 12.5); the map $M \mapsto G_M$ and the sampler and decider of $G_M$ then run in time polynomial in that length (proof of Theorem 12.6).

## Depends on

- [Conditionally linear question distributions](conditionally-linear-question-distributions.md)
- [Uniformly generated families of two-prover one-round games](uniformly-generated-game-families.md)

## Proof depends on

- [Gap-preserving compression of normal form verifiers](gap-preserving-compression-of-normal-form-verifiers.md)
- [The halting problem is undecidable by multi-stack machines](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Parametrized s-m-n theorem](../../../../computability/exists-computable-code.md)
- [Rogers's fixed-point theorem for acceptable numberings](../../../../computability/undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021) (not read; unverified); arXiv:2001.04383v4, Section 12.2: Figure 16, Lemmas 12.3 and 12.5 and Theorem 12.6 with its proof. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 20 December 2026).
