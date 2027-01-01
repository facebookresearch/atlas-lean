# Purification for LTL with registers

Given a [one-counter automaton](one-counter-automaton.md) $\mathcal A=(Q,q_I,\delta,F)$ and a sentence $\varphi$ in [LTL with registers](ltl-with-registers.md) $\mathrm{LTL}^{\downarrow,Q}_n$, one can compute in [logarithmic space](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) in $|\mathcal A|+|\varphi|$ a one-counter automaton $\mathcal A_P$ and a formula $\varphi_P$ in $\mathrm{LTL}^{\downarrow,\emptyset}_{\max(n,1)}$ such that, for the [model-checking relations](model-checking-one-counter-automata-against-ltl-with-registers.md) $\models^{\ast}$ and $\models^\omega$, $\mathcal A\models^{\ast}\varphi$ holds if and only if $\mathcal A_P\models^{\ast}\varphi_P$ holds, and $\mathcal A\models^\omega\varphi$ holds if and only if $\mathcal A_P\models^\omega\varphi_P$ holds. Moreover, $\mathcal A$ is [deterministic](deterministic-one-counter-automaton.md) if and only if $\mathcal A_P$ is deterministic.

## Depends on

- [One-counter automata](one-counter-automaton.md)
- [Deterministic one-counter automata](deterministic-one-counter-automaton.md)
- [LTL with registers](ltl-with-registers.md)
- [Model checking one-counter automata against LTL with registers](model-checking-one-counter-automata-against-ltl-with-registers.md)
- [Log-space computable functions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

None.

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: Lemma 5 (purification).
