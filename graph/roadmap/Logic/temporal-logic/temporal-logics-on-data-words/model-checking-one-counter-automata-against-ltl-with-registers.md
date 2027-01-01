# Model checking one-counter automata against LTL with registers

Given a [one-counter automaton](one-counter-automaton.md) $\mathcal A=(Q,q_I,\delta,F)$, finite and infinite accepting runs of $\mathcal A$ can be viewed as finite and infinite data words over the alphabet $Q$. For a run $\rho$, the [equivalence relation](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) $\sim^\rho$ is defined by $i\sim^\rho j$ if and only if the counter value at position $i$ of $\rho$ equals the counter value at position $j$ of $\rho$.

The finitary and infinitary existential model-checking problems over one-counter automata for LTL with registers, written $\mathrm{MC}(\mathrm{LTL})^{\ast}$ and $\mathrm{MC}(\mathrm{LTL})^\omega$, take as input a one-counter automaton $\mathcal A=(Q,q_I,\delta,F)$ and a sentence $\varphi$ in [LTL with registers](ltl-with-registers.md) over the alphabet $Q$; the question is whether there is a finite, respectively infinite, accepting run $\rho$ of $\mathcal A$ such that $\rho,0\models\varphi$. When the answer is yes, we write $\mathcal A\models^{\ast}\varphi$, respectively $\mathcal A\models^\omega\varphi$.

We write $\mathrm{MC}(\mathrm{LTL})^\alpha_n$ for the restriction of $\mathrm{MC}(\mathrm{LTL})^\alpha$ to formulae with at most $n$ registers, where $\alpha$ is $\ast$ or $\omega$. We write $\mathrm{PureMC}(\mathrm{LTL})^\alpha_n$ for the restriction of $\mathrm{MC}(\mathrm{LTL})^\alpha_n$ to formulae whose atomic formulae are only of the form ${\uparrow_r}$. Given a set $\mathcal O$ of temporal operators, we write $\mathrm{MC}(\mathrm{LTL})^\alpha_n[\mathcal O]$ and $\mathrm{PureMC}(\mathrm{LTL})^\alpha_n[\mathcal O]$ for the restrictions to formulae using only temporal operators in $\mathcal O$.

## Depends on

- [One-counter automata](one-counter-automaton.md)
- [LTL with registers](ltl-with-registers.md)
- [Equivalence relation](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: §2.2 (model-checking problems).
