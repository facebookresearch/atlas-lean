# Existential and universal model checking of one-counter automata

Let $\mathcal A = (Q, q_{\mathrm{in}}, \Delta, \mu)$ be a [one-counter automaton](one-counter-automata-with-state-labels.md), with or without succinct updates, and let $\varphi$ be a sentence of [freeze LTL](freeze-ltl-with-order-tests.md). An infinite run $(q_0, v_0)(q_1, v_1)\cdots$ of $\mathcal A$ *satisfies* $\varphi$ if its data word $(\mu(q_0), v_0)(\mu(q_1), v_1)\cdots$ satisfies $\varphi$. Write $\mathcal A \models_\exists \varphi$ if some infinite initialized run of $\mathcal A$ satisfies $\varphi$, and $\mathcal A \models_\forall \varphi$ if every infinite initialized run of $\mathcal A$ satisfies $\varphi$. If $\mathcal A$ has no infinite initialized run, then $\mathcal A \models_\forall \varphi$ holds and $\mathcal A \models_\exists \varphi$ fails.

For a class $\mathcal C$ of such automata and a set $L$ of freeze LTL formulas, *existential model checking* of $\mathcal C$ against $L$ is the decision problem whose input is an automaton $\mathcal A \in \mathcal C$ and a sentence $\varphi \in L$, and whose question is whether $\mathcal A \models_\exists \varphi$. *Universal model checking* of $\mathcal C$ against $L$ has the same input and asks whether $\mathcal A \models_\forall \varphi$.

## Depends on

- [One-counter automata with state labels](one-counter-automata-with-state-labels.md)
- [Freeze LTL with order tests on infinite data words](freeze-ltl-with-order-tests.md)

## Proof depends on

None.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: satisfaction of a sentence by a run and the existential problem (§2.2, p. 33:5); the universal problem (§5, p. 33:18). <https://arxiv.org/abs/1609.06124v8>
