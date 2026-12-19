# Action models

Fix a finite nonempty set $I$ of agents and a language $\mathcal L$. An *action model* (or *event model*) over $\mathcal L$ is a tuple $A=(E,(Q_a)_{a\in I},\operatorname{pre})$, where $E$ is a nonempty finite set of events, $Q_a\subseteq E\times E$ is a binary relation for each agent $a$, and $\operatorname{pre}:E\to\mathcal L$ assigns a precondition to every event. No frame condition is imposed on $Q_a$. A *pointed action model* is a pair $(A,e)$ with $e\in E$ the designated event. These are action models without factual postconditions.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Fall 2026 edition, §3.1, “Action model”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#Actm): nonempty finite agents and events, event relations, preconditions and the distinguished event.
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.1, Definition 32 and the paragraph following it, p. 1643: the precondition-only action model is the case of identity substitutions.
