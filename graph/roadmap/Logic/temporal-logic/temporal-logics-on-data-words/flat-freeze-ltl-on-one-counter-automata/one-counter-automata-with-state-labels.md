# One-counter automata with state labels

Fix a countably infinite set $\mathcal P$ of atomic propositions. A *one-counter automaton* (OCA) is a tuple $\mathcal A = (Q, q_{\mathrm{in}}, \Delta, \mu)$ of a finite set $Q$ of states, an initial state $q_{\mathrm{in}} \in Q$, a finite set of transitions $\Delta \subseteq Q \times \{+1, 0, -1, {=}0\} \times Q$ and a labelling $\mu$ that assigns to each state $q$ a finite set $\mu(q) \subseteq \mathcal P$. A *configuration* is a pair $(q, v) \in Q \times \mathbb N$ of a state and a counter value. There is a step $(q, v) \to (q', v')$ when some transition $(q, \mathit{op}, q') \in \Delta$ has either $\mathit{op} \in \{+1, 0, -1\}$ and $v' = v + \mathit{op}$, or $\mathit{op}$ the zero test ${=}0$ and $v = v' = 0$. Since counter values lie in $\mathbb N$, a step never makes the counter negative: a transition with update $-1$ is blocked at counter value $0$.

A *one-counter automaton with succinct updates* (OCA(S)) is defined in the same way, except that the update of a transition may be any integer $z \in \mathbb Z$, written in binary, with step $(q, v) \to (q', v + z)$ when $v + z \ge 0$. Every OCA is an OCA(S). The size of an OCA(S) is $|Q| + |\Delta| + \sum_{q \in Q} |\mu(q)|$ plus the sum of $\log |z|$ over the transitions whose update $z$ is nonzero.

A *run* is a sequence of configurations $(q_0, v_0)(q_1, v_1)\cdots$, finite or infinite, with a step from each configuration to the next; a single configuration is a run. A run is *initialized* if $(q_0, v_0) = (q_{\mathrm{in}}, 0)$. An infinite run induces the *data word* $(\mu(q_0), v_0)(\mu(q_1), v_1)\cdots$, an infinite sequence of pairs made of a finite set of propositions and a natural number.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Definition 2.1, its runs, and the special cases OCA(S) and OCA that follow it (§2.1, pp. 33:3–33:4); the data word of a run (§2.2, p. 33:5). <https://arxiv.org/abs/1609.06124v8>
