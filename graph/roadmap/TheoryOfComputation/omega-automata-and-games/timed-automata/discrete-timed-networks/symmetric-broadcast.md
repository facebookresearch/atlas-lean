# Rendezvous networks with symmetric broadcast

Fix a finite set of actions and a rendezvous arity $k\geq 1$. The roles of an action $a$ are $a_1,\ldots,a_k$. A rendezvous-broadcast (RB) template has finitely many states $S$, initial states $I\subseteq S$, and a label $\lambda(s)\subseteq AP$ at each state, for a finite set of atomic propositions $AP$. Its edges carry either a role or the single broadcast letter $b$. Every state has at least one outgoing $b$-edge.

For $n\geq 1$, a configuration of $P^n$ assigns a state to each of $n$ copies of the template $P$. Initially every copy is in an initial state. A rendezvous on $a$ chooses $k$ **distinct** copies, one for each role. Each takes its corresponding edge simultaneously; no other copy moves. A symmetric broadcast instead has **every** copy take a $b$-edge, with no designated sender. The parameterized system $P^\infty$ is the union over finite $n$, not a system with an infinite population.

With a controller (an RBC-system), there is one copy of a distinguished template $P_C$ and $n\geq 1$ copies of $P$ with the same communication alphabet. Process 1 uses $P_C$; processes $2,\ldots,n+1$ use $P$. The same rendezvous and broadcast rules apply to all participants.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), Definitions 3.1–3.2 and §3.5, pp. 27:9–10, 27:13–14.
