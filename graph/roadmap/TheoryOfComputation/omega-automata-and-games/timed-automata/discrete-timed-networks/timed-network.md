# Discrete timed networks with rendezvous

A discrete timed-network template consists of a finite state set $S$, an initial set $I\subseteq S$, a labeling $\lambda:S\to 2^{AP}$ by a finite set of propositions, and edges labeled by the roles $a_1,\ldots,a_k$ of rendezvous actions. It also has a finite set $C$ of clocks and a set $CP$ of observable clock predicates. A clock predicate is $x>c$ or $x=c$ for $x\in C$ and $c\in\mathbb N$ (including $0$). Each edge has a guard, a Boolean combination of clock predicates, and a reset set contained in $C$.

For a positive population size $n$, each copy starts in a state in $I$ with every clock zero. Its local configuration $(q,K)$ consists of its state and a valuation $K:C\to\mathbb N$. A rendezvous on $a$ selects $k$ distinct processes; the process selected for role $j$ must have an $a_j$-edge whose guard holds at its own valuation. The selected processes take these edges simultaneously and zero just the clocks in their respective reset sets. Other processes do not move. Alternatively, **all** processes can take a time step: every clock advances by one and every control state stays put. The label of $(q,K)$ consists of $\lambda(q)$ and all predicates in $CP$ satisfied by $K$.

Section 3.2 also allows **mixed arities**: an action $a$ has its own number $j$ of roles, $1\leq j\leq k$, rather than every action having exactly $k$. A step on $a$ chooses just $j$ distinct participants, one per role, whose guards hold. Only they move and apply their resets. An action of arity one is an internal move of a single process; it needs no partners. A global time step still advances every clock.

Without a controller all $n$ copies run the same template $T$. With a controller there is one copy of $T_C$ in addition to $n\geq1$ copies of $T$; the controller follows the same global step rules using its own edges, clocks and guards. The input size convention counts states and edges, guards, reset sets and clock predicates, with constants written in unary.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §3.2, pp. 27:10–11 (mixed arities); Definition 4.1 and the construction of $P_T$, pp. 27:19–21; “Timed Networks with a Controller”, p. 27:24.
