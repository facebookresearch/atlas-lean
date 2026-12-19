# Undecidability of almost-sure recurrence with persistence for lossy channel schedulers

Let $\mathcal N$ be a nondeterministic probabilistic lossy channel system. Its finite control graph has send, receive and internal rules operating on unbounded FIFO channels over a finite message alphabet; every location has a non-receive rule. A deterministic scheduler chooses an enabled rule after each finite history of configurations. First that rule fires, then each stored message is independently lost with a fixed probability $\tau\in(0,1)$. The scheduler may use the entire history: there is no finite-memory restriction.

Given $\mathcal N$, a starting location $q$ and two sets $A,B$ of control locations, it is undecidable whether **some** scheduler $U$ has

$$
\Pr^U_{(q,\varepsilon)}(\mathbf G\mathbf F B\;\wedge\;\mathbf F\mathbf G A)=1.
$$

All channels start empty. Both conditions concern the same run: it visits $B$ infinitely often and, from some point onward, never leaves $A$.

## Proof sketch

Baier, Bertrand and Schnoebelen reduce from boundedness of a lossy channel system. In their Figure 7, the set for recurrence is the singleton `success`, and the set for persistence consists of all locations except `fail`. A scheduler achieves the displayed probability one in the constructed system exactly when the original system is unbounded.

## Depends on

- [Lossy channel systems](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Deterministic state-history scheduler](../../../../ComputerScience/heuristic-search-and-planning/markov-decision-processes/scheduler.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The boundedness reduction for probabilistic lossy channel schedulers](boundedness-reduction-for-schedulers.md)

## Sources

- C. Baier, N. Bertrand and P. Schnoebelen, [*Verifying nondeterministic probabilistic channel systems against ω-regular linear-time properties*](https://doi.org/10.1145/1297658.1297663), ACM Transactions on Computational Logic 9(1), article 5 (2007). [Authors' version](https://arxiv.org/abs/cs/0511023v3), §2 (losses and schedulers) and §5.3.2, Lemma 5.12 and Figure 7.
