# Local execution words of network processes

Consider a family of networks of arbitrarily large finite size. Fix an ordinary process in each size. In a run from an initial configuration, project onto that process by retaining **only edges on which it participates**, including a participating self-loop. A rendezvous of other processes contributes no letter. Every time step or broadcast involves the observed process. Label the resulting local path by the states it visits: for a finite nonempty edge path, read the source of each edge and the final destination; for an infinite edge path, read the successive sources. If the process takes no edge, its projection is an empty edge sequence. Section 2.1 assigns no path label to that sequence. Under the positive-length convention of Proposition 5.9(1), it contributes no execution word, not even a one-letter word for the initial state. A finite local path of $m\geq1$ edges contributes $m+1$ letters, regardless of the number of global steps.

Write $E_{\rm fin}$ and $E_{\rm inf}$ for the resulting sets of finite and infinite execution words, respectively, taking the union over all population sizes. With identical processes one may observe process 1. With one controller and $n\geq1$ ordinary processes one observes process 2: symmetry makes it representative of the ordinary copies, **not** of the controller. In a timed network each letter contains the current state propositions and the observable clock predicates true at that local valuation.

## Depends on

- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Rendezvous networks with asymmetric broadcast](asymmetric-broadcast.md)
- [Discrete timed networks with rendezvous](timed-network.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §2.1 (labels of paths), §3.3 (participation and projection), §3.5 (distinguished process), §4 (observation of clock predicates), and Proposition 5.9(1), p. 27:29 (positive finite path length).
