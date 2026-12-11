# A one-clock network encodes symmetric broadcast

For an RB-template $P$ with state propositions $AP$, there is a discrete timed-network template $T$ constructible in linear time, using one clock $c$ with observed predicates $c=0$ and $c=1$. Its local executions encode those of $P$ as follows. For a finite or infinite word $w$ of $T$, let $h(w)$ keep only the letters containing $c=0$, then intersect each retained letter with $AP$. The set of local executions of $P$, over all positive population sizes, is exactly $\{h(w):w\text{ is a local execution of }T\}$. This is an equality for the union of finite and infinite words; filtering need not preserve length.

The source keeps each original rendezvous, guards it by $c=0$, and resets no clock on it. A broadcast edge becomes a one-process move guarded by $c=1$ that resets $c$. This uses the paper's convention allowing one-process rendezvous (§3.2). Starting with clocks zero, a symmetric broadcast is simulated by one global tick and one such move per copy. In the converse direction the proof matches the projection of the observed process, not the entire configuration: a process that misses its reset before the next tick can no longer participate in a guarded move. Section 4 uses the same encoding for the separate controller and worker templates.

## Depends on

- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Discrete timed networks with rendezvous](timed-network.md)
- [Local execution words of network processes](local-execution-words.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §2.1 (subsequence and alphabet restriction), §3.2 (one-process rendezvous), and Lemma 4.4 with its proof, pp. 27:22–24; §4, “Timed Networks with a Controller”, p. 27:24.
