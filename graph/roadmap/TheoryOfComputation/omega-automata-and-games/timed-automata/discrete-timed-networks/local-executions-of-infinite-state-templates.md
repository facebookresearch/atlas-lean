# Local execution preservation for infinite-state templates

The local clock configurations of a timed template $T$ form the state set $S\times\mathbb{N}^C$ of the broadcast template $P_T$, where $S$ is its finite control state set and $C$ its clocks. Section 4 lifts the finite-state requirement for this template. To compare its local words with those of the finite clipped template, Lemma 4.3 calls on the mutual-simulation result of Lemma 3.5(2).

An expansion should formulate the simulation argument for this possibly infinite source and the finite target: identify the matching initial configurations, action labels and active processes for each finite population. For the controller setting, distinguish the relation on the controller from the relation on each worker and identify the words read at the observed worker. The population remains finite even when the space of clock valuations is infinite.

## Depends on

- [Discrete timed networks with rendezvous](timed-network.md)
- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Local execution words of network processes](local-execution-words.md)

## Proof depends on

- [Mutual simulation preserves local execution words](simulation-and-local-executions.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §2.1 (simulation), Definition 3.1 and Lemma 3.5(2); §4, footnote 6 on p. 27:20, Lemma 4.3 on p. 27:21 and the controller construction on p. 27:24.
