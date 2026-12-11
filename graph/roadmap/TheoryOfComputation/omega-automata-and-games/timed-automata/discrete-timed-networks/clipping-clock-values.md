# Clipping clock values preserves local executions

Let $T$ be a discrete timed-network template. Suppose its nonempty finite set $CP$ of clock predicates contains the predicates tested by its guards. Put $d=1+\max\{c:x>c\text{ or }x=c\text{ occurs in }CP\}$. Replace each local state $(q,K)$ by $(q,\widehat K)$, where $\widehat K(x)=\min\{K(x),d\}$. Take the images of the initial states, state labels and transitions under this map, with time steps labeled as symmetric broadcasts. This yields a finite RB-template $U$. Across all positive population sizes, $T$ and $U$ have exactly the same finite and infinite local execution words over $2^{AP\cup CP}$.

The source pairs each local configuration with its clipped configuration. The tests have the same truth values on both sides; a clock reset agrees with clipping, and a broadcast advances a clipped clock only up to $d$. The resulting bisimulation preserves the observed executions. In Figure 4, for example, the tests compare one clock with $2$: the finite template has clock levels $0,1,2,3$, with a broadcast loop at level $3$. The controller variant applies this construction to the controller and worker templates separately.

## Depends on

- [Discrete timed networks with rendezvous](timed-network.md)
- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Local execution words of network processes](local-execution-words.md)

## Proof depends on

- [Local execution preservation for infinite-state templates](local-executions-of-infinite-state-templates.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §4, footnote 6 (the possibly infinite template); Lemma 4.3 (execution-language conclusion and its proof) and Figure 4, pp. 27:21–22; §4, “Timed Networks with a Controller”, p. 27:24.
