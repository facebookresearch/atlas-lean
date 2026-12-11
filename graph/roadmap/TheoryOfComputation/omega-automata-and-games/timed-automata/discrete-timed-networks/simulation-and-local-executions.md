# Mutual simulation preserves local execution words

Let $P$ and $Q$ be **finite** rendezvous-broadcast templates over the same atomic propositions and edge-label alphabet. A simulation from $P$ to $Q$ relates each initial state of $P$ to an initial state of $Q$. Related states have equal labels, and every edge of $P$ from a related pair has a matching edge of $Q$ with the same edge label and related destinations. If there is a simulation in each direction, the two parameterized systems have the same set of local execution words, finite and infinite.

The proof lifts each simulation pointwise to configurations of the same population size. Matching runs have the same state labels and the same global communication labels, so each process participates at the same positions and sees the same sequence of local labels.

## Depends on

- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Local execution words of network processes](local-execution-words.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), Lemma 3.5(1–2) and its proof, pp. 27:11–12; §2.1 (simulation).
