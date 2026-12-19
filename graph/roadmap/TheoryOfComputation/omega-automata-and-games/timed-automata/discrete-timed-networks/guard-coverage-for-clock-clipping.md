# Guard coverage for clock clipping

Definition 4.1 distinguishes a timed template's set $CP$ of observable clock predicates from the Boolean guards on its edges. Lemma 4.3 chooses the clipping threshold $d$ as one more than the largest constant in $CP$. The finite-word decision problem takes a controller template, a worker template, and a specification over the worker's observations.

An expansion should identify the threshold construction for every input to that problem: account for an empty $CP$ and for guards testing predicates not listed in $CP$, for each of the two templates. Specify which predicates must be preserved to enable transitions and which are read by the given specification. The target is an effective finite representation, not a polynomial size bound.

## Depends on

- [Discrete timed networks with rendezvous](timed-network.md)
- [Parameterized model checking of local executions](local-model-checking.md)

## Proof depends on

- [Clipping clock values preserves local executions](clipping-clock-values.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), Definition 4.1 and footnote 4, pp. 27:19–20; Lemma 4.3 and its proof, p. 27:21; “Timed Networks with a Controller” and Corollary 4.7(2), p. 27:24.
