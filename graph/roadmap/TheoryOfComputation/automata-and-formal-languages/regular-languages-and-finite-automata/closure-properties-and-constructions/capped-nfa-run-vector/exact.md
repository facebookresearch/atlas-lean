# Saturating the per-state counts preserves every pooled threshold up to the cap

For each word the deterministic state contains the exact path counts clipped at $k$. The
same final verdict results if an exact prefix is saturated before reading any remaining
suffix. With $q$ NFA states the full vector carrier has $(k+1)^q$ states; not every state
must be reachable. Zero thresholds, zero caps and empty endpoint sets are allowed.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4, NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the NFA computation model. Proved here.
