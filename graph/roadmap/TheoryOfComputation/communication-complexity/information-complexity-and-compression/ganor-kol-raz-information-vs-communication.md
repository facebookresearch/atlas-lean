# Ganor–Kol–Raz: exponential separation of information and communication

Ganor, Kol and Raz gave an explicit partial Boolean function whose information complexity is exponentially smaller than its distributional communication complexity.

**Theorem (Ganor–Kol–Raz, 2016).** For every $k$ there is an explicit partial Boolean function $f_k$ and an input distribution $\mu_k$ such that the information complexity of $f_k$ with respect to $\mu_k$ (with constant error) is $O(k)$, while every protocol computing $f_k$ with constant error over $\mu_k$ communicates at least $2^{k}$ bits. Hence protocols cannot in general be compressed to their internal information, and a tight direct-sum theorem for distributional communication complexity fails.

## Expansion

The function is a bursting-noise game on a tree: the players walk down a binary tree of exponential depth whose edge labels are mostly correlated, and the answer depends on a burst of noise at an unknown level. A protocol revealing little information exists because each step reveals only a little, while communication is lower bounded by the relative discrepancy method, a new rectangle-based technique that compares the measure of large rectangles under two related distributions.

Key unstated prerequisites needed before this node is ready for formalization:

- Information complexity with respect to a distribution.
- The relative discrepancy lower bound method for distributional communication.

## Depends on

- [Braverman–Rao theorem: internal information cost equals amortized communication](../query-and-communication-measures/query-communication-and-boolean-frontiers/braverman-rao-information-equals-amortized-communication.md)

## Proof depends on

- [Braverman–Rao theorem: internal information cost equals amortized communication](../query-and-communication-measures/query-communication-and-boolean-frontiers/braverman-rao-information-equals-amortized-communication.md)

## Sources

- A. Ganor, G. Kol and R. Raz, "Exponential separation of information and communication for Boolean functions", Journal of the ACM 63(5) (2016), Article 46, [doi:10.1145/2907939](https://doi.org/10.1145/2907939) (main theorem, stated in the abstract and Section 1).
