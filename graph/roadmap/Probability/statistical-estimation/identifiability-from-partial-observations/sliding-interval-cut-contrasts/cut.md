# Cut score of a symmetric loopless weight table

Sum the incident weights
of the selected sites and subtract their full internal ordered weight. Each crossing edge
is counted at its selected endpoint; edges with both endpoints selected cancel.
For any real weight table this equals the outgoing cut capacity
`MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity`; see `cut_eq_cutCapacity`.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut weight and random cuts, pp. 31–32. Vadhan counts crossing edges of a cut. The real-weight form here supports interval probes and differences of layouts.
