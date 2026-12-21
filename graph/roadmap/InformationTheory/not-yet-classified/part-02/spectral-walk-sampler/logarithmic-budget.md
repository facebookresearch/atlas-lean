# Bit budget at the logarithmic walk scale

Fix $0<ρ<1$, $0<ε,δ≤1$, an initial vertex length $m$ and a per-step label width $r$. Choose
$k=⌈\ln(2/ε)/(-\ln ρ)⌉$. Supply a simple graph on the $m$-bit vertices with degree $2^b$,
$b≤rk$, contraction at most $ρ^k$, and decidable adjacency. There is a sampler for all tests into
$[0,1]$ using $n$ samples and exactly $m+(n-1)b$ fair bits, with two-sided failure at most $δ$.
Here $n$ uses the same ceiling formula for an absolute $C>0$, and the bit count is at most
$m+[4\ln(2/δ)/(Cε^2)]r[1+\ln(2/ε)/(-\ln ρ)]$. Neighbor numberings need not be supplied.
This is conditional on the graph at the selected scale; it does not assert that ordinary
powers of a given loopless simple graph are simple, or that a suitable graph exists for all $m$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.23 and preceding discussion, pp. 100–101: Vadhan uses graph powers for asymptotic bit bounds. The explicit rounded budget below is proved here for a supplied simple graph with the corresponding degree and contraction.
