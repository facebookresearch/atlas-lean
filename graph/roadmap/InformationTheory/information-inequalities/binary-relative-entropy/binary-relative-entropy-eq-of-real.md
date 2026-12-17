# Binary Relative Entropy eq of Real

Where the binary relative entropy is finite, that is, when $p = 0 \to q = 0$ and
$p = 1 \to q = 1$, it is the two-term formula in nats: `ENNReal.ofReal` of
$q \log(q/p) + (1 - q) \log((1 - q)/(1 - p))$. The `ofReal` applies to the whole sum, not its
summands, which can be negative. A term with a zero numerator is $0$: the first term when $q = 0$
and the second when $q = 1$, including at the matching endpoints.
