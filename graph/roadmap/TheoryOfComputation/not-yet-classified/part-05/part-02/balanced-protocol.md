# Logarithmic-depth protocol rebalancing

A deterministic binary protocol with $L$ leaves
can be replaced by one with the same Boolean output on every input pair and depth at most
$2\log_{3 / 2} L$. The conclusion concerns output preservation, not preservation of transcripts.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). S. Lovett, [*Communication is bounded by root of rank*](https://arxiv.org/abs/1306.1877v2), October 2013, §4.1, p. 7, invokes balancing to obtain communication logarithmic in the number of leaves. The explicit depth constant, logarithm base and output-preserving construction are proved here.
