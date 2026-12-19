# Safe rational move with decreasing target three

For a positive increasing target $a$, a finite history $h$ in reverse chronological order and
a rational $x$, a safe move appends a number not used earlier and completes neither a strictly
increasing subsequence of length $a$ nor a strictly decreasing subsequence of length three.
Only subsequences ending at $x$ are tested. The two forbidden prefix lengths are $a-1$ and
$2$; subtraction in the first is truncated if the definition is evaluated at $a=0$.

## Sources

- Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026, §§1–2, avoidance rules, specialized here to decreasing triples.
