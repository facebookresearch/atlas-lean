# Independent erasures turn the entropy rate of a symmetric binary chain into a gap sum

Start a binary chain with a fair bit, change its state with probability $t\in[0,1]$, and
independently erase each observation with probability $0\le d<1$. The word alphabet encodes
erasure, zero and one in that order. The output entropy per position converges in nats to
$h(d)+(1-d)^2\sum_{j\ge0}d^j h((1-(1-2t)^{j+1})/2)$, where $h$ is binary entropy. The
series converges, including for deterministic hidden transitions.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.32, p. 181, asks for the entropy rate of a symmetric hidden Markov chain under binary erasure and permits a series answer. The output-word proof, using the probability of erasure as the parameter and a fair initial law, is given here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
