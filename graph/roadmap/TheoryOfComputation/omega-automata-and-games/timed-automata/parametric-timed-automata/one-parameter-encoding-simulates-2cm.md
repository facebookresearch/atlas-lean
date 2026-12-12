# The one-parameter encoding simulates a two-counter machine for small parameter values

Let $M$ be a deterministic two-counter machine and $\mathcal{A}(M)$ its [one-parameter encoding](one-parameter-pta-encoding-of-2cm.md), and let $v$ be a parameter valuation with $v(a) = a$.

1. If $a = 0$, no run of $v(\mathcal{A}(M))$ passes the initial gadget.
2. If $a > 0$, the runs of $v(\mathcal{A}(M))$ visit the locations of machine states in the order of the computation of $M$: whenever a run enters the location of a state $q$ with $x = 0$, then $y = 1 - a c_1$ and $z = 1 - a c_2$, where $c_1, c_2$ are the counter values of $M$ when it is in that state. A run can complete the increment of $C_k$ from the value $c_k$ only if $a (c_k + 1) \le 1$.
3. If the counter values of $M$ are unbounded, then for every $a > 0$ every run of $v(\mathcal{A}(M))$ blocks in an increment gadget, so every maximal run is finite.
4. If the counter values of $M$ are bounded by $c$, then for every $a$ with $0 < a \cdot \max(c, 1) < 1$, $v(\mathcal{A}(M))$ simulates $M$ correctly: it has a unique maximal run, which follows the whole computation of $M$, reaching $q_{\mathrm{halt}}$ if $M$ reaches $q_{\mathrm{halt}}$ and infinite otherwise.

## Depends on

- [One-parameter PTA encoding of a two-counter machine](one-parameter-pta-encoding-of-2cm.md)

## Proof depends on

None.

## Proof sketch

In the initial gadget the edge to $\ell_1$ needs $x = a > 0$, and the edge to $q_0$ is then taken at $x = 1$, which leaves $y = z = 1$, the encoding of counter values $0$. In the increment gadget of $C_1$ every edge is guarded by an equality, so there are two paths, one through $l_i^2$ and one through $l_i'^2$. Starting from $x = 0$, $y = 1 - a c_1$ and $z = 1 - a c_2$, the first path is possible when $a(c_1 + 1) \ge a c_2$ and the second when $a(c_1 + 1) \le a c_2$; both reach $q_j$ only if $a(c_1 + 1) \le 1$ (respectively $a c_2 \le 1$), with $x = 0$, $y = 1 - a(c_1 + 1)$ and $z = 1 - a c_2$. Decrement is alike, and the zero test takes the edge to $q_l$ exactly when $y = 1$, that is, $c_1 = 0$. With unbounded counters, some increment eventually has $a(c_k + 1) > 1$ and blocks; with counters bounded by $c$ and $a$ small enough, no increment blocks.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); numbering of the version read, arXiv:2004.09171v4: the proof of Theorem 4.1 (the analysis of the gadgets of Figure 2 and the case distinction on $a = 0$, unbounded counters, and bounded counters with $c = 0$ and $0 < a \le 1$ or $c > 0$ and $ca < 1$, respectively $a < 1$ if $c = 0$ and $a \le \frac1c$ otherwise), reused in the proof of Theorem 5.7.
