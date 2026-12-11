# Contraction of composed random permutations acting on tuples

Let $T, \alpha$ be finite sets with $|T| \le |\alpha|$. A distribution $\rho$ on permutations of $\alpha$ induces a Markov kernel on injections $T \hookrightarrow \alpha$ by $e \mapsto \pi \circ e$ with $\pi \sim \rho$. If, for every starting injection $e$, the law of $\pi \circ e$ with $\pi \sim \rho$ is within total variation distance $\delta$ of the uniform law on injections, the largest difference between the probabilities the two laws give an event, then for every $t \ge 1$, the composition $\pi = \pi_t \circ \dots \circ \pi_1$ of independent $\pi_1, \dots, \pi_t \sim \rho$ and every $e$,

$$
d_{\mathrm{TV}}\big(\mathrm{law}(\pi \circ e),\ \mathrm{Unif}(T \hookrightarrow \alpha)\big) \le \frac12\,(2\delta)^{t}.
$$

## Remarks

Kaplan, Naor and Reingold (Definitions 3.1, 3.3 and 3.6 and Theorem 3.8) state the bound for a family $F$ of permutations of $\{0,1\}^n$, with $N = 2^n$ (Section 2), repetitions allowed, sampled uniformly: if for every $k$-tuple of distinct $n$-bit strings the image tuple is within variation distance $\delta$, $\frac12\sum_\omega|D_1(\omega)-D_2(\omega)|$, of the uniform distribution on such tuples, then the $\ell$-th power $F^\ell = \{f_1 \circ \dots \circ f_\ell\}$ is within $\frac12(2\delta)^\ell$. Arbitman, Naor and Segev quote it as Theorem 5.6, for permutations of any universe (their Section 2). A $k$-tuple of distinct elements is an injection of a $k$-element set, and on a finite set the variation distance is the total variation distance above.

## Proof sketch

Write the one-step kernel as $\mathrm{Unif} + E$ where every row of $E$ has $\ell_1$ norm at most $2\delta$ and sums to zero. The uniform distribution on injections is stationary for the kernel of every distribution on permutations, so cross terms involving $\mathrm{Unif}$ collapse, and the $t$-step kernel is $\mathrm{Unif} + E^t$, whose rows have $\ell_1$ norm at most $(2\delta)^t$; halving gives the total variation distance.

The following extension is derived here and is not stated in the cited sources: the same bound holds when the $\pi_i$ are independent with possibly different distributions $\rho_1, \dots, \rho_t$, each satisfying the hypothesis, since the argument only multiplies the error kernels $E_t \cdots E_1$.

## Sources

- Y. Arbitman, M. Naor and G. Segev, "Backyard Cuckoo Hashing: Constant Worst-Case Operations with a Succinct Representation", Proceedings of the 51st Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2010; full version arXiv:0912.5424v3, Section 5.3, Theorem 5.6.
- E. Kaplan, M. Naor and O. Reingold, "Derandomized constructions of k-wise (almost) independent permutations", Algorithmica 55(1):113-133, 2009; ECCC TR06-002, Definitions 3.1, 3.3 and 3.6 and Theorem 3.8.
