# Weingarten–Steinberg–Shamai capacity region of the MIMO broadcast channel

The capacity region of the Gaussian multiple-input multiple-output broadcast channel with private messages, under a covariance or a total-power constraint, equals the dirty-paper coding region.

**Theorem (Weingarten–Steinberg–Shamai, 2006).** Consider the memoryless real Gaussian broadcast channel $Y_k = H_k X + Z_k$, $k = 1, \ldots, K$ ($K \ge 1$), with input $X \in \mathbb{R}^t$, fixed matrices $H_k \in \mathbb{R}^{r_k \times t}$, and noise vectors $Z_k \sim \mathcal{N}(0, I_{r_k})$ that are i.i.d. over channel uses and independent of the input; each receiver $k$ wants an independent private message. Under the *covariance constraint* $S \succeq 0$, every codeword $(x_1, \ldots, x_n)$ satisfies $\frac1n \sum_{i=1}^n x_i x_i^{\top} \preceq S$. Rates are in bits per channel use.

For a permutation $\pi$ of $\{1, \ldots, K\}$, encode the messages in the order $\pi(1), \pi(2), \ldots, \pi(K)$: the signal of user $\pi(k)$ is dirty-paper coded against the already-encoded signals of users $\pi(1), \ldots, \pi(k-1)$, which act as interference known at the transmitter, while the signals of the later users $\pi(k+1), \ldots, \pi(K)$ are treated as noise. For positive semidefinite $B_1, \ldots, B_K$ with $\sum_k B_k \preceq S$ this gives the rates

$$
R_{\pi(k)} = \frac12 \log_2 \frac{\det\bigl(I + H_{\pi(k)} (\sum_{j \ge k} B_{\pi(j)}) H_{\pi(k)}^{\top}\bigr)}{\det\bigl(I + H_{\pi(k)} (\sum_{j > k} B_{\pi(j)}) H_{\pi(k)}^{\top}\bigr)}, \qquad k = 1, \ldots, K .
$$

Let $\mathcal{R}_{\mathrm{DPC}}(S)$ be the set of nonnegative rate vectors dominated componentwise by a point of the closed convex hull of all these rate vectors (over all $\pi$ and all such $B_k$). Then the capacity region under the covariance constraint $S$ is $\mathcal{R}_{\mathrm{DPC}}(S)$. Under the *total power constraint* $\frac1n \sum_{i} \lVert x_i \rVert^2 \le P$ with $P \ge 0$, the capacity region is the closure of $\bigcup \{\mathcal{R}_{\mathrm{DPC}}(S) : S \succeq 0,\ \operatorname{tr} S \le P\}$.

## Expansion

Achievability is successive dirty-paper coding in the order $\pi$: by the vector form of Costa's theorem, each user's rate is that of a channel in which the earlier-encoded users' signals are absent and the later users' signals are Gaussian noise, which gives the displayed ratio of determinants; time sharing and rate reduction give the downward-closed convex hull. The converse for a covariance constraint introduces, for each boundary point, an enhanced channel that is degraded and has the same dirty-paper region at that point; for degraded vector Gaussian broadcast channels the capacity region is proved via an extremal entropy-power-type inequality, and enhancement can only enlarge the capacity region. For the total-power converse (Weingarten, Steinberg and Shamai, 2006, Section II-A, Proposition 2.1), every sequence of block-length-$n$ codes meeting the per-codeword total-power constraint $\frac1n \sum_{i=1}^n \|x_i\|^2 \le P$ a fortiori has an expected input covariance $S_n = \frac1n \sum_{i=1}^n \mathbb{E}[X_i X_i^\top] \succeq 0$ satisfying $\operatorname{tr}(S_n) \le P$; because the covariance converse holds under the average/expected covariance constraint $S_n$ directly, the rate tuple approaches $\mathcal{R}_{\mathrm{DPC}}(S_n)$, and passing to a convergent subsequence $S_{n_j} \to S^*$ in the compact set $\{S \succeq 0 : \operatorname{tr}(S) \le P\}$ places every achievable rate tuple in the closure of $\bigcup \{\mathcal{R}_{\mathrm{DPC}}(S) : S \succeq 0,\ \operatorname{tr} S \le P\}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Vector dirty-paper coding (Costa's theorem for Gaussian vectors) and the successive encoding order.
- Degraded and enhanced vector Gaussian broadcast channels.
- Extremal inequalities for vector Gaussian differential entropy.
- Convex hulls, downward closures and the reduction from a total-power to a covariance constraint.

## Depends on

- [Capacity of the Gaussian MIMO channel by water-filling](capacity-of-the-gaussian-mimo-channel-by-water-filling.md)
- [Costa writing on dirty paper](costa-writing-on-dirty-paper.md)

## Proof depends on

- [Capacity of the Gaussian MIMO channel by water-filling](capacity-of-the-gaussian-mimo-channel-by-water-filling.md)
- [Costa writing on dirty paper](costa-writing-on-dirty-paper.md)
- [Bergmans–Gallager degraded broadcast channel capacity](../shannon-s-channel-coding-theorem/broadcast-wiretap-and-state-channels/degraded-broadcast-channel-capacity.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)
- [Shannon–Stam entropy power inequality](../../entropy-and-mutual-information/differential-entropy-and-entropy-power/shannon-stam-entropy-power-inequality.md)

## Sources

- H. Weingarten, Y. Steinberg and S. Shamai (Shitz), "The capacity region of the Gaussian multiple-input multiple-output broadcast channel", *IEEE Transactions on Information Theory* 52(9) (2006), 3936–3964, [doi:10.1109/TIT.2006.880064](https://doi.org/10.1109/TIT.2006.880064) (the dirty-paper region of Section II and the capacity theorems for the covariance and total-power constraints).
