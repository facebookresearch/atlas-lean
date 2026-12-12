# Hastings–Haah: magic-state distillation with sublogarithmic overhead

Hastings and Haah built quantum codes from punctured Reed–Muller codes that implement the $T$ gate transversally and have distillation exponent $\gamma = \log(n/k)/\log d$ arbitrarily close to $0.6779\ldots$, so recursive distillation of $T$ magic states costs $O(\log^{\gamma}(1/\varepsilon))$ noisy inputs per output, with $\gamma < 1$.

**Theorem (Hastings–Haah, 2018).** For integers $0 \le w < m$ let $\binom{m}{> w} = \sum_{i = w+1}^{m} \binom{m}{i}$ and $\binom{m}{\le w} = \sum_{i=0}^{w}\binom{m}{i}$. Let $SRM(r, m, w)$ be the shortened Reed–Muller code: the vectors $(f(v))_{v \in \mathbb{F}_2^m,\, |v| > w}$ of values of polynomials $f$ of degree at most $r$ in $m$ binary variables that vanish at every $v$ of Hamming weight $|v| \le w$.

1. (Codes.) If $0 \le 2w < 2r < m$, the CSS code whose $X$-stabilizers are $SRM(r, m, w)$ and whose $Z$-stabilizers are $SRM(m - r - 1, m, w)$ is an $[[n, k, d]]$ code with $n = \binom{m}{> w}$, $k = \binom{m}{\le w}$ and $d = \binom{r+1}{> w}$. If moreover $m > \nu r$ for a positive integer $\nu$, there is a choice of logical operators for which the transversal gate $\bigotimes_{j=1}^{n} \operatorname{diag}(1, e^{2\pi i/2^\nu})$ acts on the code as $\bigotimes_{\text{logical qubits}} \operatorname{diag}(1, e^{-2\pi i/2^\nu})$; for $\nu = 3$ this is transversal logical $T^{\dagger}$ on every logical qubit.
2. (Exponent.) Let $\gamma_0 = 0.6779\ldots$ be the minimum over $p \in (1/6, 1/3)$ of $3(1 - H(p))/H(3p)$, with $H$ the binary entropy. For every $\gamma > \gamma_0$ some code of part 1 with $m > 3r$ has $\log(n/k)/\log d < \gamma$; the smallest member of the family with $m = 3r + 1$ and exponent below $1$ has $r = 19$ and $w = 14$.
3. (Distillation.) Work with perfect Clifford unitaries, Pauli measurements, preparation of $|0\rangle$ and classical control, and with noisy inputs that are independent copies of $\rho_p = (1 - p)|A\rangle\langle A| + p\, Z|A\rangle\langle A|Z$, where $|A\rangle = (|0\rangle + e^{i\pi/4}|1\rangle)/\sqrt2$ is the $T$ magic state (any one-qubit state can be brought to this form by twirling with a Clifford operation that fixes $|A\rangle$). For a code of part 1 with $\nu = 3$, one round consumes $n$ inputs, applies the transversal gate by state injection to the encoded $|+\rangle^{\otimes k}$, measures the stabilizers and accepts only on a trivial syndrome. It accepts with probability at least $1 - np$, and if $np \le 1/2$, then conditional on acceptance the $k$ outputs fail to be $|A\rangle^{\otimes k}$ after the fixed Clifford correction with probability at most $4(np)^d$. Iterating such rounds as on the linked page on iterated distillation, with each round's inputs taken from different earlier rounds, gives, for every input error $p$ below a threshold depending on the code, an expected number of noisy inputs per output of error at most $\varepsilon$ that is $O(\log^{\gamma}(1/\varepsilon))$ as $\varepsilon \to 0$, where $\gamma = \log(n/k)/\log d$.

## Expansion

The code parameters follow from Reed–Muller facts: $RM(r, m)^\perp = RM(m - r - 1, m)$, and the punctured code $PRM(r, m, w)$ has minimum distance $\binom{m - r}{> w}$ (the source's Lemma 1, proved by induction on $m$ through $f = g + x_m h$), so that $SRM(m - r - 1, m, w) = PRM(r, m, w)^\perp$ and the distances of the logical operators follow. Transversality uses Ward's divisibility theorem: if $m > \nu r$, every codeword of $RM(r, m)$ has weight divisible by $2^\nu$, and any $\ell \ge 2$ distinct rows of a generator matrix have overlap divisible by $2^{\nu - \ell + 1}$. Bringing the $k$ punctured coordinates to the front and row-reducing a generator matrix of $RM(r, m)$ gives the logical basis. The exponent estimate uses $m = 3r + 1$, $w = 3rp$ and Stirling's approximation as $r \to \infty$. For one round, an undetected logical error needs a $Z$-error pattern of weight at least $d$ among the $n$ injected states; its probability is at most $\sum_{j \ge d} \binom{n}{j} p^j \le (np)^d/(1 - np)$, while acceptance has probability at least $(1 - p)^n \ge 1 - np$.

Key unstated prerequisites needed before this node is ready for formalization:

- Reed–Muller codes, their duality, puncturing and shortening, and the minimum distance of punctured codes.
- Ward's divisibility theorem for Reed–Muller codewords and overlaps of rows.
- CSS codes with transversal diagonal gates, state injection of $T$, and twirling of noisy magic states.
- The one-round error and acceptance estimates and the recursive overhead analysis.

## Depends on

- [Magic-state distillation](../fault-tolerant-gates/magic-state-distillation.md)
- [The $T$ gate is in the third level of the Clifford hierarchy](../clifford-group/t-gate-is-in-the-third-level-of-the-clifford-hierarchy.md)
- [Iterated magic-state distillation overhead and polylogarithmic scaling exponent](iterated-magic-state-distillation-overhead-and-scaling-exponent.md)

## Proof depends on

- [Magic-state distillation](../fault-tolerant-gates/magic-state-distillation.md)
- [Iterated magic-state distillation overhead and polylogarithmic scaling exponent](iterated-magic-state-distillation-overhead-and-scaling-exponent.md)
- [Triorthogonal matrices and Bravyi–Haah magic-state distillation codes](triorthogonal-matrices-and-bravyi-haah-distillation-codes.md)

## Sources

- M. B. Hastings and J. Haah, “Distillation with Sublogarithmic Overhead”, *Physical Review Letters* 120(5) (2018), 050504, [doi:10.1103/physrevlett.120.050504](https://doi.org/10.1103/physrevlett.120.050504) (Section II: Theorem 1, Lemma 1 and Corollary 1; numbering of the author version [arXiv:1709.03543](https://arxiv.org/abs/1709.03543)).
- S. Bravyi and J. Haah, “Magic-state distillation with low overhead”, *Physical Review A* 86(5) (2012), 052329, [doi:10.1103/PhysRevA.86.052329](https://doi.org/10.1103/PhysRevA.86.052329) (Sections V and VI: distillation by transversal $T$ with postselection, and the recursive overhead $O(\log^{\gamma}(1/\varepsilon))$).
