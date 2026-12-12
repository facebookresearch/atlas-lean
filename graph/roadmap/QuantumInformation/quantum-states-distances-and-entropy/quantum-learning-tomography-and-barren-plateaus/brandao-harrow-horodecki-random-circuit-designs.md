# Brandão–Harrow–Horodecki: local random quantum circuits are approximate polynomial designs

Brandão, Harrow and Horodecki proved that one-dimensional random circuits of Haar-random nearest-neighbour two-qudit gates form $\varepsilon$-approximate unitary $t$-designs, in a strong multiplicative sense, after a number of gates bounded by an explicit polynomial in $n$ and $t$ times $nt\ln q + \ln(1/\varepsilon)$.

**Theorem (Brandão–Harrow–Horodecki, 2016).** Let $n \ge 2$ qudits of dimension $q \ge 2$ sit on a line, $N = q^n$, and for a distribution $\nu$ on $U(N)$ let $\Delta_{\nu,t}(X) = \mathbb{E}_{U \sim \nu}[U^{\otimes t} X (U^\dagger)^{\otimes t}]$ be its $t$-th moment channel. Call $\nu$ an $\varepsilon$-approximate unitary $t$-design if, in the completely positive order ($\Phi \preceq \Psi$ meaning $\Psi - \Phi$ is completely positive),

$$
(1 - \varepsilon)\,\Delta_{\mu_{\mathrm{Haar}},t} \preceq \Delta_{\nu,t} \preceq (1 + \varepsilon)\,\Delta_{\mu_{\mathrm{Haar}},t};
$$

this implies $\|\Delta_{\nu,t} - \Delta_{\mu_{\mathrm{Haar}},t}\|_\diamond \le 2\varepsilon$. In the local random circuit, each step picks $i \in \{1, \dots, n-1\}$ uniformly and applies a Haar-random $U \in U(q^2)$ to qudits $i, i+1$. In the parallel local random circuit ($n$ even), each step applies, with probability $1/2$ each, either $U_{1,2} \otimes U_{3,4} \otimes \cdots \otimes U_{n-1,n}$ or $U_{2,3} \otimes \cdots \otimes U_{n-2,n-1}$, with independent Haar-random two-qudit unitaries. Then for all integers $t \ge 1$ and all $\varepsilon \in (0, 1)$, with natural logarithms:

(a) local random circuits with at least $42500\, n \lceil \log_q(4t) \rceil^2 q^2\, t^{5 + 3.1/\ln q} \,(2nt\ln q + \ln(1/\varepsilon))$ gates are $\varepsilon$-approximate unitary $t$-designs;

(b) parallel local random circuits with at least $C \lceil \log_q(4t) \rceil^2 q^2\, t^{5 + 3.1/\ln q} \,(2nt\ln q + \ln(1/\varepsilon))$ steps are $\varepsilon$-approximate unitary $t$-designs, for an absolute constant $C$ given explicitly in the source, with no leading factor $n$.

## Expansion

For a distribution $\nu$, let $g(\nu, t) = \|\mathbb{E}_\nu[U^{\otimes t,t}] - \mathbb{E}_{\mathrm{Haar}}[U^{\otimes t,t}]\|_\infty$, where $U^{\otimes t,t} = U^{\otimes t} \otimes \bar U^{\otimes t}$; it is submultiplicative under convolution, and $G(\nu, t) \le N^{2t} g(\nu, t)$ converts it into the multiplicative design error $G$. The main step bounds $g(\nu_{\mathrm{LR}}, t) \le 1 - (42500\, n \lceil \log_q(4t) \rceil^2 q^2 t^{5 + 3.1/\ln q})^{-1}$; then $k$ steps give $G \le e^{2nt \ln q} g^k \le \varepsilon$ for the stated $k$. Here $\mathbb{E}[U^{\otimes t,t}]$ for one step equals $I - H_{n,t}/(n-1)$, where $H_{n,t} = \sum_i (I - P_{i,i+1})$ is a frustration-free sum of projectors $P_{i,i+1}$ onto the invariant subspace of $U(q^2)$ acting on the replicated qudits; the gap of the normalized one-step operator is $\Delta(H_{n,t})/(n-1)$, distinct from the gap $\Delta(H_{n,t})$ of the unnormalized sum. Nachtergaele's martingale method reduces $\Delta(H_{n,t})$ to the gap on $\lceil 2.5 \log_q(4t) \rceil$ sites (for $n$ at least that length), and a path-coupling bound on the convergence of the random walk on $U(q^m)$ in Wasserstein distance bounds that small-system gap. The parallel model is handled with the detectability lemma. Replacing $\log$ by $\ln$ in the exponent only lengthens the circuits, and longer circuits remain designs because $G$ decreases with the number of steps.

Key unstated prerequisites needed before this node is ready for formalization:

- Unitary $t$-designs, moment operators, and the comparison between the completely positive order and the diamond norm.
- Spectral gaps of frustration-free chains (Nachtergaele's martingale method) and the detectability lemma.
- Path coupling for random walks on the unitary group and its relation to spectral gaps.

## Depends on

- [Unitary t-designs](unitary-t-designs-and-weingarten-integration.md)
- [Frame potential characterization of unitary t-designs](frame-potential-characterization-of-unitary-t-designs.md)

## Proof depends on

- [Unitary t-designs](unitary-t-designs-and-weingarten-integration.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Detectability lemma for frustration-free local Hamiltonians](../lieb-robinson-bounds-and-area-laws/detectability-lemma-for-frustration-free-hamiltonians.md)

## Sources

- F. G. S. L. Brandão, A. W. Harrow and M. Horodecki, “Local Random Quantum Circuits are Approximate Polynomial-Designs”, *Communications in Mathematical Physics* 346(2) (2016), 397–434, [doi:10.1007/s00220-016-2706-8](https://doi.org/10.1007/s00220-016-2706-8) (Definition 2 for approximate designs, Lemma 3 for the diamond-norm comparison, Lemma 4, Theorem 5 for the gap bounds and Corollary 6 for the circuit lengths; Lemma 18 for the gap reduction; numbering of the arXiv version [arXiv:1208.0692](https://arxiv.org/abs/1208.0692)).
