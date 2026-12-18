# Gavinsky–Kempe–Kerenidis–Raz–de Wolf: exponential one-way separation for a Boolean function

Gavinsky, Kempe, Kerenidis, Raz and de Wolf showed that the Boolean Hidden Matching partial function, defined with a partial matching of linear size, has one-way quantum communication complexity $O(\log n)$ but one-way randomized classical communication complexity $\Omega(\sqrt{n})$.

**Theorem (Gavinsky–Kempe–Kerenidis–Raz–de Wolf, 2008).** Fix $\alpha \in (0, 1/4]$, and let $n$ be such that $\alpha n$ is an integer. In the problem $\mathrm{BHM}_{\alpha, n}$, Alice holds $x \in \{0,1\}^n$ and Bob holds a partial matching $M$ on $[n]$ with exactly $\alpha n$ edges, viewed as an $\alpha n \times n$ edge–vertex incidence matrix over $\mathbb{F}_2$, together with $w \in \{0,1\}^{\alpha n}$. The promise is that $Mx \oplus w$ is either the all-zero vector or the all-one vector, and Bob must output which. There is a one-way quantum protocol, a single message from Alice to Bob, with $O((\log n)/\alpha)$ qubits and error at most $1/3$ on every promise input. Every one-way public-coin randomized classical protocol with error at most $1/3$ on every promise input requires $\Omega(\sqrt{n})$ bits, with the implied constant depending only on $\alpha$. The restriction to partial matchings matters: for a perfect matching and $n \equiv 2 \pmod 4$, the single bit $\bigoplus_i x_i$ already solves the problem.

## Expansion

One copy of Alice's state $\frac{1}{\sqrt n}\sum_i (-1)^{x_i}|i\rangle$ is measured by Bob in the basis $\{(|i\rangle \pm |j\rangle)/\sqrt{2} : \{i,j\} \in M\} \cup \{|k\rangle : k \text{ unmatched}\}$. With probability $2\alpha$ the outcome lands on an edge $\{i, j\}$ of $M$ and then reveals $x_i \oplus x_j$ exactly, which Bob compares with the corresponding bit of $w$. The other outcomes give no information. Sending $O(1/\alpha)$ copies, $O((\log n)/\alpha)$ qubits in total, makes Bob land on some edge with probability at least $2/3$. The classical lower bound uses Fourier analysis on the hypercube via Yao's principle. For a set $A \subseteq \{0,1\}^n$ of density $2^{-c}$ with $c = o(\sqrt{n})$, the distribution of $Mx$ for $x$ uniform in $A$ and $M$ a uniformly random $\alpha n$-edge matching is close to uniform. This follows from the level-$k$ inequality bounding the low-level Fourier weight of the indicator of $A$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Hidden Matching measurement for a partial matching and its outcome distribution.
- Fourier analysis on $\{0,1\}^n$ and the level-$k$ inequality bounding the Fourier weight of indicator functions of small sets.
- One-way communication lower bounds via Yao's principle and the hard input distribution of the source.

## Depends on

- [Bar-Yossef–Jayram–Kerenidis: exponential one-way quantum–classical separation via Hidden Matching](bar-yossef-jayram-kerenidis-hidden-matching.md)

## Proof depends on

- [Bar-Yossef–Jayram–Kerenidis: exponential one-way quantum–classical separation via Hidden Matching](bar-yossef-jayram-kerenidis-hidden-matching.md)
- [Holevo's theorem](../holevo-s-theorem.md)

## Sources

- D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz and R. de Wolf, “Exponential Separation for One-Way Quantum Communication Complexity, with Applications to Cryptography”, *SIAM Journal on Computing* 38(5) (2008), 1695–1708, [doi:10.1137/070706550](https://doi.org/10.1137/070706550) (definition of the Boolean Hidden Matching problem with an $\alpha n$-edge matching, $\alpha \le 1/4$, the quantum protocol and the classical one-way lower bound, stated in the introduction).
