# Bar-Yossef–Jayram–Kerenidis: exponential one-way quantum–classical separation via Hidden Matching

Bar-Yossef, Jayram and Kerenidis gave the Hidden Matching relation, which has a one-way quantum protocol with logarithmically many qubits but requires order $\sqrt{n}$ bits of one-way randomized classical communication.

**Theorem (Bar-Yossef–Jayram–Kerenidis, 2008).** For even $n$, in the Hidden Matching problem $\mathrm{HM}_n$ Alice holds $x \in \{0,1\}^n$, Bob holds a perfect matching $M$ on $[n]$, and Bob must output a triple $(i, j, b)$ with $\{i, j\} \in M$ and $b = x_i \oplus x_j$. There is a one-way quantum protocol (a single message from Alice to Bob) of $O(\log n)$ qubits solving $\mathrm{HM}_n$ with error $0$, while every one-way public-coin randomized classical protocol solving $\mathrm{HM}_n$ with error at most $1/3$ requires $\Omega(\sqrt{n})$ bits of communication.

## Expansion

Alice sends $\frac{1}{\sqrt n}\sum_i (-1)^{x_i}|i\rangle$; Bob measures in the basis $\{(|i\rangle \pm |j\rangle)/\sqrt{2} : \{i,j\} \in M\}$, which reveals a random edge of $M$ and the parity $x_i \oplus x_j$ exactly. The classical lower bound is proved by a birthday-paradox argument for deterministic protocols on a hard distribution with Yao's principle: a message of $o(\sqrt{n})$ bits determines too few pairs' parities, which is made rigorous through Fourier analysis of the message sets.

Key unstated prerequisites needed before this node is ready for formalization:

- One-way quantum and randomized communication models and Yao's minimax principle.
- Measurement in a matching-defined basis and its outcome distribution.
- Fourier-analytic bounds on the information a short message reveals about parities of pairs.

## Depends on

- [Holevo's theorem](../holevo-s-theorem.md)

## Proof depends on

- [Holevo's theorem](../holevo-s-theorem.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram and I. Kerenidis, “Exponential Separation of Quantum and Classical One-Way Communication Complexity”, *SIAM Journal on Computing* 38(1) (2008), 366–384, [doi:10.1137/060651835](https://doi.org/10.1137/060651835) (main theorem, stated in Section 1).
