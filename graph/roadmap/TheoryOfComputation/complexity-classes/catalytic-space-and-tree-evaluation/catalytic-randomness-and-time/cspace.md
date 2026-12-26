# Deterministic catalytic space (CSPACE)

Let $s,c : \mathbb{N}\to\mathbb{N}$. A decision problem $L$ on bitstrings belongs to $\mathsf{CSPACE}[s,c]$ if there is a deterministic binary multi-tape Turing machine with finitely many states and a fixed number of work tapes (possibly zero) satisfying the following conditions.

For every input $x$ of length $n$, including the empty input, and every $\tau\in\{0,1\}^{c(n)}$, the machine starts with its read-only input head at the start of $x$, empty write-only output, blank work tapes and $\tau$ on the catalytic tape. The work and catalytic heads start at cell $0$.

- In every prefix of the run, the number of distinct cells visited on the work tapes, counted separately on each tape and summed, is at most $s(n)$.
- Throughout the run, the catalytic tape holds bits in cells $0\le i<c(n)$ and blanks elsewhere. Its head stays between $-1$ and $c(n)$ inclusive. If $c(n)=0$, there are no bit cells.
- The machine halts with the single bit $L(x)$ as output and restores the entire initial catalytic content $\tau$.
