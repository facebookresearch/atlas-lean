# Simulation of 2-tag systems by three-counter and two-counter machines

Every $2$-tag system over an $m$-letter alphabet is simulated by a $3$-counter machine holding the base-$(m+1)$ queue integer $N = \sum_{j=0}^{r-1} (a_j + 1)(m+1)^j$, the length power $P = (m+1)^r$, and a scratch counter, and hence by a $2$-counter machine via prime-exponent compression.

Let $T$ be a $2$-tag system over a finite alphabet $\Gamma = \{0, 1, \dots, m-1\}$ ($m \ge 2$) with appendant words $\alpha(a) \in \Gamma^*$ for each non-halting $a \in \Gamma$. Set $B := m + 1$, and encode any word $w = a_0 a_1 \cdots a_{r-1} \in \Gamma^*$ using shifted digits $d_j = a_j + 1 \in \{1, \dots, m\}$ (avoiding zero digits so trailing zeros never collide with shorter words) together with its base-$B$ length power:

$$
N(w) := \sum_{j=0}^{r-1} (a_j + 1) B^j, \qquad P(w) := B^{|w|}.
$$

**Theorem.** For every $2$-tag system $T$ over an $m$-letter alphabet ($m \ge 2$):

1. *Direct $3$-counter simulation:* There exists a $3$-counter machine over registers $(R_1, R_2, R_3)$ maintaining the invariant $(R_1, R_2, R_3) = (N(w), P(w), 0)$ that simulates $T$ step-by-step:
   - First test whether $|w| \ge 2$ by comparing $R_2$ against $B^2$ (non-destructively using scratch $R_3$ to restore $R_2$), and read $a_0 = (R_1 \bmod B) - 1$ non-destructively (restoring $R_1$ from $R_3$); if $|w| < 2$ or $a_0 \in H$, halt immediately with $(N(w), P(w), 0)$ intact;
   - Otherwise, divide both $R_1$ and $R_2$ twice by $B$ (using $R_3$ as scratch) to delete the leading pair $a_0 a_1$, updating $(R_1, R_2)$ to $(N(w'), B^{r-2})$ for $w' = a_2 \cdots a_{r-1}$;
   - To append each symbol $b \in \{0, \dots, m-1\}$ of $\alpha(a_0)$ at the right end of $w'$, add $(b + 1) \cdot R_2$ to $R_1$ (by looping through $R_2$, incrementing $R_1$ by $b + 1$ and $R_3$ by $1$, then restoring $R_2$ from $R_3$) and multiply $R_2$ by $B$.
2. *Reduction to $2$ counters:* Composing this $3$-counter machine with Minsky's prime-exponent reduction (storing $2^{N(w)} 3^{P(w)} 5^0$ in counter $1$ and using counter $2$ as scratch) yields a $2$-counter machine simulating $T$.

**Proof.** Because every digit $a_j + 1$ lies in $\{1, \dots, m\} = \{1, \dots, B - 1\}$, $N(w) = 0 \iff w = \varepsilon$ and $P(w) = B^{|w|}$ tracks the exact place value of the next appended right-hand symbol. Deleting the two least-significant base-$B$ digits divides both $N$ and $P$ by $B^2$, and appending a symbol $b$ adds $(b+1) B^{|w'|}$ to $N$ while multiplying $P$ by $B$; every step uses only elementary $3$-counter constant-factor multiply, constant-divisor Euclidean division, and register-copy loops with $R_3$ as scratch. Applying Minsky's $k$-counter to $2$-counter prime-exponent simulation gives part (2).

## Depends on

- [Cocke–Minsky 2-tag universality and deletion-number optimality](cocke-minsky-two-tag-simulation.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](minsky-k-counter-to-two-counter-prime-encoding.md)

## Proof depends on

- [Cocke–Minsky 2-tag universality and deletion-number optimality](cocke-minsky-two-tag-simulation.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- J. Cocke and M. Minsky, "Universality of tag systems with $P = 2$", *Journal of the ACM* 11(1):15–20, 1964, [doi:10.1145/321203.321206](https://doi.org/10.1145/321203.321206) (Section 1: $2$-tag system definition).
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: prime-exponent compression from $k$-counter machines to $2$-counter machines).
- I. Korec, "Small universal register machines", *Theoretical Computer Science* 168(2):267–301, 1996, [doi:10.1016/S0304-3975(96)00080-1](https://doi.org/10.1016/S0304-3975(96)00080-1) (Section 2: arithmetic queue/base-representation encodings on register machines).
