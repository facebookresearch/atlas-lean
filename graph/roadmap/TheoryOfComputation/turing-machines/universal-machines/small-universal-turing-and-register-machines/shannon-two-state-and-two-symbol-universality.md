# Shannon's state-symbol tradeoff for universal Turing machines

Every deterministic single-tape Turing machine with $m$ states and $n$ symbols is simulated by a $2$-state machine with at most $4 m n + n$ symbols and by a $2$-symbol machine with at most $3 m 2^{\lceil \log_2 n \rceil} + m(2 \lceil \log_2 n \rceil - 7) < 8 m n$ states.

Let $M \in \mathrm{TM}(m, n)$ be any deterministic single-tape Turing machine with $m \ge 2$ internal states and $n \ge 2$ tape symbols, and let $\ell := \lceil \log_2 n \rceil$.

**Theorem (Shannon).**

1. *State reduction to $2$ states:* There exists an equivalent deterministic single-tape Turing machine $M' \in \mathrm{TM}(2, n')$ with $2$ internal states and $n' \le 4 m n + n$ tape symbols that simulates $M$ step-by-step.
2. *Symbol reduction to $2$ symbols:* There exists an equivalent deterministic single-tape Turing machine $M'' \in \mathrm{TM}(m'', 2)$ with $2$ tape symbols $\{0, 1\}$ and

$$
m'' \le 3 m \cdot 2^\ell + m(2 \ell - 7) < 6 m n + m(2 \ell - 7) < 8 m n
$$

internal states that simulates $M$ step-by-step.
3. *Existence of $2$-state and $2$-symbol UTMs:* Applying (1) and (2) to any strongly universal Turing machine proves that there exist strongly universal Turing machines in $\mathrm{TM}(2, n_0)$ for some finite $n_0$ and in $\mathrm{TM}(m_0, 2)$ for some finite $m_0$, whereas no $1$-state or $1$-symbol machine is universal.

**Proof sketch.** To reduce to $2$ states ($\alpha$ and $\beta$), Shannon replaces the $n$ elementary symbols by $n + 4 m n$ symbols ($n$ base symbols plus $4 m n$ bouncing symbols $B_{i,j,x,y}$ carrying symbol $i$, state counter $j$, transmit/receive bit $x \in \{+, -\}$, and direction $y \in \{L, R\}$): moving across a cell boundary transmits the next state number $j$ by bouncing back and forth between the two adjacent cells while decrementing one cell's state counter and incrementing its neighbor's. To reduce to $2$ symbols $\{0, 1\}$, each symbol of $M$ is encoded as a fixed-length binary block of $\ell = \lceil \log_2 n \rceil$ bits; Shannon's reading states $T$ ($m(2^\ell - 1)$), left/right writing states $R, L$ ($2 m (2^\ell - 2)$), and block-shift states $U, V$ ($2 m (\ell - 1)$) sum to $3 m \cdot 2^\ell + m(2\ell - 7) < 8 m n$ states.

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Proof depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Universality of codes](../codes-for-single-tape-turing-machines/exists-code.md)

## Sources

- C. E. Shannon, "A universal Turing machine with two internal states", in *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 157–165, [doi:10.1515/9781400882618-007](https://doi.org/10.1515/9781400882618-007) (pp. 158–165: $4 m n + n$ symbols for $2$ states, $3 m 2^\ell + m(2\ell - 7) < 8 m n$ states for $2$ symbols, and non-universality of $1$-state machines).
