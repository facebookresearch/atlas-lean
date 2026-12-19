# Insertion-error runs of a counter machine along an instruction sequence

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with states $Q$, initial state $q_{\mathsf{ini}}$, counters $c_0, \dots, c_{N-1}$ and instruction sets $I_q$. For an operation $\alpha \in \mathit{Op}_C$, there is an *insertion-error $\alpha$-step* from a configuration $\langle q, \vec c\,\rangle$ to a configuration $\langle q', \vec c\,'\rangle$, written $\langle q, \vec c\,\rangle \xrightarrow[\mathit{i\_err}]{\alpha} \langle q', \vec c\,'\rangle$, if and only if $\langle \alpha, q'\rangle \in I_q$ and

- if $\alpha = c_i^{++}$, then $c_i' \geq c_i + 1$ and $c_j' \geq c_j$ for every $j < N$ with $j \neq i$;
- if $\alpha = c_i^{--}$, then $c_i' \geq c_i - 1$ and $c_j' \geq c_j$ for every $j < N$ with $j \neq i$;
- if $\alpha = c_i^{??}$, then $c_i = 0$ and $c_j' \geq c_j$ for every $j < N$.

The subtraction is that of the integers.

Let $0 < B \leq \omega$ and let $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < B\rangle$ be a sequence of instructions of $M$, pairs $\langle \alpha_n, q_n\rangle \in \mathit{Op}_C \times Q$. A sequence $\langle\langle q_n, \vec c(n)\rangle : n < B\rangle$ of configurations is an *insertion-error $\vec\tau$-run* of $M$ if $q_0 = q_{\mathsf{ini}}$, $\vec c(0) = \vec 0$ and $\langle q_{n-1}, \vec c(n-1)\rangle \xrightarrow[\mathit{i\_err}]{\alpha_n} \langle q_n, \vec c(n)\rangle$ for every $0 < n < B$.

## Remarks

The source's claims beyond the statement above. The source explains the insertion-error semantics as modelling counters that may grow spontaneously, before as well as after the operation $\alpha$ is performed (p. 466), and cites J. Ouaknine and J. Worrell, *On metric temporal logic and faulty Turing machines*, FoSSaCS 2006 (its reference [29]). The page adds the reading of $c_i - 1$ as subtraction in the integers.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 4, p. 466, the definitions of insertion-error $\alpha$-steps and insertion-error $\vec\tau$-runs.
