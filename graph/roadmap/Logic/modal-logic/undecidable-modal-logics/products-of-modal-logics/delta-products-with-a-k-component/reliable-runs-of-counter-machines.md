# Reliable runs of a counter machine along an instruction sequence

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with states $Q$, initial state $q_{\mathsf{ini}}$, counters $c_0, \dots, c_{N-1}$ and instruction sets $I_q$. For an operation $\alpha \in \mathit{Op}_C$, there is a *reliable $\alpha$-step* from a configuration $\langle q, \vec c\,\rangle$ to a configuration $\langle q', \vec c\,'\rangle$, written $\langle q, \vec c\,\rangle \xrightarrow{\alpha} \langle q', \vec c\,'\rangle$, if and only if $\langle \alpha, q'\rangle \in I_q$ and

- if $\alpha = c_i^{++}$, then $c_i' = c_i + 1$ and $c_j' = c_j$ for every $j < N$ with $j \neq i$;
- if $\alpha = c_i^{--}$, then $c_i' = c_i - 1$ and $c_j' = c_j$ for every $j < N$ with $j \neq i$;
- if $\alpha = c_i^{??}$, then $c_i' = c_i = 0$ and $c_j' = c_j$ for every $j < N$.

The subtraction is that of the integers, so a reliable $c_i^{--}$-step needs $c_i \geq 1$.

Let $0 < B \leq \omega$ and let $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < B\rangle$ be a sequence of instructions of $M$, pairs $\langle \alpha_n, q_n\rangle \in \mathit{Op}_C \times Q$. A sequence $\vec\varrho = \langle\langle q_n, \vec c(n)\rangle : n < B\rangle$ of configurations is a *reliable $\vec\tau$-run* of $M$ if

1. $q_0 = q_{\mathsf{ini}}$ and $\vec c(0) = \vec 0$, and
2. $\langle q_{n-1}, \vec c(n-1)\rangle \xrightarrow{\alpha_n} \langle q_n, \vec c(n)\rangle$ for every $0 < n < B$.

A *reliable run* of $M$ is a reliable $\vec\tau$-run for some $\vec\tau$; it is *infinite* when $B = \omega$.

## Remarks

The source's claims beyond the statement above. "Observe that, for any given $\vec\tau$, if there exists a reliable $\vec\tau$-run, then it is unique." (p. 467). The source also notes "(Note that in order to simplify the presentation, in each case we only consider runs that start at state $q_{\mathsf{ini}}$ with all-zero counters.)" (p. 466), and, in a proof, "As in a run only non-zero counters can be decremented and our run is reliable, we always have $L_i \leq K_i$" (p. 472).

The page adds the reading of $c_i - 1$ as subtraction in the integers.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 4, p. 466, the definitions of reliable $\alpha$-steps, reliable $\vec\tau$-runs and reliable runs; p. 467, the uniqueness of reliable $\vec\tau$-runs; Section 5, p. 472, the decrement of non-zero counters only.
