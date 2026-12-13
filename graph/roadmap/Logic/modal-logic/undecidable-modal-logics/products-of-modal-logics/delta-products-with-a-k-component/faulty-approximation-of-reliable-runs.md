# A reliable run along an instruction sequence exists if and only if lossy and insertion-error runs along it exist

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md), let $0 < B \leq \omega$, and let $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < B\rangle$ be a sequence of instructions of $M$. Then $M$ has a [reliable $\vec\tau$-run](reliable-runs-of-counter-machines.md) if and only if $M$ has both a [lossy $\vec\tau$-run](lossy-runs-of-counter-machines.md) and an [insertion-error $\vec\tau$-run](insertion-error-runs-of-counter-machines.md).

## Remarks

The source states: "**Proposition 3.** (faulty approximation) Given any sequence $\vec\tau$ of instructions, there exists a reliable $\vec\tau$-run iff there exist both lossy and insertion-error $\vec\tau$-runs." (p. 467). For the direction from the faulty runs to the reliable run, its proof claims "that there is a sequence $\langle\vec c(n) : n < B\rangle$ of $N$-tuples of natural numbers such that, for every $n < B$, (a) $c^\circ_i(n) \leq c_i(n) \leq c^\bullet_i(n)$ for every $i < N$, (b) if $n > 0$ then $\langle q_{n-1}, \vec c(n-1)\rangle \xrightarrow{\alpha_n} \langle q_n, \vec c(n)\rangle$", where $\vec c^{\,\circ}$ and $\vec c^{\,\bullet}$ are the counter contents of the lossy and the insertion-error run, proves the case of a test, and adds "The other cases are straightforward and left to the reader." (p. 467).

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](reliable-runs-of-counter-machines.md)
- [Lossy runs of a counter machine along an instruction sequence](lossy-runs-of-counter-machines.md)
- [Insertion-error runs of a counter machine along an instruction sequence](insertion-error-runs-of-counter-machines.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 4, p. 467, Proposition 3 and its proof.
