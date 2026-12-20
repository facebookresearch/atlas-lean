# The non-termination problem for counter machines

*CM non-termination* is the decision problem: given a [counter machine](counter-machines-with-terminal-states.md) $M$, does $M$ have an infinite [reliable run](reliable-runs-of-counter-machines.md), that is, a reliable $\vec\tau$-run $\langle\langle q_n, \vec c(n)\rangle : n < \omega\rangle$ for some sequence $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < \omega\rangle$ of instructions of $M$?

The page assumes that the states of a counter machine are natural numbers, and that counter machines are coded by natural numbers through a coding computable in both directions: the code of a machine is computable from the machine, and from a number one can compute whether it codes a machine and, if it does, the machine.

## Remarks

The source's claims beyond the statement above. The source lists the problem under the name CM non-termination and calls it $\Pi^0_1$-hard, citing M. Minsky, *Finite and Infinite Machines*, Prentice-Hall, 1967, its reference [27] (p. 467). That book was not read for this page. The source fixes no coding of counter machines; the page adds the assumption on states and the coding.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](reliable-runs-of-counter-machines.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 4, p. 467, the problem CM non-termination.
