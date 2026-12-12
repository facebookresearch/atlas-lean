# One-parameter PTA encoding of a two-counter machine

Let $M$ be a deterministic two-counter machine as on the page on [boundedness](two-counter-machine-boundedness-undecidable.md), with states $q_0, q_1, \dots$ and a distinguished state $q_{\mathrm{halt}}$. Its *one-parameter encoding* $\mathcal{A}(M)$ is the [parametric timed automaton](parametric-timed-automata.md) with clocks $x, y, z$, one parameter $a$, a single action on every edge and no invariants, whose locations and edges are as follows; a guard $x = e$ stands for $x \le e \wedge x \ge e$, and "$w := 0$" resets the clock $w$.

- **Initial gadget.** The initial location $\ell_0$, a location $\ell_1$, an edge $\ell_0 \to \ell_1$ with guard $x = a \wedge x > 0$ and an edge $\ell_1 \to q_0$ with guard $x = 1$ and reset $x := 0$.
- **Machine states.** Each state $q_i$ of $M$ is a location $q_i$.
- **Increment of $C_1$** ("in $q_i$, increment $C_1$ and go to $q_j$"). New locations $l_i^1, l_i^2, l_i'^2, l_i^3$ and edges $q_i \to l_i^1$ with guard $x = 0$; $l_i^1 \to l_i^2$ with guard $z = 1$ and reset $z := 0$; $l_i^2 \to l_i^3$ with guard $y = a + 1$ and reset $y := 0$; $l_i^1 \to l_i'^2$ with guard $y = a + 1$ and reset $y := 0$; $l_i'^2 \to l_i^3$ with guard $z = 1$ and reset $z := 0$; and $l_i^3 \to q_j$ with guard $x = 1$ and reset $x := 0$.
- **Zero test and decrement of $C_1$** ("in $q_i$, if $C_1 = 0$ go to $q_l$, otherwise decrement $C_1$ and go to $q_j$"). An edge $q_i \to q_l$ with guard $x = 0 \wedge y = 1$; new locations $l_i^1, l_i^2, l_i'^2, l_i^3$ and edges $q_i \to l_i^1$ with guard $x = 0 \wedge y < 1$; $l_i^1 \to l_i^2$ with guard $z = a + 1$ and reset $z := 0$; $l_i^2 \to l_i^3$ with guard $y = 1$ and reset $y := 0$; $l_i^1 \to l_i'^2$ with guard $y = 1$ and reset $y := 0$; $l_i'^2 \to l_i^3$ with guard $z = a + 1$ and reset $z := 0$; and $l_i^3 \to q_j$ with guard $x = a + 1$ and reset $x := 0$.
- **Instructions on $C_2$.** The gadgets for $C_2$ are those for $C_1$ with $y$ and $z$ swapped.

The encoding is designed so that, in a location $q_i$ with $x = 0$, the clocks satisfy $y = 1 - a c_1$ and $z = 1 - a c_2$ for the counter values $c_1, c_2$ of $M$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Boundedness of two-counter machines is undecidable](two-counter-machine-boundedness-undecidable.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); numbering of the version read, arXiv:2004.09171v4: Section 2.5 (deterministic two-counter machines) and the proof of Theorem 4.1, with Figure 2 (the initial gadget, the increment gadget and the zero-test-and-decrement gadget for $C_1$, the swap of $y$ and $z$ for $C_2$, and the single action on all transitions).
