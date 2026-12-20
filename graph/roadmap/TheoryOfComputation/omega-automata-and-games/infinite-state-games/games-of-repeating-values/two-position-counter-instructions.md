# Two-position encoding of counter instructions

In the labeled game of Figueira, Majumdar and Praveen, the system represents a transition of a deterministic two-counter machine by **two** consecutive positions: the transition label followed by a marker called *bis*. For a run with transitions $t_1,\ldots,t_n$ reaching the target, the label word is

$$
t_1\,\mathit{bis}\;\cdots\;t_n\,\mathit{bis}\;(\hat t\,\mathit{bis})^\omega,
$$

where $\hat t$ is an increment self-loop at the target. The labels are initially represented by system Boolean variables. Two system variables $x,y$ take values in an infinite data domain. Write $k$ for the variable of the counter being operated on ($k=x$ or $k=y$), and $h$ for the other variable. The data constraints on an instruction position and its following *bis* position are:

- **Increment $c_k$.** All four entries of $k,h$ at the two positions carry the same datum $d$. At every position strictly after the *bis*, $h$ differs from $d$.
- **Decrement $c_k$.** At the instruction, $k$ carries $d$ and $h$ carries a different datum $e$. Both entries at the *bis* carry $e$. At every position strictly after the instruction, neither $k$ nor $h$ carries $d$.
- **Test $c_k$ for zero.** All four entries carry the same datum.

The datum in $k$ at the instruction is its *principal value*. A later decrement of $c_k$ matches an increment of $c_k$ when their principal values are equal. In the intended run encoding, the value of $c_k$ before an instruction counts earlier increments of $c_k$ not yet matched by a decrement. The *bis* is part of its instruction, not a separate counter operation.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)

## Proof depends on

None.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, [“Playing with Repetitions in Data Words Using Energy Games”](https://arxiv.org/pdf/1802.07435v7), *Logical Methods in Computer Science* 16(3):1 (2020), §2, pp. 1:6–1:7 (machine and target loop); §6, pp. 1:24–1:25 (labels, principal values and the counter interpretation), p. 1:28 (the three displayed instruction clauses and their $y$ counterparts).
