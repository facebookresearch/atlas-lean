# Decidability and non-universality of deterministic one-counter machines

Every deterministic $1$-counter machine (with a single nonnegative integer counter, increment, decrement, and zero-test) has a decidable halting problem, establishing that $2$ counters is strictly minimal for counter-machine universality.

Let $M$ be a deterministic $1$-counter machine with finite control state set $Q$ ($|Q| = m \ge 1$), a single counter $c \in \mathbb{N}$, and instructions $\mathrm{INC}$, $\mathrm{JZDEC}(q)$ (if $c = 0$ jump to $q$, else decrement $c$ and proceed), and $\mathrm{HALT}$.

**Theorem (Minsky; Valiant–Paterson).** The halting problem for deterministic $1$-counter machines (given $(M, q_0, c_0) \in Q \times \mathbb{N}$, decide whether $M$ eventually reaches $\mathrm{HALT}$ from state $q_0$ and initial counter value $c_0$) is decidable; indeed, every $1$-counter run either halts, repeats a zero-counter state, or enters a strictly non-decreasing positive-counter cycle. Consequently, no $1$-counter machine is Turing-universal, and two counters is the exact minimum required for universality.

**Proof sketch.** Consider the trajectory $(q_t, c_t)_{t \ge 0}$. Whenever $c_t > 0$, the transition depends solely on $q_t$ (not on the exact value of $c_t$). Therefore, if the machine visits the same state $q$ twice at times $t_1 < t_2$ without hitting $c = 0$ in between, the finite cycle $q_{t_1} \to \dots \to q_{t_2}$ produces a fixed net counter change $\Delta = c_{t_2} - c_{t_1} \in \mathbb{Z}$:

- If $\Delta \ge 0$, the machine repeats this cycle forever without ever reaching $c = 0$ or halting;
- If $\Delta < 0$, the cycle repeats until $c$ drops below $|\Delta| \le m$ and reaches $c = 0$ (or exits via a zero-test).

Because there are only $m$ distinct states at $c = 0$, the machine either halts within a computable step bound, enters a non-decreasing positive cycle ($\Delta \ge 0$), or repeats a zero-counter state $(q, 0)$ (looping forever). Detecting these finitely many cases decides halting.

## Depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Counter-machine decidable predicates](../../../equivalence-of-models/counter-machines/counter-decidable.md)

## Proof depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967 (Chapter 14, Section 14.1: non-universality of one-counter machines).
- L. G. Valiant and M. S. Paterson, "Deterministic one-counter automata", *Journal of Computer and System Sciences* 10(3):340–350, 1975, [doi:10.1016/S0022-0000(75)80005-5](https://doi.org/10.1016/S0022-0000(75)80005-5) (Section 2: decidability of deterministic one-counter behavior and equivalence).
