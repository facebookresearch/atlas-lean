# Simulation of single-tape Turing machines by three-counter and four-counter machines

Every deterministic single-tape Turing machine over $\{0, 1\}$ is simulated step-by-step by a $3$-counter (and $4$-counter) Minsky register machine that stores the left and right tape halves as binary integers in two counters and uses the remaining counter(s) for doubling, halving, and parity tests.

Let $M$ be a deterministic single-tape Turing machine with finite state set $Q$ and binary tape alphabet $\{0, 1\}$ (with blank symbol $0$). A configuration $(q, L, b, R)$ where $q \in Q$, $b \in \{0, 1\}$ is the scanned symbol, $L = \sum_{i \ge 0} l_i 2^i \in \mathbb{N}$ encodes the finite non-blank tape strictly to the left of the head (least significant bit closest to the head), and $R = \sum_{j \ge 0} r_j 2^j \in \mathbb{N}$ encodes the tape strictly to the right is represented by the finite control state $(q, b)$ together with two integer counters holding $L$ and $R$.

**Lemma (Minsky).** For every deterministic single-tape Turing machine $M$ over $\{0, 1\}$, there exists a $3$-counter machine (hence also a $4$-counter machine) with instructions $\mathrm{INC}(r)$ and conditional decrement-and-jump $\mathrm{JZDEC}(r, q)$ that simulates $M$ step-by-step:

- Writing symbol $b' \in \{0, 1\}$ and moving left updates $(L, R) \mapsto (\lfloor L/2 \rfloor, 2R + b')$ and reads the new scanned bit $L \bmod 2$;
- Writing symbol $b' \in \{0, 1\}$ and moving right updates $(L, R) \mapsto (2L + b', \lfloor R/2 \rfloor)$ and reads the new scanned bit $R \bmod 2$.

Each multiply-by-$2$ and divide-by-$2$-with-remainder operation on counter $1$ or $2$ is implemented using counter $3$ as a temporary scratch register (decrementing the source counter by $2$ while incrementing counter $3$ by $1$, branching on the remainder $0$ or $1$, and transferring back).

**Proof.** Every doubling loop ($x \mapsto 2x$) repeatedly decrements $x$ while incrementing the scratch counter twice, then copies the scratch counter back to $x$. Every halving-with-parity loop repeatedly decrements $x$ twice while incrementing the scratch counter once; hitting zero after one decrement branches to the odd-bit state ($b_{\mathrm{new}} = 1$) and hitting zero before the first decrement branches to the even-bit state ($b_{\mathrm{new}} = 0$), after which the scratch counter is copied back into $x$. By induction on the step count of $M$, the $3$-counter machine tracks $(q, L, b, R)$ faithfully and halts on initial counters $(L_0, R_0, 0)$ if and only if $M$ halts on the corresponding input tape.

## Depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Single-tape decidable predicates are exactly the computable predicates](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-computable-pre.md)

## Sources

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: simulation of Turing machines by two-counter and three-counter machines).
- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967 (Chapter 11, Section 11.1 and Chapter 14, Section 14.1: binary tape simulation on three counters).
