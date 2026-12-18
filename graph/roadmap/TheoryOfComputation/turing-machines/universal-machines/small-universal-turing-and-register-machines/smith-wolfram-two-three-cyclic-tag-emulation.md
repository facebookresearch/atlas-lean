# Emulation of cyclic tag systems by Wolfram's (2, 3) Turing machine

Wolfram's non-halting deterministic single-tape $2$-state, $3$-symbol Turing machine emulates any two-symbol cyclic tag system for up to any prescribed finite number of steps (or until termination of the cyclic tag system) within a composable finite tape block, and hence indefinitely (or until termination) on a one-way infinite initial tape formed by concatenating such blocks to the right.

Define Wolfram's $(2, 3)$ Turing machine (called *system 0* in Smith 2020) as the deterministic single-tape Turing machine with internal states $Q = \{A, B\}$, tape alphabet $\Sigma = \{0, 1, 2\}$, no halting state-symbol pair, and total transition function $\delta : Q \times \Sigma \to \Sigma \times \{L, R\} \times Q$ (all $6$ state-symbol pairs have defined non-halting transitions) given by:

- $\delta(A, 0) = (1, R, B)$, $\delta(A, 1) = (2, L, A)$, $\delta(A, 2) = (1, L, A)$;
- $\delta(B, 0) = (2, L, A)$, $\delta(B, 1) = (2, R, B)$, $\delta(B, 2) = (0, R, A)$.

**Theorem (Smith).** Let $C$ be any two-symbol cyclic tag system with a given nonempty initial working string.

1. *Finite-step composable emulation (Conjecture 0):* For every positive integer $T$, there exists a finite tape block $w_T \in \{0, 1, 2\}^+$ whose leftmost symbol is $0$ such that, when system 0 starts in state $A$ scanning the leftmost cell of $w_T$, system 0 emulates $C$ for up to $T$ steps (that is, $T$ steps, or until $C$ terminates by emptying its working string) while visiting only cells inside $w_T$, and the first cell outside $w_T$ to be visited after the emulation finishes is the cell immediately to the right of $w_T$; moreover, if that cell contains $0$, system 0 enters it in state $A$.
2. *Infinite-step emulation:* For any strictly increasing sequence of positive integers $(T_k)_{k \ge 1}$, placing the right-infinite concatenation $w_{T_1} w_{T_2} w_{T_3} \cdots$ on the tape and starting system 0 in state $A$ on the leftmost cell of $w_{T_1}$ (with arbitrary contents to the left of that cell, which are never visited) causes system 0 to run the emulations for up to $T_1, T_2, T_3, \dots$ steps (or until termination of $C$) in sequence, thereby emulating $C$ for every finite number of steps up to termination (or indefinitely if $C$ does not terminate).

## Remarks

The source's claims beyond the statement above. System 0 has no halting state-symbol pair (Smith 2020, Section 1, p. 1), and the Section 8.4 infinite initial tape concatenates finite blocks for an increasing sequence of step counts (Section 8.4, pp. 33–34). In Section 9 (pp. 34–41), Smith constructs a specific family of initial blocks for $2^n$ cyclic tag cycles ($n \ge 0$) by transforming a $1$-cycle initial block through doubling recurrences on integer parameters $d, e, r, w, f$ and parity-set operations (Lemma 2, pp. 35–36), and states that the resulting algorithm for determining an initial condition is not itself universal (Section 9.4, p. 41). Dershowitz and Falkovich (2012, Section 7, item 4, p. 9 of authors' copy) pose extending honest universality criteria to Turing machine simulations whose initial tapes carry infinite effective content rather than blank ends, citing Smith's Wolfram $(2, 3)$ construction.

## Depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Tag systems and cyclic tag systems](../../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Proof depends on

- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)
- [Tag systems and cyclic tag systems](../../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Sources

- A. Smith, "Universality of Wolfram's 2, 3 Turing Machine", *Complex Systems* 29(1):1–44, 2020, [doi:10.25088/ComplexSystems.29.1.1](https://doi.org/10.25088/ComplexSystems.29.1.1) ([PDF](https://content.wolfram.com/sites/13/2020/03/29-1-1.pdf)): Section 1 (pp. 1–3, transition table and Conjecture 0), Section 7.2 (pp. 27–30, definition of two-color cyclic tag systems and proof of Conjecture 0), Section 8.4 (pp. 33–34, infinite emulation), and Section 9 (pp. 34–41, Lemma 2 and non-universal initial condition).
- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 7, item 4 (p. 9).
