# Configurations of a one-tape Turing recognizer

A deterministic one-tape Turing machine has a finite state set $Q$, a finite tape alphabet $\Gamma$ containing a blank, a finite input alphabet $\Sigma\subseteq\Gamma$ excluding the blank, a start state $q_0$, and distinct accepting and rejecting states $q_{\mathrm{acc}}$ and $q_{\mathrm{rej}}$. Its transition table specifies a new state, a symbol to write and a move left or right for each nonhalting state and scanned symbol.

A configuration consists of a state, the contents of the tape (infinite to the right), and the head position. On input $w\in\Sigma^*$ the machine starts in state $q_0$ at the leftmost cell, with $w$ on the tape followed by blanks. For the empty input, the initial tape is all blank. One step from a nonhalting configuration applies the indicated transition; a left move at the leftmost cell leaves the head there. An accepting configuration is one in state $q_{\mathrm{acc}}$; a rejecting configuration is one in state $q_{\mathrm{rej}}$. Neither has a successor.

The language $L(M)$ of a machine $M$ consists of the inputs from whose initial configuration a finite run reaches an accepting configuration. A rejecting run and a nonhalting run both fail to accept.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, 2006, §3.1, Definition 3.3 and the definitions of configurations, a single step and acceptance, pp. 140–142.
