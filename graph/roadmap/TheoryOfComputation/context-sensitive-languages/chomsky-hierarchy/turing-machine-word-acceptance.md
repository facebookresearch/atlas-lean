# Acceptance of a word by a Turing machine

Let $M$ be a deterministic Turing machine with finite state set $Q$, finite input alphabet $\Sigma$, and finite tape alphabet $\Gamma$ containing $\Sigma$ and a blank symbol outside $\Sigma$. It has a start state $q_0$ and distinct halting states $q_{\mathrm{acc}}$ and $q_{\mathrm{rej}}$. At a nonhalting state, the state and scanned symbol determine the next state, the symbol written and a move left or right. The tape is infinite to the right; a left move at its first cell leaves the head there.

The machine *accepts* a word $w\in\Sigma^*$ if its run, starting in $q_0$ with $w$ on the otherwise blank tape and the head at the first cell, reaches $q_{\mathrm{acc}}$ after zero or more steps. In the configuration notation $u q v$, the head follows the prefix $u$ and the state is $q$. Thus acceptance means that the initial configuration $q_0 w$ reaches some accepting configuration $u q_{\mathrm{acc}}v$, with $u,v$ words over $\Gamma$.

## Depends on

None beyond finite sets and words.

## Proof depends on

None (definition).

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 13, §2.1, pp. 4–6](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes13.pdf#page=4), machine and configuration conventions and Definitions 1–3.
