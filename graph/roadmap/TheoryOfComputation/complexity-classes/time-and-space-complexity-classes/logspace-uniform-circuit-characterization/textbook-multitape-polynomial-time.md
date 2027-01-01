# Polynomial time in the textbook multitape model

In Arora and Barak's deterministic multitape model, a machine has a finite state set, a finite tape alphabet, and a fixed finite number of tapes that extend to the right. The input tape is read-only; the other tapes are read/write, including the designated output tape. Each head starts at the left end. The leftmost cell initially holds a start marker, the input bits follow it on the input tape, and unoccupied cells are blank. A step reads the head symbols, updates the state and the scanned writable cells, and moves each head left, right or not at all. It has a start state and a halt state, and its blank, start-marker, $0$ and $1$ symbols are distinct; it starts in the start state and halts on entering the halt state, after which the configuration does not change. Moving left at the left end leaves the head in place.

Write $\mathsf P_{\mathrm{AB}}$ for the class of languages $L\subseteq \{0,1\}^*$ for which such a machine halts on every raw input word $x$ with the start marker followed by a single bit and then blanks on its output tape, $1$ exactly when $x\in L$, within $a(|x|+2)^d$ steps for some positive integers $a,d$.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 1](https://doi.org/10.1017/CBO9780511804090.004),
  the Turing-machine model and §1.6; [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  §1.2.1, Definitions 1.4 (time) and 1.20 (the class P).
