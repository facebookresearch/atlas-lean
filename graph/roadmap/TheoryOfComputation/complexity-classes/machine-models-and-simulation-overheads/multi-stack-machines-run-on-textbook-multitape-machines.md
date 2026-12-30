# Textbook multitape machines simulate multi-stack machines with linear overhead

Let $M$ be a multi-stack machine as in the definition of [polynomial-time computability under given encodings](../the-classes-p-np-and-conp/is-poly-time-with-encoding.md), with finitely many stacks, labels and internal states, whose input and output stack alphabets are identified with $\{0,1\}$. One step of $M$ carries out the whole statement at the current label, a finite tree of stack operations and tests.

There are a deterministic machine $T$ in the [textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md) and a constant $C$ such that for every word $w\in\{0,1\}^*$ the following holds. Suppose that $M$, started at its main label in its initial state with $w$ on its input stack and all other stacks empty, halts after $t$ steps with exactly one symbol $b$ on its output stack. Then $T$, started with $w$ on its input tape, halts after at most $C(|w|+t+1)$ steps with the single bit $b$ on its output tape.

## Depends on

- [Polynomial-time computability under given encodings](../the-classes-p-np-and-conp/is-poly-time-with-encoding.md), for multi-stack machines and their runs
- [Polynomial time in the textbook multitape model](../time-and-space-complexity-classes/logspace-uniform-circuit-characterization/textbook-multitape-polynomial-time.md), for the machine model

## Proof depends on

None.

## Related topics

- [Finite-alphabet TM2 with binary input and output](../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md), for the statements of a multi-stack machine

## Expansion

Each stack is kept on a work tape with its top symbol under the head. No further steps need pages.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2, Definition 1.4, for the multitape model, as background.
- The statement and its proof are derived here.
