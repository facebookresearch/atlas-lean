# Polynomial-time agreement of the textbook and multi-stack models

For a fixed canonical bitstring encoding $e$ of a type $A$ and a Boolean
function $f$ on $A$, the following assertions are equivalent:

1. A deterministic textbook multitape machine, on the word $e(a)$, halts
   with the single bit $f(a)$ in time polynomial in $|e(a)|$, for every
   $a\in A$.
2. A finite deterministic multi-stack machine computes $f$, using $e$ for its
   input and the one-bit encoding of its Boolean output, in time polynomial
   in $|e(a)|$.

In particular a binary language $L$ belongs to $\mathsf P_{\mathrm{AB}}$ if
and only if its Boolean characteristic function belongs to the canonical
$\mathsf P$. For this consequence, raw input is not silently identified with
the canonical encoding of a list of Booleans: each bit has a constant-length
framed block, so a pass in either direction costs linear time.

## Proof sketch

For the first implication, keep each simulated tape on two stacks. The left
stack has the cells left of the head nearest first; the right stack starts
with the current cell, followed by the cells to its right. An empty right
stack represents blanks. Carry a bottom marker for the left boundary. A
write changes the current cell; moving the head transfers one symbol between
the two stacks, supplying a blank when needed. A fixed number of finite
push, pop, and branch instructions therefore suffices for one simulated
step. A raw input stack can supply the right side of the input tape; the
other sides start empty. The simulated machine can restore the simulated
output head to the first output cell at a cost at most linear in elapsed
time and write the one result bit onto the designated result stack.

For the other implication, give each stack its own work tape with the head
at the top. A push, peek, or pop then uses a bounded number of head moves.
The finite control holds the register, the label, and any inspected symbol.
Even if an auxiliary stack's symbol type is not declared finite, only a
finite set of symbols can occur: initially there are only input symbols,
and each push instruction ranges over a finite register. The finitely many
label programs also have bounded instruction depth per step. The input
stack is loaded by a length-linear copy, using a reverse scan if necessary
to put the first bit at the top. On halt take the result bit from the
designated stack. Initialization and the result conventions add only
polynomial overhead.

This is a time-bounded comparison; the unbounded decidability equivalence
is not enough. It also does not identify the textbook model with CSLib's
separate model with a bounded input head, two-way work tapes, and append-only
output.

## Depends on

- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)
- [Polynomial-time computable functions](../../the-classes-p-np-and-conp/is-poly-time.md)
- [Canonical bitstring encodings](../../the-classes-p-np-and-conp/bitstring-encoding.md)
- [Self-delimiting form of a bitstring](../../the-classes-p-np-and-conp/delimit.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 1](https://doi.org/10.1017/CBO9780511804090.004),
  model robustness on p. 19; the [2007-01-08 draft](https://theory.cs.princeton.edu/complexity/book.pdf),
  §1.2.1 and Claim 1.9, gives the tape operations and bounded tape simulation.
- Mathlib, [`StackTuringMachine.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean)
  (`TM2.Stmt`, `TM2.stepAux`) and
  [`Computable.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean)
  (`FinTM2`, `TM2ComputableInPolyTime`), at the same pinned revision, specify
  the finite-stack instructions and the exact encoded input and output contracts.
