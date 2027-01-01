# Primitive recursive counter blocks that terminate from inside

Use finite programs with natural-number registers. Increment and truncated decrement advance
to the next instruction. A zero test jumps on zero and otherwise advances, without changing
the registers. A program counter past the last instruction means halt.

Given a finite definition of a function $f:\mathbb N^k\to\mathbb N$ by zero, successor,
projections, composition and primitive recursion, one can effectively construct a block of
these instructions with one entry, an exit immediately after the block and no other exits.
The block has distinct input registers, an output register, a reserved register $Z$ which
is never written, and finitely many private work registers. It has both properties below.

- On entry with $Z=0$ it exits with the value of $f$ on the inputs in the output register
  and the input registers restored, regardless of the initial output and work registers.
- From every instruction of the block and arbitrary register contents, including $Z\ne0$,
  execution reaches the exit in finitely many steps. No output specification is imposed
  for a start inside the block other than the entry guarantee above.

The block does not touch registers outside this list.

## Depends on

- [Counter-machine instructions](../../equivalence-of-models/counter-machines/counter-instr.md)
- [Counter-machine states](../../equivalence-of-models/counter-machines/counter-state.md)
- [One step of a counter machine](../../equivalence-of-models/counter-machines/counter-step.md): increment, truncated decrement and the zero test.
- The defining schemes of primitive recursive functions on natural numbers.

## Proof depends on

- Induction over the defining schemes and termination of a loop with a decreasing natural counter.

## Expansion

Check starts inside the copy and restoration loops and the case in which the reserved
register is nonzero. Distinguish exit from the block from halting of its caller.

## Sources

The construction is derived here. For the uniform halting problem it serves, see
J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and productivity*,
arXiv:0903.4366v3, Definition 2.3 and Theorem 2.4.
