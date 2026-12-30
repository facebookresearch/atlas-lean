# Binary tape simulation preserving halting from every configuration

Use finite programs with natural-number registers. Increment and truncated decrement advance
to the next instruction. A zero test jumps on zero and otherwise advances, without changing
the registers. A program counter past the last instruction means halt.

From any such program $P$ one can effectively construct a deterministic machine $M_P$
with finitely many states, a single tape indexed by $\mathbb Z$, symbols $0,1$ with blank
$0$, and a partial transition table. Every defined transition writes a symbol, moves one
cell left or right and chooses the next state. An undefined transition halts the run.

The program $P$ halts from every program counter and every register valuation if and only
if $M_P$ halts from every state, head position and tape with finitely many ones. This
includes starts in auxiliary states of the simulator, with no encoding assumption on the
tape.

## Depends on

- [One step of a counter machine](../../equivalence-of-models/counter-machines/counter-step.md): increment, truncated decrement and the zero test.
- [Counter-machine states](../../equivalence-of-models/counter-machines/counter-state.md)
- [One step of a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md): the general write and move convention for defined transitions.
- [Halting from a configuration](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-from.md): the general termination convention, here with an undefined table entry as the stopping condition.

## Proof depends on

- Only finitely many register indices occur in a finite program.
- A scan of a binary tape of finite support along a nonzero fixed stride encounters a zero.

## Expansion

Check the return scan after a decrement to zero and the next digit after an increment
when there are stray ones beyond the old unary prefix. Check that a start inside any
scan reaches an instruction boundary or halts.

## Sources

The construction is derived here. For the uniform halting problem it serves, see
J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and productivity*,
arXiv:0903.4366v3, Definition 2.3 and Theorem 2.4.
