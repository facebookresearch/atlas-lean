# Bounded search from arbitrary counter configurations

Use finite programs with natural-number registers. Increment and truncated decrement advance
to the next instruction. A zero test jumps on zero and otherwise advances, without changing
the registers. A program counter past the last instruction means halt.

Let $R(e,x,t)$ be a primitive recursive predicate on natural numbers, given by a primitive
recursive definition of its zero-one indicator. From the definition and an integer $e\ge0$
one can compute a finite program $P_e$ such that

$$
P_e\text{ halts from every instruction and every register valuation}
\quad\Longleftrightarrow\quad
\forall x\in\mathbb N\;\exists t\in\mathbb N,\ R(e,x,t).
$$

The number of steps to halt need not be bounded independently of the configuration.

## Depends on

- [One step of a counter machine](../../equivalence-of-models/counter-machines/counter-step.md): increment, truncated decrement and the zero test.
- [Counter-machine states](../../equivalence-of-models/counter-machines/counter-state.md)
- Primitive recursive predicates and bounded existential quantification.

## Proof depends on

- [Primitive recursive counter blocks that terminate from inside](counter-blocks-with-termination-from-inside.md)

## Expansion

Check the first return to the search entry from an arbitrary instruction, including a
start with a bound already larger than the first witness.

## Sources

The construction is derived here. For the uniform halting problem it serves, see
J. Endrullis, C. Grabmayer and D. Hendriks, *Complexity of Fractran and productivity*,
arXiv:0903.4366v3, Definition 2.3 and Theorem 2.4.
