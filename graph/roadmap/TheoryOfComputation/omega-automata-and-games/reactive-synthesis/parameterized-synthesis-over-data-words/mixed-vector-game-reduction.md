# Undecidability via the mixed-process vector game

The halting problem for two-counter machines reduces to the
[synthesis problem](synthesis-problem.md)

$$
\mathrm{Synth}(\mathrm{FO}[\sim],\{0\},\{0\},\mathbb N)
$$

through the parameterized vector game with only mixed processes. The machine is encoded in
the game, and the game is translated back into a specification with the same-process
relation but neither order nor successor.

## Depends on

- [First-order logic on processes and event positions](first-order-specifications.md)
- [The parameterized synthesis problem](synthesis-problem.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof depends on

- [Processes, events and executions](process-executions.md)
- [Compatible and fair executions of a System strategy](fair-executions.md)

## Expansion

Separate the following steps:

1. Give the normal form for $\mathrm{FO}[\sim]$ that counts processes and occurrences of
   actions for each process up to a threshold. Specify the threshold and the equivalence
   with the original sentence.
2. Define the parameterized vector game, including its initial positions, moves and winning
   condition, and describe the passage from the normal form to the game.
3. Which initial configuration and halting condition does the machine simulation use?
   Does it require both counters to start at zero? Relate the precise machine problem to
   the linked universality result. Establish undecidability of the game with only mixed
   processes by giving the simulation and proving its correctness in both directions.
4. Give the translation in the other direction, from games back to synthesis, and prove that
   it preserves the answer to the winning-strategy question.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Expansion, item 2), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1),
  §5, Theorem 17 (not read; unverified).
