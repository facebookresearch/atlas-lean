# Unknown-time one-writable-tape simulation

A deterministic source machine with finite control runs on a writable tape indexed by $\mathbb Z$ with finitely many read-only heads, reading its input word through a symbol oracle that does not take the simulation cap, and its outcome after $T$ steps is its state together with a Boolean halting flag. A simulator is a finite-control machine with finitely many writable two-way tapes and separate read-only endmarked inputs, and the space it uses is the number of bits held by the windows its work heads stay inside.

The pages here cover simulation when the simulator is given no bound on the number of source steps: it receives only the input word, and must reproduce the source's outcome at any time at which the source reports halting, within space of the order of the two-fifths power of that time, up to a polylogarithmic factor. The variant in which the bound is handed to the simulator as an input is the [capped one-writable-tape simulation in two-fifths-power space](../capped-two-fifths-space-simulation.md).

- [The outcome of a halted source machine is the same at every later time](outcome-constant-after-halting.md)
- [Unknown-time one-writable-tape simulation in two-fifths-power space](unknown-time-two-fifths-space-simulation.md)

## Sources

- OpenAI, [machine, accessor and unknown-time statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L11-L271).
