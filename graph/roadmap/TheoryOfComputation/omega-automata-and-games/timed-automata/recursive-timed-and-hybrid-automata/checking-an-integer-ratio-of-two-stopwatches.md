# Checking an integer ratio of two stopwatches

Fix an integer $n\ge1$ and a comparison $\bowtie$ chosen from $=$ and $<$. There is an effective finite reachability game with four stopwatches, no calls and only integer rectangular guards and invariants, with the following property. From values $a,b\in[0,1]$ in two stopwatches and zero in the other two, Achilles can force a target within $n$ units of time if $a\bowtie nb$. Otherwise the tortoise can prevent the target forever.

Use one zero stopwatch for urgency and the other as scratch $s$. Repeat the following round $n$ times, with $b$ frozen on the continuation path:

1. Achilles runs $s$ alone from zero to a chosen value in $[0,1]$.
2. The tortoise immediately either challenges the equality $s=b$ or continues. A challenge ends the calculation: Achilles runs $s,b$ together and can reach the target only when both equal one.
3. On continuation run $s$ and the accumulator initially holding $a$ together until $s=1$, then reset $s$.

After the last continuation test the accumulator against the integer $n$ using $\bowtie$, entering the target on success. All choice and test locations other than the stated delays are urgent. Failed tests lead to a non-target sink.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md), with rates zero and one, integer rectangular guards and full observation.
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md) for history-dependent choices.

## Proof depends on

- A stopwatch at zero with rate one and invariant value at most zero forces an immediate action. Freeze it at zero elsewhere.
- Running two values in $[0,1]$ at rate one until the first reaches one makes both equal one exactly when their starting values agree.

## Expansion

Check the game conventions against the source. Unroll the rounds and implement the equality challenge with separate guards against one, not a comparison between variables.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, DOI 10.4204/EPTCS.161.21, for the game problem. The construction here is derived separately.
