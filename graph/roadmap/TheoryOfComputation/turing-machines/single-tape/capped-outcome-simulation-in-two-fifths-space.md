# Capped one-writable-tape simulation in two-fifths-power space

Fix a finite input alphabet $X$, a source $M$ over $X$ with state set $Q$ and halting predicate $\mathrm{halted}$, an accessor $\mathcal A$ for $M$, and real numbers $p\ge1$ and $q\ge1$.

**Theorem, as the source states it.** There are a machine $N$ with input alphabet $X$, one binary argument word and outputs in $Q\times\{\mathrm{false},\mathrm{true}\}$, a natural number $e$ and a real number $C>0$ such that the following holds for every word $x$ over $X$ and every $T\in\mathbb N$ with $T\ge2$ at which $\mathcal A$ meets the access condition at $(x,T)$ with parameters $p,q$: there is a natural number $b$ such that $N$, run on the public word $x$ with the binary digits of $T$ as its one argument word, reaches the outcome of $M$ on $x$ after exactly $T$ steps within $b$ work bits, and

$$b\le C\,T^{2/5}\bigl(\log_2(T+2)\bigr)^{e}.$$

The machine $N$ and the constants $e$ and $C$ are chosen before $x$ and $T$, and depend only on $M$, $\mathcal A$, $p$ and $q$. The source need not halt by time $T$: the outcome is the state of $M$ at time $T$ together with the value of $\mathrm{halted}$ at that state. Nothing bounds the number of steps $N$ takes, only the work bits it uses, and the access condition is required at the single cap $T$. The initial content of the writable tape of $M$ is whatever its symbol oracle gives at each integer position, and cannot be replaced by a blank-tape assumption.

## Depends on

- [The one-writable-tape source machine and its outcome](one-writable-tape-source-machine.md)
- [Multitape machines with endmarked read-only inputs](read-only-input-multitape-machines.md)
- [Work-bit windows and space-bounded runs](work-bit-windows-and-space-bounded-runs.md)
- [The polylogarithmic symbol-access condition](polylogarithmic-symbol-access-condition.md)

## Proof depends on

- A capped simulation construction covering all positions reachable through time $T$, including access calls and accumulation of workspace through nested subcomputations.
- The head-window invariant of that construction and the accounting of its bit width, the correctness of the outcome it reports including frozen halting, and the compilation of the cap into a read-only argument word.

## Sources

- OpenAI, [the capped simulation statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L258-L263), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, where the statement is posed and its proof is left open.
