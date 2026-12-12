# The outcome of a halted source machine is the same at every later time

Fix a finite input alphabet and a deterministic source machine with finitely many states, a finite tape alphabet, a writable tape indexed by $\mathbb Z$ and finitely many read-only heads, all starting at zero, together with a Boolean halting flag on its states. For input word $x$, the symbol oracle supplies the initial writable contents (tag absent) and the read-only symbols (one tag per read-only head) at each integer position; the initial configuration is the start state, the writable tape carrying those contents with its head at zero, and every read-only head at zero. One transition reads the state, the scanned writable symbol and the scanned read-only symbols: from a state whose flag is false it follows the machine's table, writing at the writable head and moving each head by $-1,0,$ or $1$; from a state whose flag is true it keeps the state, writes the scanned symbol again and moves no head. The configuration after $T$ steps iterates this transition from the initial configuration, and the outcome after $T$ steps is the pair of the state after $T$ steps and the value of its flag.

Let $t$ be a time at which the outcome's flag is true. Then for every $T\ge t$ the configuration after $T$ steps equals the configuration after $t$ steps: the same state, the same writable head position, the same symbol in every cell of the writable tape, and the same position of every read-only head. In particular the outcome after $T$ steps equals the outcome after $t$ steps, so the outcome is the same at the first time the flag is true and at every later time.

## Proof outline

From a state whose flag is true the transition returns that same state, the move that writes the scanned symbol at the writable head with displacement $0$, and displacement $0$ for every read-only head. Writing the scanned symbol back changes the contents of no cell, and a zero displacement leaves every head where it was, so the configuration after one further step is the configuration it started from, and its state again has flag true. Induction on $T-t$ gives the claim for every $T\ge t$, and the outcome depends on the configuration only through its state.

## Depends on

- The deterministic one-writable-tape source machine, its symbol oracle, its halting flag and its outcome, as described above.

## Proof depends on

- Induction on the number of steps after the halting time.

## Sources

- OpenAI, [the source machine, its transition and its outcome](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L150-L199).
