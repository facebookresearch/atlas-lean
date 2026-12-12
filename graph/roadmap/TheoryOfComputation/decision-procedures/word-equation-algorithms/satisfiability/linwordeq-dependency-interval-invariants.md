# LinWordEq dependency intervals preserve order and substrings

The dependency intervals in Jeż's analysis of LinWordEq are intervals in the **input** equation. Lemma 7 and Claim 8 state that they remain ordered along the current equation and support consistent encodings at occurrences with the same input substring.

First delete from the input the variables whose value is empty, so that every remaining variable stands for a nonempty word. Write the result as a word $W_0$ by concatenating the two sides, each bracketed by end markers. A current position $p$, including a variable or a marker, carries an interval $D(p)$ of input positions, initially its original singleton. The markers are not compressed. A letter popped from a variable inherits the interval of that occurrence of the variable. Before pair compression, extend the interval of a position with a left-class letter by the interval of its right neighbor, and symmetrically extend a right-class letter by its left neighbor; do the updates within each class in parallel. A neighbor can be a variable or a marker. Before block compression, give the positions of each maximal old-letter block, including singleton blocks, the union of their intervals and those of the two immediate neighbors. The source uses an ordinary union only when its result is an interval; it does not specify a separate update for deletion of a variable whose value was already empty. Deleting such a variable later could leave a gap in a union, as in $aXa$ with $X$ empty, and that is why these variables go before $W_0$ is formed. A variable that becomes empty during a phase has popped at least one letter, which keeps its interval. A compressed letter inherits the common interval of the positions it replaces. The updates to intervals are bookkeeping for the proof, not extra symbols stored by the decision algorithm.

Lemma 7 and Claim 8 assert the following invariants. For an input interval $I$, the positions with $D(p)=I$, those with $D(p) \supseteq I$, and those with $D(p) \subseteq I$ are contiguous, allowing the empty set. Along the current equation, both endpoints of $D(p)$ are nondecreasing. If $W_0[I]=W_0[J]$ for two input intervals $I,J$, the current strings at the positions with intervals contained in $I$ and $J$ are identical, and at corresponding positions their dependency intervals cut out identical input substrings. In particular the current positions of exact interval $I$ and of exact interval $J$ carry identical symbol sequences. Thus the input substring and a one-based rank among positions of an exact interval never name two different current symbols, although a symbol may be named in more than one way.

## Depends on

- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 3.1, Lemma 7 and Claim 8 (pp. 95:5–95:7).
