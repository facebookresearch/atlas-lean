# LinWordEq block compression separates equal old letters

In a phase of LinWordEq, let $\Gamma$ be its starting equation alphabet, let $S$ be a solution before block compression and make the block-compression guesses that agree with $S$. If $U' = V'$ is the resulting equation and $S'$ is the corresponding solution, the word $S'(U')$ has no factor $aa$ with $a \in \Gamma$.

Indeed, the whole solution word undergoes block compression. Each maximal run of an old letter of length at least two is replaced by a fresh letter outside $\Gamma$, and the singleton runs that remain cannot make two equal old letters adjacent. The property persists in the rest of the phase: replacing two letters by one fresh letter cannot make previously separated old letters adjacent. The assertion concerns equal **old** letters, not equal fresh letters.

## Depends on

- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 2, Lemmas 1 and 4 (pp. 95:3–95:4).
