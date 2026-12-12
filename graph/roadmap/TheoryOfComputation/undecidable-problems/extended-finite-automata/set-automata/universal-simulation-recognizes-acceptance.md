# Universal simulation recognizes Turing-machine acceptance

Let $A_{\mathrm{TM}}$ be the language of encodings $\langle M,w\rangle$ for which $M$ is a deterministic one-tape Turing machine and $w$ is an input word accepted by $M$. There is a single Turing machine $U$ recognizing $A_{\mathrm{TM}}$: the description of $M$ and the word $w$ are both part of the input to $U$. A string that does not encode such a pair is not in the language.

## Proof idea

On a valid pair, $U$ starts with the initial configuration of $M$ on $w$ and simulates its steps using the encoded transition table. It accepts when $M$ enters its accepting state and rejects when $M$ enters its rejecting state. If $M$ never halts, the simulation continues forever. Thus $U$ recognizes acceptance; it is not required to decide it.

## Depends on

- [Configurations of a one-tape Turing recognizer](configurations-of-a-turing-recognizer.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, 2006, §4.2, p. 174: the construction of the universal machine $U$ recognizing $A_{\mathrm{TM}}$ immediately after the statement of Theorem 4.11; §3.1, Definition 3.3 for the machine model.
