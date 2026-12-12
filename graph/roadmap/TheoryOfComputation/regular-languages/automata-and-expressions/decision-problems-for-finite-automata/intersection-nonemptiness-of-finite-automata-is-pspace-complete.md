# Intersection nonemptiness of deterministic finite automata is PSPACE-complete

Deciding whether finitely many given deterministic finite automata over a common alphabet accept a common word is complete for PSPACE under log-space many-one reductions (Kozen).

The *finite automaton intersection problem* INT is: given a finite alphabet $\Sigma$, a number $k \ge 1$ and deterministic finite automata $F_1, \dots, F_k$ over $\Sigma$, all part of the input, decide whether

$$\bigcap_{i=1}^{k} L(F_i) \neq \varnothing,$$

that is, whether some word $x \in \Sigma^*$, the empty word included, is accepted by every $F_i$. Then INT is in [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md), and every decision problem in PSPACE is [log-space many-one reducible](../../../complexity-classes/time-and-space-complexity-classes/log-space-red.md) to INT.

## Depends on

- [Encoded DFA](../../../decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../decision-procedures/encoded-finite-automata/language.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Log-space many-one reductions](../../../complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Savitch theorem](../../../complexity-classes/savitch.md)

## Expansion

Membership: place a marker on the start state of each $F_i$, guess $x$ letter by letter and move each marker by the transitions of its automaton, and accept if at some point every marker sits on a final state. This uses nondeterministic linear space, and Savitch's theorem gives PSPACE.

Hardness: for a deterministic single-tape Turing machine $M$ with polynomial space bound $p$ and an input $x$, Kozen writes a valid computation of $M$ on $x$ as a word $\#\mathrm{ID}_0\#\mathrm{ID}_1\#\cdots\#\mathrm{ID}_m\#\#$ of instantaneous descriptions padded to length $p(|x|)$. He builds $2p(|x|) - 3$ deterministic automata: for each $1 \le i \le p(|x|) - 2$, one automaton checks that every odd-indexed description follows from the previous one at positions $i, i+1, i+2$, and another does the same for the even-indexed ones; one more checks that $\mathrm{ID}_0$ is the start configuration on $x$ and the last description is accepting. Their intersection is the singleton of the valid computation if $M$ accepts $x$ and empty otherwise, and Kozen states that the construction can be carried out in space $\log(p(|x|) + |M|)$, where $|M|$ is the length of a standard encoding of $M$.

## Sources

- Dexter Kozen, "Lower bounds for natural proof systems", 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 254–266, doi:[10.1109/SFCS.1977.16](https://doi.org/10.1109/SFCS.1977.16); read in the author's scanned copy of the proceedings pages, <https://www.cs.cornell.edu/~kozen/Papers/LowerBounds.pdf>: Section 3.2, Definition 3.2.2 (the problem INT) and Lemma 3.2.3 (INT is $\le_{\log}$-complete for PSPACE) with its proof, pp. 261–262.
