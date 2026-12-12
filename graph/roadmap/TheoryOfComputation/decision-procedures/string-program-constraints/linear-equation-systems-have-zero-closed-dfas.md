# Solution sets of linear equation systems are recognised by zero-closed DFAs

For every system of linear equations $A \cdot \boldsymbol{x} = \boldsymbol{b}$ over the natural numbers, with $A$ or $\boldsymbol{b}$ not zero, there is a deterministic finite automaton, possibly with a partial transition function and with at most $2^m \cdot \max\{\|A\|_{1,\infty}, \|\boldsymbol{b}\|_\infty\}^m$ states, whose zero-closed language consists of the binary encodings of its solutions.

Let $A \in \mathbb{Z}^{m \times d}$ and $\boldsymbol{b} \in \mathbb{Z}^m$, not both zero, let $\|A\|_{1,\infty}$ be the maximum, over the rows of $A$, of the sum of the absolute values of the entries of the row, and let $\|\boldsymbol{b}\|_\infty$ be the largest absolute value of an entry of $\boldsymbol{b}$. Let $\Phi \equiv A \cdot \boldsymbol{x} = \boldsymbol{b}$ and let $[\![\Phi]\!] \subseteq \mathbb{N}^d$ be its set of solutions in the natural numbers. Then there is a deterministic finite automaton $V$ over the alphabet $\{0, 1\}^d$, whose transition function may be partial, with at most $2^m \cdot \max\{\|A\|_{1,\infty}, \|\boldsymbol{b}\|_\infty\}^m$ states such that $L(V)$ is zero closed and $[\![L(V)]\!] = [\![\Phi]\!]$, with $[\![\cdot]\!]$ and zero closure as defined for [generalised Semënov arithmetic](generalised-semenov-arithmetic.md).

*Where this differs from the source's statement.* The source states the lemma for a deterministic finite automaton, without saying that its transition function may be partial and for every $A$ and $\boldsymbol{b}$, the zero system included. This page adds both qualifications.

## Depends on

- [Generalised Semënov arithmetic](generalised-semenov-arithmetic.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "It is well known that the sets of solutions of systems of linear equations $A \cdot \boldsymbol{x} = \boldsymbol{b}$, where $\boldsymbol{x}, \boldsymbol{b} \in \mathbb{Z}$ can be represented by a regular language and are hence definable via an LAVASS." (Section 3). They give the lemma as "Lemma 4 ([14], see also [9, Eqn. (1)])", where their reference [14] is P. Wolper and B. Boigelot, "On the construction of automata from linear arithmetic constraints" (TACAS 2000) and [9] is F. Guépin, C. Haase and J. Worrell, "On the existential theories of Büchi arithmetic and linear p-adic fields" (LICS 2019); the source cites these for the lemma and does not prove it.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 2.1 (the norms), Section 3, Lemma 4. The paper is the source of the statement, not of its proof: it credits the lemma to P. Wolper and B. Boigelot (TACAS 2000) and to F. Guépin, C. Haase and J. Worrell (LICS 2019, Equation (1)), where the proof is.
