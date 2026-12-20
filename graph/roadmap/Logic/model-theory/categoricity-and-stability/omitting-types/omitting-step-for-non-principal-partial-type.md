# One-step omitting lemma for a non-principal partial type

Let $L$ be a first-order language with equality, $C$ a set of fresh constant symbols disjoint from $L$, and $L(C)$ the expansion of $L$ by $C$. Let $T$ be an $L$-theory (not necessarily complete), $S$ a finite set of $L(C)$-sentences such that $T \cup S$ is satisfiable, $n \in \mathbb{N}$, $\bar{c} = (c_1, \dots, c_n) \in C^n$ a tuple of constants from $C$ (whose entries need not be pairwise distinct), and $\Phi(\bar{x})$ a [partial $n$-type](realizing-and-omitting-a-partial-type.md) in $L$ that is not [principal over $T$](principal-partial-type.md).

Then there exists a formula $\varphi(\bar{x}) \in \Phi$ such that the $L(C)$-theory

$$
T \cup S \cup \{\neg \varphi(\bar{c})\}
$$

is satisfiable.

The statement requires no countability assumption on $L$ or $C$ and allows the degenerate cases $S = \emptyset$, $n = 0$, repeated constants in $\bar{c}$, and $\Phi$ unsatisfiable with $T$. Because $T \cup S$ is satisfiable, $T$ is satisfiable, so the hypothesis that $\Phi$ is non-principal over $T$ excludes $\Phi = \emptyset$.

## Depends on

- [Realizing and omitting a partial type](realizing-and-omitting-a-partial-type.md)
- [Principal (isolated) partial type over a theory](principal-partial-type.md)

## Proof depends on

None.

## Sources

- University of Oxford, [*C1.1: Model Theory*](https://courses.maths.ox.ac.uk/pluginfile.php/95259/mod_resource/content/1/MT.pdf), 24 October 2021, §2, Claim in the proof of Theorem 2.19, pp. 20–21 (stated for an $n$-tuple of constants from $C$; the proof there writes $\bar{c}_m$ without explicitly separating repeated entries).
- B. van den Berg, [*Model Theory 2015/2016*, Chapter 8 (`syllabus_week_6.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf), University of Amsterdam, Spring 2016, §2, proof of Theorem 8.6, pp. 8–9 (the $n = 1$ case for an arbitrary consistent theory $T$).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.1, proof of Theorem 4.1.6, p. 20 (the $n = 1$ case for a consistent theory $T$, noting the $n$-variable case is analogous).
- P. Mayr, [*Math 6000: Model Theory*, Lecture 21 (`mt21.pdf`)](https://math.colorado.edu/~mayr/teaching/math6000spring26/mt21.pdf), University of Colorado Boulder, Spring 2026, p. 4, step $2i + 2$ (for an $n$-tuple of constants from $C$ and a satisfiable theory $T$).
