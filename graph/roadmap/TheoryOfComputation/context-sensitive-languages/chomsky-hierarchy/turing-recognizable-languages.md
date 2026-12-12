# Turing-recognizable languages

Let $\Sigma$ be a finite alphabet. A language $L\subseteq\Sigma^*$ is *Turing-recognizable* if there is a Turing machine $M$ such that, for every word $w\in\Sigma^*$, $M$ accepts $w$ if and only if $w\in L$. There is no requirement that $M$ halt on words outside $L$. Lecture 19 uses “recursively enumerable” for this class of languages.

## Depends on

- [Acceptance of a word by a Turing machine](turing-machine-word-acceptance.md)

## Proof depends on

None (definition of recognizability).

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 13, Definition 4, p. 6](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes13.pdf#page=6), and [Lecture 15, §2, p. 3 and Theorem 6, p. 6](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes15.pdf#page=3) (recognizability and its equivalence to recursive enumerability).
