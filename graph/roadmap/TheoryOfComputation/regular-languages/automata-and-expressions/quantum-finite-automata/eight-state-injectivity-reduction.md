# The eight-state measure-once injectivity reduction

Bell and Hirvensalo's Theorem 4 states that word injectivity is undecidable for eight-state
measure-once quantum finite automata on a $17$-letter alphabet. The reduction in the proof aims to associate to each instance $(h,g)$ in its nine-letter Claus family a
$17$-letter automaton $\mathcal Q$ with rational transition and projection matrices and a
real algebraic initial unit vector, so that

$$
(h,g)\text{ has a mixed solution}\quad\Longleftrightarrow\quad
\mathcal Q(u)=\mathcal Q(v)\text{ for some distinct input words }u,v.
$$

## Depends on

- [The mixed modification of Post's correspondence problem](mixed-post-correspondence.md)
- [Word injectivity of a measure-once quantum automaton](word-injectivity.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mixed Post correspondence on Claus instances](claus-mixed-post-correspondence.md)
- [Words embed in rational four-dimensional unitary matrices](rational-unitary-word-embedding.md)
- [Three coordinate magnitudes determine a coded quaternion](three-magnitudes-of-a-coded-quaternion.md)
- [Linear independence of the square roots of the first six primes](square-roots-of-the-first-six-primes.md)

## Expansion

Verify that equality of acceptance probabilities for two encoded products forces equality of
both corresponding matrix blocks, for the projection and initial vector in the proof of Theorem 4.
Then verify both directions of the correspondence after reducing the alphabet from $18$ letters to $17$.
The word-injectivity question is over all words, including the empty word.

## Sources

- P. C. Bell and M. Hirvensalo, [“On injectivity of quantum finite automata”](https://doi.org/10.1016/j.jcss.2021.05.002), *J. Comput. System Sci.* 122 (2021), 19–33. [Author version](https://arxiv.org/abs/1907.01471v2), abstract, §3.1, Problem 1 and Theorem 2; §5, Theorem 4, equations (2)–(5) and the final alphabet-reduction paragraph.
