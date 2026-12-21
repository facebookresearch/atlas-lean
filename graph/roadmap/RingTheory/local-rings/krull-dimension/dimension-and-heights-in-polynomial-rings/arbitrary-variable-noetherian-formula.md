# Dimension over a Noetherian base with an arbitrary set of variables

Let $R$ be a commutative Noetherian ring with identity and $I$ a set. Write $c(I)$ for its number of elements if it is finite, and put $c(I)=+\infty$ if it is infinite. Then the polynomial ring in the variables indexed by $I$ has Krull dimension

$$\dim R[X_i\mid i\in I]=\dim R+c(I).$$

Thus the empty index set contributes zero. If $R$ is the zero ring, the dimension is $-\infty$ regardless of $I$: in this convention $-\infty+c=-\infty$ even for $c=+\infty$. For nonzero $R$, an infinite index set gives dimension $+\infty$, not a distinction between different infinite cardinalities.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (21.18), p. 128, solution p. 232, for one indeterminate over a Noetherian ring.
- Andrew Snowden, [*Infinite-dimensional methods in commutative algebra*](https://pages.uoregon.edu/belias/WARTHOG/infcomm/LectureNotes/warthog.pdf), 8 July 2022, Lecture 5, Example 5.1, p. 17, and Exercise 5.2, p. 19, for finite-variable dimensions and the infinite-variable case over a field, respectively. The pinned equality treats every index set over a Noetherian ring, including the zero ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.ringKrullDim_of_isNoetherianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L136 "MvPolynomial.ringKrullDim_of_isNoetherianRing").
