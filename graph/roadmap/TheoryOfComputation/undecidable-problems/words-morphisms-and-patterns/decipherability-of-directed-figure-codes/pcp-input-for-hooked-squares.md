# The Post correspondence input for the hooked-square reduction

Moczurad takes pairs $(x_i,y_i)$ of nonempty words over a finite alphabet, with $x_i\ne y_i$ for every index. A solution uses at least two indices, with repetitions allowed. Post's original correspondence decision problem takes pairs of nonempty binary words and asks for a nonempty solution.

## Expansion

Supply the undecidability input with the exact word and index restrictions used by the hooked-square construction. Post's proof specifies the first and last pairs of a solution in the discussion of equation (9), before recoding the instance over two letters in equation (10).

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), §4.2, p. 19, statement of the Post correspondence problem.
- Emil L. Post, [“A variant of a recursively unsolvable problem”](https://cburdine.github.io/files/Post_Correspondence_Paper_1946.pdf), *Bulletin of the American Mathematical Society* 52 (1946), 264–268, equations (1), (9) and (10).
