# Classifying equiprojective polyhedra with a fixed number of sides

**Question as posed (TOPP 76).** For a given integer $k\ge3$, identify or construct all $k$-equiprojective convex polyhedra. The common side count refers to orthogonal projections in directions not parallel to any facet plane.

Known results are of two kinds, constructions and recognition; an answer also needs exhaustiveness.

- **Constructions.** For every $k\ge5$ the $(k-2)$-gonal prism is $k$-equiprojective, since [an $n$-gonal prism is $(n+2)$-equiprojective](prism-shadow-side-count.md); [generalized zonohedra are equiprojective](generalized-zonohedra-are-equiprojective.md); and a cube, which [has six sides in every admissible projection](six-sided-generic-projections-of-a-cube.md), is a $6$-equiprojective example.
- [Three-dimensional zonotopes](zonotope-projections/zonotope-equiprojectivity.md): a zonotope with $r$ distinct generator directions gives $2r$ sides.
- **Recognition.** [Characterizing equiprojectivity by compensating pairs](equiprojectivity-criterion-proof/equiprojectivity-by-compensating-pairs-theorem.md) decides whether a given polyhedron is equiprojective, but deciding membership one polyhedron at a time is not a classification.

Exhaustiveness is what remains. Status (TOPP 76, entry revised 11 February 2011, read 12 December 2026): the problem is open, and the partial results listed there are the characterization of Hasan and Lubiw together with three claims of the preprint *Some New Equiprojective Polyhedra* (Hasan, Hossain, López-Ortiz, Nusrat, Quader and Rahman, [arXiv:1009.2252v1](https://arxiv.org/abs/1009.2252v1) of 12 September 2010) — that every equiprojective polyhedron has a pair of parallel faces (its Lemma 1), and that there is no $3$- or $4$-equiprojective polyhedron and every $5$-equiprojective one is of triangular-prism type (its Theorem 2; a statement about the combinatorial type, not up to congruence). The question asks, for a given $k$, for a family of $k$-equiprojective polyhedra together with a proof that it leaves none out.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](k-equiprojective-convex-polyhedra.md), including which projection directions are admissible.

## Proof depends on

- The question does not assume an answer.

## Expansion

Break the partial results out, each once a settling source for it has been read: that every equiprojective polyhedron has a pair of parallel faces, that there is no $3$- or $4$-equiprojective polyhedron, and that every $5$-equiprojective one is of triangular-prism type. The conference paper the prism page cites — M. Hasan, M. M. Hossain, S. Nusrat and A. López-Ortiz, *Smallest and some new equiprojective polyhedra*, 11th International Conference on Computer and Information Technology (ICCIT 2008), 459–464, <https://doi.org/10.1109/ICCITECHN.2008.4803063> — is the likely source, if it covers the claims.

## Sources

- [The Open Problems Project, problem 76](https://topp.openproblem.net/p76) (the question, its origin with Shephard, and the partial results reported there).
- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; read in the authors' CCCG 2003 version, whose numbering these locators follow and whose published numbering and text were not checked: §1, which separates recognizing equiprojectivity from generating the whole class.
- M. Hasan, M. M. Hossain, A. López-Ortiz, S. Nusrat, S. A. Quader and N. Rahman, *Some New Equiprojective Polyhedra*, [arXiv:1009.2252v1](https://arxiv.org/abs/1009.2252v1) of 12 September 2010: Lemma 1 and Theorem 2.
