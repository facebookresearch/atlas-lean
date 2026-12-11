# Nowhere dense classes are stable

Let $\mathcal C$ be a class of coloured digraphs of a fixed relational signature of arity at most two. If its underlying graphs form a nowhere dense class, then $\mathcal C$ is stable. In particular every nowhere dense class of simple undirected graphs is stable. No closure under subgraphs is needed in this direction.

## Proof

For ordinary graphs, nowhere density gives superflatness, and the class version of the Podewski–Ziegler theorem gives stability. For coloured digraphs, fix a proposed order-property formula. It mentions only finitely many symbols. Forget the other symbols: the underlying graphs can only lose edges, so they remain superflat. The finite-signature reducts have a uniform interpretation in a superflat class of ordinary graphs. An order pattern in the reducts would give the same pattern for the translated formula in that stable graph class (an interpretation parameter can be included in each parameter tuple). Thus the proposed formula cannot have the order property.

## Remarks

In particular, arbitrary unary vertex colours do not change the underlying graphs. A nowhere dense graph class therefore stays stable under such colourings.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Monotone classes of coloured digraphs](monotone-classes.md)
- [Stability and dependence for classes of structures](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Nowhere density is equivalent to superflatness](nowhere-dense-iff-superflat.md)
- [From one superflat graph to a stable class](superflat-classes-are-stable.md)
- [Interpreting coloured digraphs in undirected graphs](interpreting-coloured-digraphs.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Remark 2; §3, Remark 3 and Lemma 5; §4, Lemma 6 and Theorem 7.
