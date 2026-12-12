# A sofic sunny-side-up makes the seeded and unseeded domino problems equivalent

On a labelled graph with a distinguished vertex whose automorphism orbit is finite, soficity of the sunny-side-up at
that vertex reduces each of the seeded and the unseeded domino problem to the other.

Let $\Gamma$ be an $A$-labelled graph and $v$ a vertex of $\Gamma$ whose orbit under the automorphism group of
$\Gamma$ is finite, with the
[domino problem, the seeded domino problem and the sunny-side-up](domino-problem-on-schreier-graphs.md) as defined
there.

**Lemma (Bartholdi).** If the sunny-side-up $S_v$ is sofic on $\Gamma$, then the seeded and the unseeded domino
problems on $\Gamma$ are reducible to each other: each is decidable exactly when the other is.

## Proof sketch

The reduction from the unseeded to the seeded problem needs no hypothesis, since an unseeded instance is settled by
the finitely many seeded instances obtained by fixing the color at $v$; soficity is what gives the other direction,
by combining a seeded instance with a tileset whose tilings project onto $S_v$.

## Depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Lemma 2.3 with its proof, in Section 2.1.
