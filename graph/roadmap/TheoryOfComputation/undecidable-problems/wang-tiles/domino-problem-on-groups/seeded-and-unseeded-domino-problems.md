# A sofic sunny-side-up makes the seeded and unseeded domino problems equivalent

On a Schreier graph with a distinguished vertex whose automorphism orbit is finite, soficity of the sunny-side-up
at that vertex reduces each of the seeded and the unseeded domino problem to the other.

Let $\Gamma$ be the [Schreier graph](domino-problem-on-schreier-graphs.md) of a group $G = \langle A \rangle$
acting on a set $X$, with its domino problem and its seeded domino problem as defined there and
[the sunny-side-up](sunny-side-up-and-soficity.md) as defined there, and let $v$ be a vertex whose orbit under the
label-preserving automorphism group of $\Gamma$ is finite. Throughout, as on those two pages, an automorphism of
$\Gamma$ preserves the edge labels.

**Lemma (Bartholdi).** If the sunny-side-up $S_v$ is sofic on $\Gamma$, then the seeded and the unseeded domino
problems on $\Gamma$ are reducible to each other: each is decidable exactly when the other is.

## Proof sketch

The reduction from the unseeded to the seeded problem needs no hypothesis, since an unseeded instance is settled by
the finitely many seeded instances obtained by fixing the color at $v$; soficity is what gives the other direction,
by combining a seeded instance with a tileset whose tilings project onto $S_v$.

## Depends on

- [The sunny-side-up and sofic subshifts on a Schreier graph](sunny-side-up-and-soficity.md)
- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Lemma 2.3 with its proof, in Section 2.1.
