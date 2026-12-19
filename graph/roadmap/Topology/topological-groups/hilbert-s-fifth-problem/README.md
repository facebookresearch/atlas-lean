# Hilbert's fifth problem: continuous groups without differentiability

Every topological group that is locally Euclidean is isomorphic to a Lie group: if every point of a topological group $G$ has a neighbourhood homeomorphic to an open subset of some $\mathbb{R}^d$, then $G$ has a structure of smooth manifold, inducing its topology, for which multiplication and inversion are smooth. This was proved by Gleason and by Montgomery and Zippin in 1952.

Hilbert asked how far Lie's concept of continuous groups of transformations can be approached without assuming that the functions defining the group are differentiable, and whether, by introducing suitable new variables and parameters, such a group can always be transformed into one whose defining functions are differentiable (Problem 5, pp. 451–453). The statement above, in which the group itself is a manifold, is the most commonly accepted modern reading. For a group that acts on a manifold, which is closer to Lie's transformation groups, the corresponding statement is the [Hilbert–Smith conjecture](hilbert-smith-conjecture.md), and it is open.

## Idea

Lie studied groups whose elements depend on finitely many real parameters, such as the rotations of space, and assumed that the group law is given by differentiable functions of the parameters. The theorem says that this assumption costs nothing: continuity of the group law, together with the fact that the group looks locally like $\mathbb{R}^d$, forces smoothness in suitable coordinates. The real line shows the idea in the smallest case. A continuous map $f \colon \mathbb{R} \to \mathbb{R}$ with $f(x + y) = f(x) + f(y)$ is linear, although nothing was assumed about derivatives.

The proof looks for one-parameter subgroups. A group has no small subgroups when some neighbourhood of the identity contains no subgroup except the trivial one. Lie groups have this property, and $p$-adic integers and infinite products of circles do not. Gleason and Yamabe showed that a locally compact group with no small subgroups is a Lie group, by building enough one-parameter subgroups to serve as a Lie algebra, and Montgomery and Zippin showed that locally Euclidean groups have no small subgroups.

## Statements

- [Locally Euclidean topological groups are Lie groups](locally-euclidean-groups-are-lie-groups.md)
- [Hilbert–Smith conjecture](hilbert-smith-conjecture.md): the version for groups acting on manifolds, an open question

## In Mathlib

- [Spaces with an atlas of charts in a model space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ChartedSpace.lean#L141 "ChartedSpace")
- [Locally compact spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L327 "LocallyCompactSpace")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 5, pp. 451–453. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. M. Gleason, *Groups without small subgroups*, Ann. of Math. 56 (1952), 193–212.
- D. Montgomery and L. Zippin, *Small subgroups of finite-dimensional groups*, Ann. of Math. 56 (1952), 213–241.
- H. Yamabe, *A generalization of a theorem of Gleason*, Ann. of Math. 58 (1953), 351–365.
- C. T. Yang, *Hilbert's fifth problem and related problems on transformation groups*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 142–146.
- T. Tao, *Hilbert's Fifth Problem and Related Topics*, Graduate Studies in Mathematics 153, Amer. Math. Soc., 2014, Sections 1.1 and 2.7 (read in the author's draft of the book).
