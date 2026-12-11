# Extending a fixed sequence and integrating a derivation

Let $k$ be commutative and $A$ a commutative $k$-algebra. An $n$-integral of a Hasse–Schmidt sequence of length $m\leq n$ is a length-$n$ sequence whose truncation through $m$ is the given one. Here positive finite lengths and infinite length are allowed. For a $k$-derivation $\delta:A\to A$, being $n$-integrable means that $(\mathrm{id}_A,\delta)$ has an $n$-integral; thus the positive-degree component prescribed in advance is just $D_1=\delta$. Write $\operatorname{IDer}_k(A;n)$ for these first components. Unqualified integrability means existence of an infinite integral.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Module of Kähler differentials](../../differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md), for ordinary relative derivations.

## Proof depends on

None; this is a definition.

## Expansion

Represent the truncation equality for every prescribed component. For an ordinary derivation the input has length one; a separately chosen longer sequence imposes additional constraints.

## Related results

- [A relative derivation with values in a semimodule](https://github.com/facebookresearch/atlas-lean/blob/2f7d547e71644717aa39fdd977b581a5c80da18c/graph/roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), for the ordinary relative derivation.
- [Local nilpotence of a derivation](https://github.com/facebookresearch/atlas-lean/blob/b48341a96c02b99f18ea4db662d8a03510382586/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md), a different condition on iterating an ordinary derivation.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Definition 1.2, p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
