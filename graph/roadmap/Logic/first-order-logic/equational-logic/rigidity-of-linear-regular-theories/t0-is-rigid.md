# T₀ is rigid

The theory [$T_0$](the-theory-t0.md), whose language has the three binary function symbols $l$, $r$ and $m$ and whose only axiom is $l(x_1, x_2) = r(x_2, x_1)$, is a [rigid](rigid-equational-theories.md) equational theory.

## Remarks

The source states: "Lemma 3.2. $T_0$ is a rigid theory." with the proof "The theory $T_0$ is equivalent (in fact isomorphic) to a theory that has two binary function symbols and no equations. Thus it contains no non-trivial equations. In particular it is rigid." (p. 4).

## Depends on

- [The theory T₀ with the axiom l(x₁, x₂) = r(x₂, x₁)](the-theory-t0.md)
- [Rigid equational theories](rigid-equational-theories.md)

## Proof depends on

- [An equational theory with linear-regular axioms is linear-regular](linear-regular-axioms-give-a-linear-regular-theory.md)
- [Interpretations of equational theories](interpretations-of-equational-theories.md)
- [Equational derivability is replacement of equals](../equational-derivability-is-replacement-of-equals.md)

## Expansion

The source's proof (p. 4) passes through an isomorphism of $T_0$ with the theory that has two binary function symbols and no equations, and through the invariance of rigidity under isomorphism, which the source claims without proof: "The definitions of both linear-regular and rigid theories are such to make sure that if a theory is isomorphic to a linear-regular (rigid) theory then it is also linear-regular (rigid)." (p. 2). No page states these steps, and neither the source nor its reference [SZ] defines isomorphisms of equational theories beyond the identification of interpretations that interpret every function symbol by provably equal terms (p. 2). A complete expansion adds pages, each resting on a source that settles it, for:

- isomorphisms of equational theories: interpretations with inverse interpretations up to that identification, with the composition of interpretations;
- the invariance of rigidity under isomorphism (p. 2);
- the isomorphism of $T_0$ with the theory that has two binary function symbols and no axioms (p. 4);
- the rigidity of that theory, whose consequences are the equations $s = s$ only.

Leads: S. Szawiel and M. Zawadowski, "Theories of analytic monads", *Mathematical Structures in Computer Science* 24(6), 2014, article e240604, doi:10.1017/S0960129513000868, read as [arXiv:1204.2703v2](https://arxiv.org/abs/1204.2703v2), Section 2, pp. 4–5 (equational theories, interpretations and the category they form); and a direct argument through an interpretation of $T_0$ in the theory without axioms, which carries the consequences of $T_0$ to consequences of that theory.

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.2 with its proof, p. 4.
