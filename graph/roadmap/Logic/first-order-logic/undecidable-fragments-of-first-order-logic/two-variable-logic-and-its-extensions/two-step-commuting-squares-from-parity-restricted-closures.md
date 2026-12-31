# Two-step commuting squares from parity-restricted closures

In [two-variable logic](two-variable-logic-and-its-counting-extension.md), let $[\mathrm{TC}\,\varphi](x,y)$
mean that a finite path from $x$ to $y$ follows the binary relation defined by $\varphi(x,y)$.
For $[\mathrm{DTC}\,\varphi](x,y)$ allow a step only when its target is the unique successor of its
source in that relation. Write $\mathrm{FO}^2(\mathrm{TC})$ and $\mathrm{FO}^2(\mathrm{DTC})$ for
the respective extensions. Only the variables $x,y$ are available, including in closure bodies.

On a nonempty domain let four unary predicates $P_c$, indexed by $c\in\{0,1\}^2$, give each
point exactly one color. Let $h$ flip the first bit and $v$ the second. Require each point to
have an $H$-successor and a $V$-successor, with every $H$-edge changing color by $h$ and every
$V$-edge by $v$. Here $H,V$ are binary relation symbols. For each color $c$ put $o(c)=v(h(c))$
and define the quantifier-free formulas

$$
A_c(x,y)=(P_c(x)\land H(x,y))\lor(P_{h(c)}(x)\land V(x,y)),
$$

$$
B_c(x,y)=(P_c(x)\land V(x,y))\lor(P_{v(c)}(x)\land H(x,y)).
$$

Write $HV$ for one $H$-step followed by one $V$-step, and $VH$ for the other order.
Then $HV=VH$ as relations exactly when the following sentence holds for every color $c$:

$$
\forall x\,\forall y\,\bigl((P_c(x)\land P_{o(c)}(y))\to
([\mathrm{TC}\,A_c](x,y)\leftrightarrow[\mathrm{TC}\,B_c](x,y))\bigr).
$$

The relations $H,V$ are the graphs of commuting total functions exactly when, for every color $c$,

$$
\forall x\,\bigl(P_c(x)\to\exists y\,(P_{o(c)}(y)\land
[\mathrm{DTC}\,A_c](x,y)\land[\mathrm{DTC}\,B_c](x,y))\bigr).
$$

Each test is a conjunction over four colors, not a quantification over a third variable.
The endpoints tested have different colors, so allowing empty paths does not change either test.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md), for the two-variable fragment without counting
- [Formulas of first-order logic with transitive closure](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/transitive-closure-logic-and-nl/tcfo.md), for closure syntax with one source and one target
- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

- [Reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md), for the finite path interpretation with empty paths allowed

## Expansion

Separate the identification of the two-step endpoint sets from the requirement of unique
successors in the deterministic test.

## Sources

- E. Grädel, M. Otto and E. Rosen, "Undecidability results on two-variable logics", *Archive for Mathematical Logic* 38(4–5):313–354, 1999, doi:10.1007/s001530050130 (not read; unverified), for the undecidability result only.
- The two closure tests and their equivalences are derived here.
