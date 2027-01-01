# Lifts relative to a chosen algebra map

Let $R$ and $A$ be commutative semirings and $B$ a commutative ring,
with unital maps $R\to A\xrightarrow{u}B$ and the composite as the
$R$-algebra structure on $B$. Let $I$ be an ideal of $B$ with $I^2=0$,
let $q:B\to B/I$ be the quotient and let $A$ act on $I$ through $u$.
There is a bijection

$$
\operatorname{Der}_R(A,I)\ \longleftrightarrow
\{v:A\to B\text{ an }R\text{-algebra map}\mid q\circ v=q\circ u\}.
$$

It sends $D$ to $a\mapsto D(a)+u(a)$ and $v$ back to $a\mapsto v(a)-u(a)$
with values in $I$. Here $u$ is part of the data, not a lift whose
existence is asserted.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Derivation/ToSquareZero.lean:47–49,80–84,115–121`, `derivationToSquareZeroEquivLift`.
