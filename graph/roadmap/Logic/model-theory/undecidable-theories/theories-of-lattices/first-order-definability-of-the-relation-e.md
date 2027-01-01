# The relation E is first-order definable at join irreducible elements

Let $t$ be a join irreducible element of a free lattice $\mathbf F$, that is, an element that is not a proper join. For every $u\in\mathbf F$, $t\mathrel{E}u$ holds if and only if there is $v\in\mathbf F$ such that:

1. $t\le u\vee v$;
2. $t\not\le u$ and $t\not\le v$;
3. $t\not\le r\vee s\vee v$ for all $r,s\in\mathbf F$ with $r < u$ and $s < u$;
4. $y\vee z=u\vee v$ for all $y,z\in\mathbf F$ with $t\le y\vee z\le u\vee v$, $t\not\le y$ and $t\not\le z$.

There is a first-order formula $\varepsilon(t,u)$ of $\{\le\}$, the same for every free lattice, such that $\mathbf F\models\varepsilon(t,u)$ if and only if $t\mathrel{E}u$, for all $u$ and all join irreducible $t$.

## Depends on

- [Free lattices](free-lattices.md)
- [Join covers and the relation E](join-covers-and-the-relation-e.md)
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — proper joins
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md) — first-order languages and sentences
- [A set presented by a formula with named parameters](../../first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md) — formulas with free variables and the assignments that satisfy them, here with no parameters

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the characterization by conditions 1–4 needs. The source states the characterization without proof (Section 3, p. 3).

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 3, p. 3, the conditions (i)–(iv) after the definition of $E$.
