# Support of a set of one-variable formulas in a complete theory

Let $L$ be a first-order language with equality, $T$ a [complete $L$-theory](complete-first-order-theory.md), and $\Phi(x)$ a [partial $1$-type](realizing-and-omitting-a-partial-type.md) in $L$ in a single free variable $x$.

An $L$-formula $\psi(x)$ with free variables contained in $\{x\}$ is a *support* of $\Phi$ in $T$ if the semantic consequences of $T$ include $\exists x\, \psi(x)$ and $\forall x\, (\psi(x) \to \varphi(x))$ for every $\varphi \in \Phi$:

$$
T \models \exists x\, \psi(x)
\qquad\text{and}\qquad
\forall \varphi \in \Phi,\quad T \models \forall x\, (\psi(x) \to \varphi(x)).
$$

When $T$ is deductively closed (such as the [complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md) $\operatorname{Th}(M)$), membership in $T$ coincides with semantic consequence from $T$.

In the source's wording, every formula in $\Phi$ and the support $\psi$ has $x$ as its sole free variable; allowing formulas whose free variables are contained in $\{x\}$ covers sentences as well (a sentence $\sigma$ has the same truth set on any nonempty structure as $\sigma \land (x = x)$). For the degenerate case $\Phi = \emptyset$, the formula $x = x$ is a support of $\Phi$ in every complete theory $T$.

## Depends on

- [Complete first-order theory](complete-first-order-theory.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Realizing and omitting a partial type](realizing-and-omitting-a-partial-type.md)

## Proof depends on

None.

## Sources

- W. Hodges and T. Scanlon, *First-order model theory*, Stanford Encyclopedia of Philosophy, substantive revision 25 January 2024, §3.4 "The omitting types theorem", <https://plato.stanford.edu/entries/modeltheory-fo/>.
