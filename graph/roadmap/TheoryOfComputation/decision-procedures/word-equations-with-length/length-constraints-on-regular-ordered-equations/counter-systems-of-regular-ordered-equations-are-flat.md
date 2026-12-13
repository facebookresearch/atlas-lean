# Counter systems of regular-ordered equations are flat

The counter system of a regular-ordered word equation is flat, each of its simple cycles lowers a single counter, and its cycles and simple paths have length linear and quadratic in the size of the equation.

Let $E$ be a regular-ordered word equation $L = R$, let $|E| = |LR|$, and let $\mathcal C(E)$ be its [counter system](counter-system-of-a-quadratic-word-equation.md). A *simple path* in the control structure of $\mathcal C(E)$ is a path that visits no control state twice. Then:

1. $\mathcal C(E)$ is [flat, and each of its simple cycles is 1-variable-reducing](flat-counter-systems-with-one-variable-reducing-cycles.md);
2. there is a constant $c$, the same for all regular-ordered equations, such that every simple cycle of $\mathcal C(E)$ has length at most $c|E|$ and every simple path in the control structure of $\mathcal C(E)$ has length at most $c|E|^2$.

## Depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Flat counter systems with 1-variable-reducing cycles](flat-counter-systems-with-one-variable-reducing-cycles.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)

## Proof depends on

- [Levi's method preserves regular-orderedness](levi-method-preserves-regular-orderedness.md)

## Proof outline

By the previous lemma every control state is regular-ordered. On a simple cycle every step keeps the length of the equation, so each step is a substitution step (P2)–(P4); erasing and cancelling shorten the equation. Suppose the first step replaces a variable $y$ leading the right side by $\alpha y$. Then $y$ also occurs on the left side, and every later step of the cycle again absorbs the leading symbol of the left side into $y$, as $\mathrm{SUB}_{y,x}$ for a variable $x$ or $\mathrm{DEC}_y$ for a constant. A step of the other kind would produce an equation of the form $x \cdots y \cdots = y \cdots x \cdots$, which is not regular-ordered. So the cycle is 1-variable-reducing. Its equations keep the right side and rotate the left side, $L_i = \mathrm{cyc}^i(u)\, y\, v$, so the cycle has length at most $\max(|L|, |R|) - 1$, and every transition leaving it shortens the equation. Hence each control state lies on at most one simple cycle. In the acyclic graph of strongly connected components each edge shortens the equation, so paths there have at most $|E|$ edges. Combining this with the bound on cycles bounds every simple path quadratically.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (the signature of a counter system and its skeletons) and Lemma 5.6 with its proof.
