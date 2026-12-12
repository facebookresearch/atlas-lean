# Local divisor of a monoid

Let $M$ be a monoid and $c \in M$. Each element of $cM \cap Mc$ can be written both as $mc$ and as $cn$ with $m, n \in M$, and

$$mc \circ cn = mcn \qquad (m, n \in M)$$

defines an operation on $cM \cap Mc$ that does not depend on these choices: if $m'c = mc$ and $cn' = cn$, then $m'cn' = mcn' = mcn$. With it, $(cM \cap Mc, \circ)$ is a monoid with identity $c$. The *local divisor of $M$ at $c$* is its submonoid

$$M_c = (cMc \cup \{c\}, \circ, c).$$

When $c$ is idempotent, $cMc = cM \cap Mc$ and $\circ$ is the product of $M$ on it.

If $(X, M)$ is a [transformation monoid](transformation-monoids-and-strong-division.md), $M_c$ acts on the right of $Xc = \{x \cdot c : x \in X\}$ by

$$(x \cdot c) \circ cm = x \cdot cm = (x \cdot c) \cdot m \qquad (x \in X,\ cm \in M_c),$$

and the transformation monoid $(Xc, M_c)$ is the *local divisor of $(X, M)$ at $c$*.

## Depends on

- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Section 2.5 (the operation $\circ$, the local divisor $M_c$, the idempotent case, and the action of $M_c$ on $Xc$).
