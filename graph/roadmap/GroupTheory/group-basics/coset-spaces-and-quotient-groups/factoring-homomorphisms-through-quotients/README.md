# Factoring homomorphisms through quotients

Let $N$ be a normal subgroup of a group $G$, let $M$ be a monoid, and let $f:G\to M$ preserve multiplication and the identity. If $f(n)=1$ for every $n\in N$, the induced homomorphism $G/N\to M$ takes the class of $g$ to $f(g)$.

## Idea

The identity coset is the first place to look when a map is to descend to a quotient: every representative of that coset must be sent to the identity. This explains why the kernel enters the construction.

## Statements

- [Inducing a homomorphism on a quotient group](inducing-a-homomorphism-on-a-quotient-group.md) — `QuotientGroup.lift`.
- [Kernel of an induced map of additive quotients](kernel-of-an-induced-map-of-additive-quotients.md): describes which classes map to zero in the target quotient.
- [Factoring through the kernel gives an injection](factoring-through-the-kernel-gives-an-injection.md) — specialises the factorisation to the full kernel of a group homomorphism and shows the induced map is injective.
- [Quotient by the kernel from a choice of lifts](quotient-by-the-kernel-from-a-section.md): the inverse of the induced isomorphism when a section of the original map is given.
- [When a coset space is nontrivial](when-a-coset-space-is-nontrivial.md): detects whether the quotient has more than one element, even without a group structure on the cosets.
