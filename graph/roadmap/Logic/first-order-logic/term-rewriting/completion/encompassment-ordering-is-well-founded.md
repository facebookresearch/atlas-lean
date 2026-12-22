# Strict encompassment of finite terms is well-founded

For finite ranked terms $s,t$ with variables, say that $s$ **encompasses** $t$ if $s|_p=t\sigma$ for some position $p$ in $s$ and some simultaneous substitution $\sigma$ of terms for variables. Thus a **subterm of $s$** is an instance of $t$; the root is an allowed position. Define strict encompassment by $s\mathrel{\triangleright}t$ if $s$ encompasses $t$ but $t$ does not encompass $s$. This strict relation is transitive, irreflexive and well-founded: there is no infinite chain $s_0\mathrel{\triangleright}s_1\mathrel{\triangleright}\cdots$.

## Proof sketch

Waldmann states Lemma 4.32 without proof. Here is a size argument. Encompassment is reflexive by the root position and identity substitution. For transitivity, follow the two positions successively and compose the substitutions: if $s|_p=t\sigma$ and $t|_q=u\tau$, the original position $q$ is still present in $t\sigma$, with subterm $(u\tau)\sigma$. The strict part of this preorder is therefore transitive and irreflexive.

Write $|s|$ for the total number of nodes, including variables, and $v(s)$ for the number of **distinct** variables in $s$. Substitution never decreases node count, so encompassment gives $|s|\ge |t|$. If the sizes are equal, the position must be the root: a proper subterm has fewer nodes. Every variable occurring in $t$ has a one-node image under $\sigma$, either a variable or a constant. The distinct variables of $s$ are precisely the variable images of those in $t$. A constant image or a collision of two variable images therefore gives $v(s)<v(t)$. If the counts are equal, the images instead give a bijection between the finite variable supports. Its inverse, extended by the identity off the support of $s$, makes $t$ an instance of $s$, so the comparison is not strict. Consequently, at equal size a strict step from $s$ to $t$ has $v(s)<v(t)$.

The pair $(|s|,\,|s|-v(s))$ thus decreases lexicographically along each strict step. In an infinite descending sequence the natural-number first coordinate would eventually be constant and the second would then decrease forever, which is impossible.

## Expansion

Statement prerequisites:

- [Ranked first-order terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [A strict part and its corresponding non-strict comparison](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

Proof prerequisites:

- [Well-ordering of the natural numbers, applied successively to two measures](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.6, p. 124, definition and Lemma 4.32. Positions and substitutions are described in §3.1, pp. 47–48; the size proof above is supplied separately, not attributed to the notes.
