# Endomorphisms of a Lubin–Tate formal group law

Let $K$ be a non-archimedean local field with ring of integers $A$ and uniformizer $\pi$, let $f$ be in the set
$\mathcal{F}_\pi$ of power series $f \in A[[X]]$ with $f(X) = \pi X + (\text{terms of degree} \ge 2)$ and
$f(X) \equiv X^q \pmod{\pi}$, where $q$ is the number of elements of the residue field, and let $F_f$ be its
[Lubin–Tate formal group law](lubin-tate-formal-group-laws.md). For each $a \in A$ there is a unique power
series $[a]_f \in A[[T]]$ with $[a]_f(T) = aT + (\text{terms of degree} \ge 2)$ and $f \circ [a]_f = [a]_f \circ f$,
and it is an endomorphism of $F_f$. The map $a \mapsto [a]_f$ is an injective ring homomorphism
$A \to \operatorname{End}(F_f)$, where $\operatorname{End}(F_f)$ has the addition
$(u, v) \mapsto F_f(u(T), v(T))$ and composition as multiplication.

## Proof

Milne's proof (Proposition I.2.14, Proposition I.2.15 and Corollary I.2.17). For $f, g \in \mathcal{F}_\pi$ and
$a \in A$, the case $n = 1$, $\phi_1 = aT$ of the lemma in the proof of the
[Lubin–Tate formal group laws](lubin-tate-formal-group-laws.md) gives a unique $[a]_{g,f} \in A[[T]]$ with
linear part $aT$ and $g \circ [a]_{g,f} = [a]_{g,f} \circ f$. It is a homomorphism $F_f \to F_g$: both
$[a]_{g,f}(F_f(X, Y))$ and $F_g([a]_{g,f}(X), [a]_{g,f}(Y))$ have linear part $aX + aY$ and satisfy the
identity of that lemma with $\phi_1 = aX + aY$, so they are equal. For $a, b \in A$,
$[a + b]_{g,f} = F_g([a]_{g,f}, [b]_{g,f})$ and $[ab]_{h,f} = [a]_{h,g} \circ [b]_{g,f}$, because in each case the right side
satisfies the conditions characterizing the left side. Take $[a]_f = [a]_{f,f}$. Since $[1]_f = T$, these
identities make $a \mapsto [a]_f$ a ring homomorphism, and it is injective because $a$ is the linear
coefficient of $[a]_f$.

## Depends on

- [Lubin–Tate formal group laws](lubin-tate-formal-group-laws.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Lemma I.2.8 (the ring $\operatorname{End}(F)$, p. 31);
  Proposition I.2.14 and Proposition I.2.15 with their proofs, Corollary I.2.16 and Corollary I.2.17 with its
  proof (p. 34).

## Remarks

See also on main: [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](../../algebraic-number-theory/galois-representations/p-adic-hodge-theory/period-rings/lubin-tate-formal-groups.md).
