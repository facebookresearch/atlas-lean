# Lubin–Tate formal group laws

Let $K$ be a non-archimedean local field with ring of integers $A$, let $q$ be the number of elements of
its residue field, and let $\pi$ be a uniformizer of $A$. Let $\mathcal{F}_\pi$ be the set of power series
$f \in A[[X]]$ with $f(X) = \pi X + (\text{terms of degree} \ge 2)$ and $f(X) \equiv X^q \pmod{\pi}$. Then for
every $f \in \mathcal{F}_\pi$ there is a unique
[formal group law](../../../RingTheory/formal-power-series/formal-group-law.md) $F_f \in A[[X, Y]]$ that
admits $f$ as an endomorphism, that is, with $f(F_f(X, Y)) = F_f(f(X), f(Y))$, and $F_f$ is
[commutative](../../../RingTheory/formal-power-series/commutative-formal-group-law.md). These are the
Lubin–Tate formal group laws attached to $\pi$.

## Proof

Milne's proof (Lemma I.2.11 and Proposition I.2.12). First, for $f, g \in \mathcal{F}_\pi$ and a linear form
$\phi_1(X_1, \dots, X_n)$ with coefficients in $A$, there is a unique $\phi \in A[[X_1, \dots, X_n]]$ with
$\phi = \phi_1 + (\text{terms of degree} \ge 2)$ and $f(\phi(X_1, \dots, X_n)) = \phi(g(X_1), \dots, g(X_n))$.
One builds by induction on $r$ the unique polynomial $\phi_r$ of degree $r$ with linear part $\phi_1$ that
satisfies the identity up to terms of degree $\ge r + 1$, starting from $\phi_1$. Write
$\phi_{r+1} = \phi_r + Q$ with $Q$ homogeneous of degree $r + 1$. The identity in degree $r + 1$ then reads
$(\pi^{r+1} - \pi) Q = f \circ \phi_r - \phi_r \circ g$ up to terms of degree $\ge r + 2$. Both $f \circ \phi_r$
and $\phi_r \circ g$ are congruent to $\phi_r(X_1, \dots, X_n)^q$ modulo $\pi$, because $f$ and $g$ are
congruent to $X^q$ and $q$ is a power of the residue characteristic. So $\pi$ divides the right side, and
$\pi^r - 1$ is a unit in $A$; hence $Q$ has coefficients in $A$, and $\phi$ is the limit of the $\phi_r$.

Applied with $n = 2$ and $\phi_1 = X + Y$, this gives a unique $F_f$ with linear part $X + Y$ and
$f(F_f(X, Y)) = F_f(f(X), f(Y))$. The series $F_f(Y, X)$ satisfies the same two conditions, so it equals
$F_f(X, Y)$. With $n = 3$ and $\phi_1 = X + Y + Z$, both $F_f(X, F_f(Y, Z))$ and $F_f(F_f(X, Y), Z)$ satisfy
the conditions, so they are equal. Any formal group law admitting $f$ as an endomorphism has linear part
$X + Y$ and satisfies the same identity, so it is $F_f$.

## Depends on

- [One-dimensional formal group laws](../../../RingTheory/formal-power-series/formal-group-law.md)
- [Commutativity of a formal group law](../../../RingTheory/formal-power-series/commutative-formal-group-law.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Definition I.2.9 (the set $\mathcal{F}_\pi$, pp. 31–32);
  Lemma I.2.11 with its proof (pp. 32–33); Proposition I.2.12 with its proof (p. 33).

## Remarks

See also on main: [The Lubin–Tate formal group over Z_{p^h} and the eigenspaces P^+_{h,1}](../../algebraic-number-theory/galois-representations/p-adic-hodge-theory/period-rings/lubin-tate-formal-groups.md).
