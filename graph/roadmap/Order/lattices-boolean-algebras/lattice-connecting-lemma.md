# Connecting lemma: in a lattice, a ≤ b iff a ∧ b = a iff a ∨ b = b

Let $L$ be a lattice, an ordered set $(L, \le)$ in which every two elements $a, b$ have a meet $a \wedge b$ (greatest lower bound of $\{a, b\}$) and a join $a \vee b$ (least upper bound of $\{a, b\}$). For all $a, b \in L$ the following are equivalent: (i) $a \le b$; (ii) $a \wedge b = a$; (iii) $a \vee b = b$.

## Proof sketch

(i)⇒(ii): if $a \le b$, then $a$ is a lower bound of $\{a, b\}$, by reflexivity of the partial order. Every lower bound of $\{a, b\}$ lies below $a$, so $a$ is the infimum of $\{a, b\}$, that is, $a \wedge b = a$. (ii)⇒(i): $a \wedge b$ is a lower bound of $\{a, b\}$, so $a = a \wedge b \le b$. The equivalence (i)⇔(iii) is the dual argument, with the supremum of $\{a, b\}$ in place of the infimum: $b$ is then an upper bound lying below every upper bound.

## Depends on

- [Lattice: an ordered set in which every two elements have a join and a meet](lattice-order.md)

## Proof depends on

- [Partially ordered set](../ordered-sets/partial-order.md)
- [Least upper bound of a subset](../ordered-sets/supremum.md)
- [Lower bound of a subset of a partially ordered set: an element below every element of the subset](../ordered-sets/lower-bound.md)
- [Upper bound of a subset](../ordered-sets/upper-bound.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
