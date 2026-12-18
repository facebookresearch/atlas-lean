# In a Boolean algebra, a ≤ b iff a ∧ b' = 0

Let $B$ be a Boolean algebra with complement operation $a \mapsto a'$ and least element $0$. For all $a, b \in B$, we have $a \le b$ in the lattice order of $B$ if and only if $a \wedge b' = 0$.

## Proof sketch

Suppose $a \le b$. The connecting lemma gives $a = a \wedge b$, so $a \wedge b' = a \wedge (b \wedge b') = a \wedge 0 = 0$. Conversely, suppose $a \wedge b' = 0$. The distributive law gives $a = a \wedge 1 = a \wedge (b \vee b') = (a \wedge b) \vee (a \wedge b') = (a \wedge b) \vee 0 = a \wedge b$. The connecting lemma then gives $a \le b$.

## Depends on

- [Boolean algebra](boolean-algebra.md)

## Proof depends on

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](distributive-lattice.md)
- [Connecting lemma: in a lattice, a ≤ b iff a ∧ b = a iff a ∨ b = b](lattice-connecting-lemma.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
