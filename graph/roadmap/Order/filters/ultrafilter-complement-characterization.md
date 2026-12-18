# A filter of a Boolean algebra is an ultrafilter iff for each element a it contains exactly one of a and its complement a'

Let $B$ be a Boolean algebra and let $F$ be a filter of $B$. Then $F$ is an ultrafilter of $B$ if and only if, for every $a \in B$, exactly one of $a$ and $a'$ belongs to $F$.

## Proof sketch

If an ultrafilter $U$ contained both $a$ and $a'$, it would contain $a \wedge a' = 0$, so as an up-set it would be all of $B$. If $a \notin U$, the elements above some $u \wedge a$ with $u \in U$ form a filter properly containing $U$. By maximality this filter contains $0$, so $u \wedge a = 0$ for some $u \in U$. The distributive law and $a \vee a' = 1$ then give $u = (u \wedge a) \vee (u \wedge a') = u \wedge a'$, so $a' \in U$. Conversely, such an $F$ is not $B$, since $B$ contains both $a$ and $a'$. A filter $G \supsetneq F$ contains some $a \notin F$ together with $a' \in F$, hence contains $0$, so $G = B$.

## Depends on

- [Boolean algebra](../lattices-boolean-algebras/boolean-algebra.md)
- [Filter of a lattice: a nonempty up-set closed under binary meets; it is proper if it is not the whole lattice](lattice-filter.md)
- [Ultrafilter in a Boolean algebra](ultrafilter.md)

## Proof depends on

- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../lattices-boolean-algebras/distributive-lattice.md)
- [Complement of an element a in a bounded lattice: an element b with a ∧ b = 0 and a ∨ b = 1](../lattices-boolean-algebras/lattice-complement.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
