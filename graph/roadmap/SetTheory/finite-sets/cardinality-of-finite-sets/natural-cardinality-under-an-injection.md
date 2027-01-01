# Natural cardinality under an injection

Let $A$ and $B$ be types, possibly in different universes, with $B$ finite. Let $f:A\to B$ be injective. Then

$$\operatorname{Nat.card}(A)\le \operatorname{Nat.card}(B).$$

Here $\operatorname{Nat.card}$ counts the elements of a finite type and is zero on an infinite type. No finiteness assumption on $A$ is required.

## Sources

- Mathlib, `Nat.card_le_card_of_injective` in `Mathlib.SetTheory.Cardinal.Finite`, lines 96–98 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
