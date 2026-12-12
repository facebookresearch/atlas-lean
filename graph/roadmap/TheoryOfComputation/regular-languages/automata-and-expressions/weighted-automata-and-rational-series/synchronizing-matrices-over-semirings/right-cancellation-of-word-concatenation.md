# Right cancellation of word concatenation

Fix an alphabet $\alpha$ and a finite word $z$ over $\alpha$. Appending $z$ on the right is injective: for all finite words $u,v$ over $\alpha$, the equality $uz=vz$ implies $u=v$. The words are finite lists of letters and may be empty.

## Sources

- Mathlib, [`List.append_left_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Basic.lean#L204-L205): injectivity in the left argument of list append, with the right argument fixed.
