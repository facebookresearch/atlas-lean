# Size bound for the syntactic monoid of a context quotient

Let $L$ be a language over an
alphabet $A$, let $u, v$ be words over $A$, and write $u^{-1} L v^{-1} = \{x \mid uxv \in L\}$
for the context quotient. If the image of the syntactic morphism of $L$ and the syntactic monoid
of $u^{-1} L v^{-1}$ are both finite, then the syntactic monoid of $u^{-1} L v^{-1}$ has at most
as many elements as the image of the syntactic morphism of $L$.

## Remarks

In general, if $\alpha$ and $\beta$ are finite types and $f \colon \alpha \to \beta$ is a surjective function, then $|\beta| \le |\alpha|$.

## Sources

- Mathlib, [`Fintype.card_le_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean#L269 "Fintype.card_le_of_surjective"), for the remark.
