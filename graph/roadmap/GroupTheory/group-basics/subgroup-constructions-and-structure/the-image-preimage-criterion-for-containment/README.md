# The image–preimage criterion for containment

For a homomorphism $f:G\to K$, a subgroup $A$ of $G$ and a subgroup $B$ of $K$, one has $f(A)\subseteq B$ if and only if $A\subseteq f^{-1}(B)$.

## Idea

To test an element $a$ of the source subgroup, ask whether $f(a)$ passes the membership test in the target subgroup. Pulling back that test does not require an inverse for $f$.

## Statements

- [Testing containment of a subgroup image](testing-containment-of-a-subgroup-image.md) — `Subgroup.map_le_iff_le_comap`.
- [Surjectivity and the image subgroup](surjectivity-and-the-image-subgroup.md) — tests when the image of the whole source equals the whole target, rather than merely lying in a chosen subgroup.
