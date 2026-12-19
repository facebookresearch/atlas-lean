# A fundamental discriminant that is a square in a quadratic field is its discriminant

Let
$K$ be a number field with $[K : \mathbb{Q}] = 2$ and let $\theta \in K$ satisfy $\theta^2 = D$
for a fundamental discriminant $D \ne 1$ (`MetaMathlibExt.IsFundamentalDiscriminant`). Then
$\operatorname{disc} K = D$.

If $D$ is squarefree with $D \equiv 1 \pmod 4$ this is `NumberField.discr_eq_of_sq_eq` with
$m = D$; if $D = 4m$ with $m$ squarefree and $m \equiv 2, 3 \pmod 4$, apply it to $\theta/2$.

## Sources

- F. Keune, *Number Fields* (2023), Example 1.44, p. 21: "For m ≡ 2, 3 (mod 4) we have disc(Q(√m)) = 4m, whereas disc(Q(√m)) = m for m ≡ 1 (mod 4)."
