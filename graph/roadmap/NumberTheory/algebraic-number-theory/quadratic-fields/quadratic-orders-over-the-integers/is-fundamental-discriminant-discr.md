# The discriminant of a quadratic field is fundamental

If $K$ is a number field with
$[K : \mathbb{Q}] = 2$, then $\operatorname{disc} K$ is a fundamental discriminant
(`MetaMathlibExt.IsFundamentalDiscriminant`): either it is squarefree and $\equiv 1 \pmod 4$,
or it is $4m$ with $m$ squarefree and $m \equiv 2, 3 \pmod 4$.

This combines `NumberField.exists_sq_eq_squarefree` with F. Keune, *Number Fields* (2023),
Example 1.44, p. 21: "For m ≡ 2, 3 (mod 4) we have disc(Q(√m)) = 4m, whereas disc(Q(√m)) = m
for m ≡ 1 (mod 4)."
