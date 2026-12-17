# Heron’s formula from three side lengths

Consider a triangle in a real inner product affine space with distance given by the norm of displacement. Its vertices must be noncollinear. Choose three pairwise distinct vertex indices and call the corresponding vertices $A,B,C$, respectively. Put $a=d(A,B)$, $b=d(A,C)$, $c=d(B,C)$ and $s=(a+b+c)/2$. The (unsigned) area is

$$
\sqrt{s(s-a)(s-b)(s-c)}.
$$

Source: Mathlib, [Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L76 "Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub").
