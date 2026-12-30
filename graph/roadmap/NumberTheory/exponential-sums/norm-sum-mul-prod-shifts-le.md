# Character sums of products of shifts with one simple factor

Let $F$ be a finite field
with $q$ elements and let $\chi$ be a nontrivial multiplicative character of $F$ with complex
values, so that $\chi(0)=0$. Let $s$ be a finite set of indices and, for each $i\in s$, let
$a_i\in F$ be nonzero and let $e_i\ge 0$ be an integer. Then

$$
\Bigl|\sum_{x\in F}\chi\Bigl(x\prod_{i\in s}(x+a_i)^{e_i}\Bigr)\Bigr|\le |s|\sqrt q.
$$

The $a_i$ need not be distinct, and some $e_i$ may be zero. This generalizes
`MulChar.norm_sum_four_shifts_le`, which follows from the case $|s|=3$.

## Sources

- A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207, first proof of the square-root bound for multiplicative character sums of polynomials, which implies this bound. This case is formalized here.
