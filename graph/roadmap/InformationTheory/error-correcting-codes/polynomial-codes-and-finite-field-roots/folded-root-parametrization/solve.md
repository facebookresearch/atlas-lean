# Choose a particular solution and a basis, or report inconsistency

Given an enumeration
of the finite field, coefficient cutoff $k$, multiplier $γ$, polynomials $A_i$ and right side
$b$, select an origin from the fully checked candidate vectors and an independent spanning
set from the computed homogeneous bases. The field enumeration breaks ties only. An empty
solution set gives no answer. The basis is selected by exhaustive finite search.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.3.2, Corollary 17.3.6, and §17.3.3, Algorithm 17.3.2, p. 361. The source filters the affine candidates; here a successful answer represents the exact fiber.
