# Weight and symmetries of an encoded cut

For binary labels $x$ on $k$ vertices, encode the ordered pair $(i,j)$ of distinct vertices as
$x_i+x_j$ in the two-element field. If $s$ vertices carry the label one, exactly
$2s\max\{k-s,0\}$ coordinates are nonzero. Complementing all labels leaves the word fixed, and
exchanging the endpoints leaves the symbol fixed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.2, proof of Theorem 23.2.2, pp. 437–438, and §23.7, Exercises 23.6 and 23.8(1), p. 447. The book defines the ordered-edge generator and asks for endpoint-reversal symmetry. Here counting the two orientations gives weight 2s(k−s) for s one-labeled vertices, and complementing all labels is shown to fix the codeword.
