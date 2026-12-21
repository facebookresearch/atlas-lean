# Global parity-check matrix from ordered local matrices

Over a field $F$, let check $j$ have finite port set $P_j$, local check matrix $H_j$ (rows
need not be independent), and port map $p_j$ into variables with decidable equality. Index a
global row by a pair $(j,b)$ consisting of a check and a row of its local matrix. Add the
coefficients of that row into the indicated global columns, summing whenever ports coincide.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, proof of Lemma 11.4.3, p. 216: the source counts constraints for the binary design bound. This matrix over a field, with arbitrary local row presentations, is constructed here.
