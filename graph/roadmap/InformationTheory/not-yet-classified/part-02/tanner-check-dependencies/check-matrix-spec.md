# The assembled matrix tests the local restrictions and has the global check rank

For finite variable, check, port and local row sets over a field $F$, with decidable variable
equality, let $p_j$ map check ports to variables and let $H_j$ be any local parity matrices.
The syndrome entry $(j,b)$ is exactly the $b$th local syndrome on the ordered view. Thus the
global kernel is the Tanner code with local kernels $C_j$, and the global matrix rank is
the dimension of the image of assembly from their intrinsic duals. This remains true when
some $H_j$ has dependent rows.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Lemma 11.4.3, p. 216: the source bounds binary dimension by counting independent constraints at each check. The entrywise syndrome and exact rank of an arbitrary field-valued presentation are proved here.
