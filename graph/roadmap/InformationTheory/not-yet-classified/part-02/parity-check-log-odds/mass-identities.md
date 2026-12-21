# Parity mass identities, including deterministic inputs

For any finite set $S$ of other neighbors, input masses $p_i$ and syndrome $s$, the sum of the
two outgoing masses is $\prod_i(p_i(0)+p_i(1))$. Their difference (zero minus one) is
$(-1)^s\prod_i(p_i(0)-p_i(1))$. These unnormalized identities allow zero masses and empty $S$.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister expresses the even check update through a product of normalized biases. The two
unnormalized finite-sum identities for an arbitrary syndrome, including degenerate weights, are
proved here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
