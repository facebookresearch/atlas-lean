# Parity-check sum-product message

Let $S$ be the other neighbors of a binary check, $p_i(0),p_i(1)$ their incoming masses, and
$s$ the observed syndrome. For proposed recipient bit $b$, sum over all subsets $T$ of neighbors
assigned one for which $|T|+b=s$ modulo two. A configuration contributes the product of its
incoming masses. Probability normalization is not required.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the sum-product update for a binary even-parity factor. The finite mass definition
for either prescribed syndrome is given here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
