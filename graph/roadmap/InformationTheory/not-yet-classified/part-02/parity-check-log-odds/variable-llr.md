# Variable-to-check LLR

For a finite neighborhood, positive local likelihoods, and positive incoming pairs at every
check except the recipient, the outgoing log odds equals the local likelihood log odds plus
the sum of the other checks' log odds. The recipient's pair need not be positive.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 28 gives the sum of incoming log ratios at a variable node, excluding the recipient.
Separating out the unary likelihood and deriving the identity for the given positive masses are
done here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
