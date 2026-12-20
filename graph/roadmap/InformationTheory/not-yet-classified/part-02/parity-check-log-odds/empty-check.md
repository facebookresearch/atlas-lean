# An empty check neighborhood

When the recipient is the only variable in the check, its bit must equal the observed syndrome.
Its message has mass one on that bit and zero on the opposite bit; no finite LLR is asserted.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister treats the local even-parity update. The two outgoing masses in the absence of any other
input are determined here without assuming finite log odds.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
