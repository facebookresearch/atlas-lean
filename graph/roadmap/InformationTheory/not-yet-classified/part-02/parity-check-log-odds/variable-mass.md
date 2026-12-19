# Variable-to-check message

Given the finite set of adjacent checks $S$, recipient $j$, local likelihoods $a_b$, and
incoming masses $m_i(b)$, the outgoing mass for bit $b$ is $a_b\prod_{i\in S\setminus\{j\}}m_i(b)$.
The recipient's own message is never used.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 28 forms a variable-to-factor product using inputs other than the recipient. The
representation with a separate local likelihood and the chosen finite index set is defined here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
