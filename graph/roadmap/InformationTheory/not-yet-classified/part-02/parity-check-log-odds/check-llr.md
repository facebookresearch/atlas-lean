# Check-to-variable LLR

For a check with a nonempty finite set $S$ of other neighbors and strictly positive binary
incoming masses, write $L_i=\ln(p_i(0)/p_i(1))$. Given syndrome $s$, the exact outgoing
log odds is $2\operatorname{artanh}((-1)^s\prod_{i\in S}\tanh(L_i/2))$. No independence of
messages elsewhere in a code graph is asserted.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 30 states the even-parity check update in the hyperbolic tangent and inverse hyperbolic
tangent convention. The syndrome sign and conditions ensuring the inverse hyperbolic tangent
expression is finite are established here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
