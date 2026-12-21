# An adversarial feedback history preserves channel ambiguity

Let the input and message alphabets be finite and the output alphabet nonempty. Fix a
channel support relation and a number $\theta\ge0$. Suppose every input probability law
assigns at least $\theta$ mass to the inputs compatible with some single output. For any
deterministic encoder using past outputs, after $n$ uses some output history is compatible
with at least $\theta^n M$ of the original $M$ messages. Thus unique decoding on every history
requires $\theta^n M\le1$. A message survives a history if the channel permits each observed
output for the input that this message and the preceding feedback determine.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §23.3, proof of Theorem 23.7, (23.13)–(23.14), pp. 452–453, for the finite-block converse. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
