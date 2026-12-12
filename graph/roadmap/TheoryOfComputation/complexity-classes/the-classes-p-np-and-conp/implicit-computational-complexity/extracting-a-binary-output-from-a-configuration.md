# Numeric output of an encoded final configuration

Consider a final configuration in the output convention of Murawski and Ong: a numeric binary word $w$ starts under the head and continues to the right, and every other cell is blank. Its output is the natural number with binary representation $w$; the empty word represents zero. In the block encoding this means reading the digit-symbol blocks in tape order, replacing $[0]$ and $[1]$ by the corresponding bits. The state, marker blocks and blank cells contribute no output digits. This defines the output on final configurations satisfying that convention, not on arbitrary bit strings.

Section 5.7 describes the target of a flagged scan: the accumulated output has the $L$ flag bits $10^{L-1}$ at its low end. The final operation $P^L$, where $P(a)=\lfloor a/2\rfloor$, removes those bits. This decoding specification does not assert that the scan's printed case table is an admissible term of the algebra.

## Depends on

- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)
- [Binary predecessor](bc-pred.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Convention 2 (p. 199), the output convention in Section 5.4 (p. 215), and the description of output and final removal of the flag in Section 5.7 (p. 217).
