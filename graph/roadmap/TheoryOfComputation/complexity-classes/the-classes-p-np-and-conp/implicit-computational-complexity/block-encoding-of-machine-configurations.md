# Block encoding of a Turing machine configuration for BC±

Fix a Turing machine with finitely many states and tape symbols, including $0,1$ and blank. Choose an odd $L$ large enough to assign distinct $L$-bit codes to all states and symbols. Each code begins with $1$ and has exactly $(L-1)/2$ zeros and $(L-1)/2$ ones in its remaining positions. Write $[a]$ for a code and $[u]$ for the concatenation of the symbol codes in a finite tape word $u$, in tape order.

If $u$ is the represented tape to the left of the head, $q$ is the current state, and $v$ is the represented tape starting at the head, the configuration is the number with binary word

$$
[u]\,[q]\,0^L1^L\,[v].
$$

Here $0^L$ and $1^L$ are runs of bits, not symbol codes. The scanned symbol, when represented, is the first symbol of $v$. For input and output, the most significant bit lies under the head and the rest of the number extends to the right; at termination the rest of the tape is blank. Zero uses the empty binary word.

## Depends on

- [Configurations of a single-tape machine](../../polynomial-time-on-single-tape-machines/configuration.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Convention 2 (p. 199) and Section 5.4, “Configurations” (pp. 215–216).
