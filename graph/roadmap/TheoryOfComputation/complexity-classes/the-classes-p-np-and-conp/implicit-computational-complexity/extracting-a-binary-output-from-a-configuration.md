# Extracting binary output from a final machine configuration

For a machine with a fixed block code of width $L$, there is a $\mathrm{BC}^{\pm}$ function $\operatorname{extract}(c:)$ with one **normal** argument. If $c$ encodes a final configuration whose output starts under the head, extends to the right and has only blank tape outside it, the function returns the number represented by that output. An empty output represents zero.

The decoder scans the configuration word by recursion on its binary notation. Its accumulator includes the $L$ flag bits $10^{L-1}$. A test on $2L$ low-order bits recognizes the flag followed by a complete block: a digit code contributes its bit, while a state, blank or marker block contributes none. Incomplete blocks remain in the accumulator for the next bit. Once the scan finishes, $L$ predecessors remove the flag. If $\operatorname{aux}$ denotes the accumulator function and $P(a)=\lfloor a/2\rfloor$, then $\operatorname{extract}(c:)=P^L(\operatorname{aux}(c:))$.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Sections 5.4 and 5.7, in particular the flag, the $2L$-bit case table and the final $L$ predecessors on p. 217.
