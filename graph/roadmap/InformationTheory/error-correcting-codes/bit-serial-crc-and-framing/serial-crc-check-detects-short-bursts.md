# A bit-serial CRC check detects every short burst

Let $g$ be a monic polynomial over $\mathbb F_2$ of degree $r$ with $g(0) = 1$, and run the zero-initialized [bit-serial CRC register](serial-crc-register-computes-the-remainder.md) of $g$, most significant bit first and without appended zeros; the receiver accepts a word exactly when the final state is $0$. For a payload of bits, let $c$ be its fixed-length codeword: the payload followed by its $r$ check bits. Then the error-free codeword $c$ is accepted, and for every error word $e$ of the same length as $c$ that has a $1$ bit and all of whose $1$ bits lie within $r$ consecutive positions, the received word $c \oplus e$ (the bitwise sum of $c$ and $e$) is rejected.

## Sources

- W. W. Peterson and D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE* 49(1):228–235, 1961.
- S. Lin and D. J. Costello, *Error Control Coding*, 2nd edition, Pearson Prentice Hall, 2004, Chapter 5 (cyclic codes and their shift-register encoders).
