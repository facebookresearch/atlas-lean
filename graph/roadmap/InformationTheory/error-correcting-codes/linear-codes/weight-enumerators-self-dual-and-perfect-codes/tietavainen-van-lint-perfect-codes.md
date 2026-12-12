# Tietäväinen–van Lint classification of perfect codes

Over alphabets of prime-power size, every nontrivial perfect code has the parameters of a Hamming code or of one of the two Golay codes.

**Theorem (Tietäväinen, 1973; van Lint, 1971; Zinoviev–Leontiev, 1973).** Let $q$ be a prime power and let $C \subseteq \mathbb{F}_q^n$ be a perfect $e$-error-correcting code, $e \ge 1$: the Hamming balls of radius $e$ around the codewords partition $\mathbb{F}_q^n$. Unless $C$ is trivial (a single codeword with $e \ge n$, the whole space, or the binary repetition code of odd length $n = 2e + 1$), the parameters $(n, |C|, e, q)$ are those of

1. a Hamming code: $e = 1$, $n = (q^m - 1)/(q - 1)$ and $|C| = q^{n - m}$ for some $m \ge 2$; or
2. the binary Golay code: $q = 2$, $n = 23$, $e = 3$, $|C| = 2^{12}$; or
3. the ternary Golay code: $q = 3$, $n = 11$, $e = 2$, $|C| = 3^6$.

Moreover every perfect code with the parameters of 2 or 3 is equivalent to the corresponding Golay code.

## Expansion

Lloyd's theorem states that if a perfect $e$-error-correcting code exists then the Lloyd polynomial of degree $e$ (a Krawtchouk-type polynomial) has $e$ distinct integer roots in $\{1, \ldots, n\}$. Tietäväinen and van Lint combine this with sharp estimates on the location of the roots and the sphere-packing equation to rule out all parameters except those listed, with a finite computer-free case analysis for small $e$. Uniqueness of the Golay codes follows from design-theoretic and counting arguments.

Key unstated prerequisites needed before this node is ready for formalization:

- Lloyd's theorem on the integrality of roots of the Lloyd polynomial.
- Krawtchouk polynomials and their root locations.
- Uniqueness of the binary and ternary Golay codes.

## Depends on

- [Hamming bound](../../bounds-on-code-size/hamming-sphere-packing-bound.md)

## Proof depends on

- [Hamming bound](../../bounds-on-code-size/hamming-sphere-packing-bound.md)
- [Binary Krawtchouk polynomials](../../delsarte-linear-programming-bounds/binary-krawtchouk-polynomials.md)
- [Linear code](../linear-code.md)

## Sources

- A. Tietäväinen, "On the nonexistence of perfect codes over finite fields", *SIAM Journal on Applied Mathematics* 24(1) (1973), 88–96, [doi:10.1137/0124010](https://doi.org/10.1137/0124010) (main theorem).
- J. H. van Lint, "Nonexistence theorems for perfect error-correcting codes", in *Computers in Algebra and Number Theory*, SIAM–AMS Proceedings 4 (1971), 89–95.
