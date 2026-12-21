# Affine splitting factor

For a polynomial $g$ over a field with decidable equality,
choose a nonzero slope $a$, an offset $b$ and an integer $h\ge0$. Substitute $(X-b)/a$ in
$g$ and take its polynomial greatest common divisor with $X^h-1$. A transformed root is
retained in this factor exactly when its $h$th power equals one.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random nonzero slope and a shift over an odd finite field; the gcd construction with an arbitrary exponent over a field is defined here.
