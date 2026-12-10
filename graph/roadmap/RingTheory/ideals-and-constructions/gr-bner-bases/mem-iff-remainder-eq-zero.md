# Ideal membership by remainder zero

Let $k$ be a field and fix a monomial order on the monomials of the polynomial ring
$k[x_i : i \in \sigma]$. Let $G$ be a Gröbner basis of an ideal $I$, and write
$f = \sum_{b \in G} q_b\, b + r$, with finitely many nonzero $q_b$, where no monomial of $r$ is
divisible by the leading monomial of any $b \in G$, as the division algorithm produces. Then
$f \in I$ if and only if $r = 0$.

If $f \in I$ then $r \in I$; a nonzero $r$ would have its leading monomial divisible by that of some
element of $G$, which the shape of the remainder forbids. This is what makes Gröbner bases solve the
ideal membership problem: one division, in any order, decides it.

## Sources

- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 3 (18 January 2002), Proposition 3.8; the course takes $k$ of characteristic zero unless stated otherwise (Lecture 1, Section 1.2)
  (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec3.pdf>).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, over a field $k$ (Section 1.2): Proposition 1.6.1,
  p. 8, with Theorem 1.5.6(c), p. 7, for a nonzero ideal, by which the remainder does not depend on the division
  (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>).
- Both sources take finitely many variables and a finite $G$; Hassett's Proposition 3.8 is the test for his division
  algorithm (Algorithm 3.7), and Sterk's Theorem 1.5.6(c) gives it for every remainder.
- D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Ch. 2 §6 (section only).
