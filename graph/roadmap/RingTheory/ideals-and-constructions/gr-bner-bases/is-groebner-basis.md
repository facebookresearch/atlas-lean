# Gröbner basis

Let $k$ be a field and fix a monomial order on the monomials of the polynomial ring
$k[x_i : i \in \sigma]$. A set $G$ of polynomials is a Gröbner basis of an ideal $I$ when
$G \subseteq I$ and the leading monomial of every nonzero $f \in I$ is divisible by the leading
monomial of some nonzero $g \in G$. Equivalently, the leading terms of $G$ generate the initial
ideal $\mathrm{in}(I)$. The set $G$ need not be finite.

## Sources

- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 3 (18 January 2002), Definition 3.5, with Lemma 3.4 for the
  divisibility form; the course takes $k$ of characteristic zero unless stated otherwise (Lecture 1, Section 1.2) (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec3.pdf>).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, over a field $k$ (Section 1.2): Definition 1.5.5,
  p. 7, with Lemma 1.5.2(b), p. 6, for the divisibility form (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>).
- Both sources take finitely many variables and a finite $G$; the divisibility form and the generation of the initial
  ideal are equivalent by their Lemma 3.4 and Lemma 1.5.2(b).
- D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Ch. 2 §5 (section only).
