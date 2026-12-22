# Completeness of the theory of real closed ordered fields

The first-order theory $\mathrm{RCF}$ of [real closed ordered fields](real-closed-ordered-field.md) in the language $\mathcal{L}_{\mathrm{or}} = \{+, -, \times, 0, 1, \le\}$ is complete: for any two real closed ordered fields $F_1$ and $F_2$ and every $\mathcal{L}_{\mathrm{or}}$-sentence $\varphi$,

$$
F_1 \models \varphi \quad\Longleftrightarrow\quad F_2 \models \varphi.
$$

In particular, $\mathrm{RCF}$ axiomatizes the [complete theory](../../../first-order-logic/theory-of-structure.md) of the ordered field $(\mathbb{R}; +, -, \times, 0, 1, \le)$ in $\mathcal{L}_{\mathrm{or}}$, and every real closed ordered field is elementarily equivalent to $(\mathbb{R}; +, -, \times, 0, 1, \le)$ in $\mathcal{L}_{\mathrm{or}}$.

## Remarks

The source's claims beyond the statement above. Marker also establishes that $\mathrm{RCF}$ is decidable (Corollary 3.6, p. 25), and observes in Section 4 (p. 25) that because the ordering of a real closed field is definable in $\mathcal{L}_r$, every subfield extension $F \subseteq K$ of real closed fields is an $\mathcal{L}_{\mathrm{or}}$-substructure and hence an elementary substructure, so the $\mathcal{L}_r$-theory of real closed fields is model complete. Van den Dries and Henson likewise note the decidability of the $\mathcal{L}_{\mathrm{or}}$-theory of $\mathbb{R}$ (Remark 12.5, p. 75).

## Depends on

- [Real closed ordered field](real-closed-ordered-field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

- [Quantifier elimination for real closed ordered fields](rcf-quantifier-elimination.md)

## Sources

- D. Marker, "Introduction to Model Theory", in *Model Theory, Algebra, and Geometry* (eds. D. Haskell, A. Pillay and C. Steinhorn), MSRI Publications Vol. 39, Cambridge University Press, 2000, pp. 15-35, <https://library.slmath.org/books/Book39/files/marker.pdf>: §3, Corollary 3.6, p. 25, and §4, p. 25.
- L. van den Dries and C. W. Henson, *Lecture Notes for Mathematics 571, Fall 2016: Model Theory*, University of Illinois at Urbana-Champaign, 2016, <https://www.math.mcgill.ca/atserunyan/Courses/2016F.Math571.MT/Henson--van%20den%20Dries.pdf>: §12, Corollary 12.4 and Remark 12.5, p. 75.
