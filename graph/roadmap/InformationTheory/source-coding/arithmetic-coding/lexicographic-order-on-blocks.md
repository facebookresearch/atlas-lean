# Lexicographic order on blocks

The lexicographic order compares two blocks of letters of the same length at the first position where they differ.

Let $\mathcal{X}$ be an alphabet with a [strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md) $<$, and let $n \ge 1$ be an integer. A *block* is an element $x^n = (x_1, \dots, x_n)$ of $\mathcal{X}^n$. For blocks $x^n \ne y^n$, let $i$ be the least index with $x_i \ne y_i$; then $x^n < y^n$ in the *lexicographic order* when $x_i < y_i$. For example, $\mathsf{baba} < \mathsf{babb}$ when $\mathsf{a} < \mathsf{b}$.

The page assumes that the ordering of the alphabet is a strict total order.

## Remarks

The lecture notes order the alphabet by "some ordering on the alphabet of $\mathcal{X}$ (e.g. $\mathsf{a} < \mathsf{b} < \cdots < \mathsf{z}$)" (Section 9.1, p. 102), and the book uses the same words in Section 13.1 (p. 245 of the copy read). The page adds the assumption that the ordering is a strict total order.

## Depends on

- [Strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, p. 245 (the lexicographic order).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the lexicographic order).
