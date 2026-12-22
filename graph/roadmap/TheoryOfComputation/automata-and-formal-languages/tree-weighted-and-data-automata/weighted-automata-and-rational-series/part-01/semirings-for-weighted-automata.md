# Semirings for weighted automata

A *semiring* $(S,+,\cdot,0,1)$ consists of a commutative monoid $(S,+,0)$ and a
monoid $(S,\cdot,1)$. Multiplication distributes over addition on both sides,
and $0s=s0=0$ for every $s\in S$. Multiplication need not commute.

The Boolean semiring is $(\{0,1\},\vee,\wedge,0,1)$, and the natural-number
semiring is $(\mathbb N,+,\cdot,0,1)$. The natural max-plus semiring is
$(\mathbb N\cup\{-\infty\},\max,+,-\infty,0)$: its additive operation is maximum,
its multiplicative operation is ordinary addition extended by absorption of
$-\infty$, and its multiplicative identity is the ordinary number $0$.

## Related topics

- [Formal power series on a free monoid](semirings-and-formal-power-series.md)
- [Weighted automata over a semiring](weighted-automata-over-a-semiring.md)

## Sources

- M. Droste and D. Kuske, “Weighted automata”, in J.-É. Pin (ed.), *Handbook of Automata Theory*, vol. I, EMS Press, 2021, Chapter 4 (authors’ version, <https://eiche.theoinf.tu-ilmenau.de/kuske/Publications/DroK21.pdf>): Definition 2.2 and the examples after it, including the natural max-plus semiring used below Definition 2.3 (p. 110).
