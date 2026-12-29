# Iteration of a proper series

Let $r$ be a proper series with coefficients in a semiring, and assume that
letters of the alphabet have decidable equality. Its *iteration* $r^*$ is the
series defined coefficient by coefficient by

$$
(r^*,w)=\sum_{0\le n\le |w|}(r^n,w),
$$

where the powers use the Cauchy product and $r^0$ is its unit. By the
[vanishing of higher powers at a fixed word](coeff-pow-eq-zero-of-length-lt.md),
this is the locally finite sum $r^*=\sum_{n\ge0} r^n$: at each word, only
finitely many terms can be nonzero.

## Related topics

- [Proper formal series](proper-formal-series.md)
- [Cauchy product](../part-01/coeff-mul-eq-sum.md)
- [Unit of the Cauchy product](../part-01/coeff-one.md)
- [Iteration as a longer finite sum](coeff-iteration-eq-sum.md)

## Sources

- M. Droste and D. Kuske, “Weighted automata”, in J.-É. Pin (ed.), *Handbook of Automata Theory*, vol. I, EMS Press, 2021, Chapter 4 (authors’ version, <https://eiche.theoinf.tu-ilmenau.de/kuske/Publications/DroK21.pdf>): §4, the definition of iteration and the locally finite sum (p. 114).
