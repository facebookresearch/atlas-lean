# Formal power series on a free monoid

Let $S$ be a semiring and $\Sigma$ an alphabet, with no finiteness requirement on
$\Sigma$. Write $\Sigma^*$ for the free monoid of finite words, whose multiplication
is concatenation and whose unit is the empty word $\varepsilon$. A *formal power
series* is a function $r:\Sigma^*\to S$, with coefficient notation $(r,w)=r(w)$.
The set $S\langle\langle\Sigma^*\rangle\rangle$ of all these series is the total
monoid algebra of the free monoid over $S$; coefficients need not have finite support.

Addition is pointwise. With decidable equality on letters, this algebra is a
semiring with the [Cauchy product](coeff-mul-eq-sum.md): at $w$ it sums
$(r_1,u)(r_2,v)$ over the finitely many splits $w=uv$. The
[unit](coeff-one.md) has coefficient $1$ on $\varepsilon$ and $0$ elsewhere.

## Related topics

- [Semirings for weighted automata](semirings-for-weighted-automata.md)
- [Support of a formal series](support-of-a-formal-series.md)
- [Characteristic series of a language](characteristic-series.md)
- [Hadamard product of formal series](hadamard-product-of-formal-series.md)
- [Monomial series](../part-02/monomial-series.md)
- [Proper formal series](../part-02/proper-formal-series.md)
- [Iteration of a proper series](../part-02/iteration-of-a-proper-series.md)

## Sources

- M. Droste and D. Kuske, “Weighted automata”, in J.-É. Pin (ed.), *Handbook of Automata Theory*, vol. I, EMS Press, 2021, Chapter 4 (authors’ version, <https://eiche.theoinf.tu-ilmenau.de/kuske/Publications/DroK21.pdf>): the paragraph after Definition 2.3 (p. 111), and §4 (pp. 113–114, addition, Cauchy product and its unit).
