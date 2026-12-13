# Existential Presburger arithmetic with divisibility

Presburger arithmetic with divisibility (PAD) extends linear arithmetic over the natural numbers by a divisibility predicate between linear terms. Its existential formulas are the queries used to accelerate cycles of counter systems.

Terms are linear polynomials $f(\bar x) = c_0 + c_1 x_1 + \dots + c_n x_n$ with integer coefficients $c_i \in \mathbb Z$, written in binary, in variables $x_1, \dots, x_n$ that range over $\mathbb N$; a term takes integer values. The atomic formulas of PAD are $f \le g$, $f = g$ and $f \mid g$ for terms $f$ and $g$, where $f \mid g$ holds when $g = cf$ for some integer $c$.

An *existential PAD formula* is a formula $\exists y_1 \cdots \exists y_l\, \varphi(\bar x, \bar y)$ in which $\varphi$ is a Boolean combination of atomic formulas, negations included. It is *satisfiable* when it is true for some values in $\mathbb N$ of its free variables $\bar x$. Its size is the length of its encoding, with all coefficients written in binary. An *existential Presburger formula* is an existential PAD formula without the predicate $\mid$.

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)

## Proof depends on

None.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 ("Linear arithmetic with divisibility": the languages of Presburger arithmetic and of PAD over $\mathbb N$, with linear terms with integer coefficients).
- Antonia Lechner, Joël Ouaknine and James Worrell, "On the Complexity of Linear Arithmetic with Divisibility", 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015), pp. 667–676, <https://doi.org/10.1109/LICS.2015.67>; read in the authors' copy <http://www.cs.ox.ac.uk/people/james.worrell/LICS-main.pdf>: Section I (divisibility $a \mid b$ when $ac = b$ for an integer $c$) and Section IV-A (existential sentences with atoms $f \le g$, $f = g$, $f \mid g$ and coefficients in binary).
