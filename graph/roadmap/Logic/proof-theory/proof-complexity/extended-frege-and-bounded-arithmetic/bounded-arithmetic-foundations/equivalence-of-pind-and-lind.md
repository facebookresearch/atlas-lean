# Equivalence of PIND and LIND over BASIC

Over Buss's open base theory $\mathrm{BASIC}$, for every integer $i \ge 1$, polynomial induction ($\Sigma^b_i\text{-}\mathrm{PIND}$), its dual ($\Pi^b_i\text{-}\mathrm{PIND}$), and length induction ($\Sigma^b_i\text{-}\mathrm{LIND}$ and $\Pi^b_i\text{-}\mathrm{LIND}$) are pairwise equivalent.

Let $\mathrm{BASIC}$ be Buss's finite set of open defining axioms for $L_2 = \{0, S, +, \cdot, |x|, \lfloor x/2 \rfloor, \#, \le\}$, and let $\mathrm{PIND}$ and $\mathrm{LIND}$ be the polynomial-induction and length-induction schemes:

$$
\mathrm{PIND}(\varphi):\quad \varphi(0) \wedge \forall x\,(\varphi(\lfloor x/2 \rfloor) \to \varphi(x)) \to \forall x\, \varphi(x),
$$

$$
\mathrm{LIND}(\varphi):\quad \varphi(0) \wedge \forall x\,(\varphi(x) \to \varphi(x+1)) \to \forall x\, \varphi(|x|).
$$

**Theorem (Buss).** For every integer $i \ge 1$, the following theories over $\mathrm{BASIC}$ have the same theorems (all coinciding with $S^i_2$):

$$
\mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{PIND} \equiv \mathrm{BASIC} + \Pi^b_i\text{-}\mathrm{PIND} \equiv \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{LIND} \equiv \mathrm{BASIC} + \Pi^b_i\text{-}\mathrm{LIND}.
$$

## Depends on

- [Buss's base theory $\mathrm{BASIC}$](../bounded-arithmetic-correspondences/buss-basic.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [The bounded formula classes $\Pi^b_i$](../bounded-arithmetic-correspondences/buss-pi-b.md)
- [Polynomial induction in bounded arithmetic (PIND)](../bounded-arithmetic-correspondences/buss-pind.md)
- [Length induction in bounded arithmetic (LIND)](../bounded-arithmetic-correspondences/buss-lind.md)
- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)

## Proof depends on

- [Buss's base theory $\mathrm{BASIC}$](../bounded-arithmetic-correspondences/buss-basic.md)
- [The bounded formula classes $\Sigma^b_i$](../bounded-arithmetic-correspondences/buss-sigma-b.md)
- [The bounded formula classes $\Pi^b_i$](../bounded-arithmetic-correspondences/buss-pi-b.md)
- [Polynomial induction in bounded arithmetic (PIND)](../bounded-arithmetic-correspondences/buss-pind.md)
- [Length induction in bounded arithmetic (LIND)](../bounded-arithmetic-correspondences/buss-lind.md)
- [Buss's theory $S^i_2$](../bounded-arithmetic-correspondences/buss-s2i.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986 (Chapter 2, Theorems 2.4 and 2.5: equivalence of $\Sigma^b_i$-PIND, $\Pi^b_i$-PIND, $\Sigma^b_i$-LIND, and $\Pi^b_i$-LIND for $i \ge 1$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.2, Lemma 5.2.3 and Theorem 5.2.4).
