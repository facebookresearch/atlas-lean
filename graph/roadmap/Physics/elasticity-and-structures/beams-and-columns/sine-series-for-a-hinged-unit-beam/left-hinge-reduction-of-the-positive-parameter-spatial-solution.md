# Left-hinge reduction of the positive-parameter spatial solution

**Lemma (Lebl, §5.2, p. 283, left-end calculation).** Let $\omega>0$ and let $X$ be a real solution of $X^{(4)}-\omega^4X=0$ on the unit interval. If $X(0)=X''(0)=0$, then there are real constants $A,C$ such that

$$X(x)=A(e^{\omega x}-e^{-\omega x})+C\sin(\omega x)\qquad (0\le x\le 1).$$

**Proof.** Write the general solution as $Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)$. The two conditions at $0$ give $A+B+D=0$ and $\omega^2(A+B-D)=0$. Since $\omega>0$, these equations give $D=0$ and $B=-A$.

## Proof depends on

- [General solution of the fourth-order spatial equation](general-solution-of-the-fourth-order-spatial-equation.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §5.2, p. 283 (calculation using $X(0)$ and $X''(0)$).
