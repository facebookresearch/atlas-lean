# Right-hinge constraints on the reduced spatial solution

**Lemma (Lebl, §5.2, p. 283, right-end calculation).** Let $\omega>0$ and $A,C\in\mathbb R$. For $0\le x\le 1$, set

$$X(x)=A(e^{\omega x}-e^{-\omega x})+C\sin(\omega x).$$

If $X(1)=X''(1)=0$, then $A=0$ and $C\sin\omega=0$.

**Proof.** Evaluating $X(1)$ and $X''(1)/\omega^2$ gives the two equations

$$A(e^\omega-e^{-\omega})+C\sin\omega=0,\qquad A(e^\omega-e^{-\omega})-C\sin\omega=0.$$

Their difference gives $C\sin\omega=0$, and their sum gives $A(e^\omega-e^{-\omega})=0$. The exponential difference is nonzero because $\omega>0$, so $A=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §5.2, p. 283 (calculation using $X(1)$ and $X''(1)$).
