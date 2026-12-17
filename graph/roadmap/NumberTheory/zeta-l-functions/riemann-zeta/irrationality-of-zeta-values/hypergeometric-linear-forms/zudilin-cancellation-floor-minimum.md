# Floor minimum for Zudilin’s arithmetic cancellation

Let $q\ge 7$ be an odd integer and let $\eta_0,\ldots,\eta_q$ be positive integers with $\eta_1\le\cdots\le\eta_q<\eta_0/2$. For real $x,y$, put

$$
\begin{aligned}
\phi_0(x,y)={}&\sum_{j=1}^{3}\bigl(\lfloor y\rfloor+\lfloor\eta_0x-y\rfloor-\lfloor y-\eta_jx\rfloor-\lfloor(\eta_0-\eta_j)x-y\rfloor-2\lfloor\eta_jx\rfloor\bigr)\\
&+\sum_{j=4}^{q}\bigl(\lfloor(\eta_0-2\eta_j)x\rfloor-\lfloor y-\eta_jx\rfloor-\lfloor(\eta_0-\eta_j)x-y\rfloor\bigr),
\end{aligned}
$$

where $\lfloor u\rfloor$ is the greatest integer at most $u$. The cancellation floor minimum at $x$ is $\phi(x)=\min_{0\le y<1}\phi_0(x,y)$. For fixed $x$, the expression takes only finitely many integer values on the nonempty interval $0\le y<1$, so the minimum is attained.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de Théorie des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2, §8, definitions of the floor sum and its minimum between Lemma 20 and Proposition 5.
