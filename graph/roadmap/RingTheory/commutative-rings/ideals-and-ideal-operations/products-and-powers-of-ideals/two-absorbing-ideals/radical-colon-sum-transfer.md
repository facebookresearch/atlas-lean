# The sum step transfers colon membership outside the minimal primes

**Lemma (Badawi, §2, comparison argument of Theorem 2.5, p. 420, as invoked in Theorem 2.6, p. 421).** Let $I$ be a nonzero proper two-absorbing ideal of a commutative ring $R$ with $1\ne0$. Suppose $I\ne\sqrt I=P\cap Q$, where $P$ and $Q$ are the two distinct nonzero prime ideals minimal over $I$. For each $t\in\sqrt I\setminus I$, put $B_t=(I:t)=\{r\in R:rt\in I\}$. Let $x,y\in\sqrt I\setminus I$. If $z\in B_x\setminus B_y$ and $w\in B_y\setminus(P\cup Q)$, then $w\in B_x$.

**Proof.** Both minimal primes are contained in $B_y$, so $z\notin P$. Also $w\notin P$, hence $zw\notin P$ and therefore $zw\notin I$. The memberships $zx\in I$ and $wy\in I$ give $z(x+y)w=(zx)w+z(wy)\in I$. Since $zy\notin I$ but $zx\in I$, subtraction rules out $z(x+y)\in I$. Two absorption now forces $(x+y)w\in I$. Subtracting $yw\in I$ gives $xw\in I$, as required.

## Depends on

- [The colon of an ideal by an element](../../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Multiplying a radical element by either minimal prime lands in the ideal](radical-elements-times-minimal-primes.md)

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.5, p. 420, and the concluding comparison step of Theorem 2.6, p. 421.
