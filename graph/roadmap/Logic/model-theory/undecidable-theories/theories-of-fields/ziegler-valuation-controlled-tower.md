# Ziegler's valuation-controlled tower

Let $p$ and $q$ be distinct primes and $e\ge1$ an integer. Let $t$ be transcendental over the field $\mathbb F_p$ of $p$ elements, let $A$ be an algebraic closure of $\mathbb F_p(t)$, and let $u_1,\ldots,u_e$ be [algebraically independent](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) over $A$. Let $L$ be a separable closure of $A(u_1,\ldots,u_e)$, and let $F$ be the subfield of $L$ consisting of the elements separably algebraic over $A(u_1,\ldots,u_{e-1})$. For $e=1$ the latter base field is $A$. Write $u=u_e$, $R=\mathbb F_p[t]$, and $P_q(M)=\{x^q:x\in M\}$ for a field $M$. Fix a sequence $(a_n)_{n\ge0}$ of elements of $L$ in which every element of $L$ occurs infinitely often.

There are increasing sequences $(E_i)_{i\ge0}$ and $(S_i)_{i\ge0}$ with $E_0=F(u)$ and $S_0=\varnothing$, where each $E_i$ is a finite separable extension of $F(u)$ inside $L$ and each $S_i$ is a finite subset of $E_i^\times=E_i\setminus\{0\}$. For every $i$ there is a family $(v_{i,s})_{s\in S_i}$ of normalized discrete valuations on $E_i$, trivial on $F^\times=F\setminus\{0\}$, with the following properties:

- For each $s\in S_i$, the integer $v_{i,s}(s)$ is not divisible by $q$.
- For all distinct $r_1,r_2\in F$ with $r_1+r_2\in R$, there is a $j\in\{1,2\}$ such that $q\mid v_{i,s}(u^q-r_j)$ for every $s\in S_i$.

Here a normalized discrete valuation on $E_i$ sends $0$ to $\infty$, maps $E_i^\times$ onto $\mathbb Z$, and satisfies $v(xy)=v(x)+v(y)$ and $v(x+y)\ge\min(v(x),v(y))$. Triviality on $F^\times$ means the value is zero there. The shifts $u^q-r_j$ are nonzero because $u$ is transcendental over $F$.

The sequences can be chosen to satisfy these four conditions for every $n\ge0$:

1. If $q\nmid[E_{4n}(a_n):E_{4n}]$, then $a_n\in E_{4n+1}$.
2. If $a_n\in E_{4n+1}$, then $a_n\in S_{4n+2}$ or $a_n\in P_q(E_{4n+2})$.
3. If $a_n\in E_{4n+2}\setminus F$, there is a $b\in S_{4n+3}$ with $1+b\in P_q(E_{4n+3})$ and $a_n^q+b^{-1}\in P_q(E_{4n+3})$.
4. If $a_n\in F\setminus R$, there are distinct $r_1,r_2\in F^\times$ with $r_1+r_2=a_n$ and $u^q-r_1,u^q-r_2\in S_{4n+4}$.

## Depends on

- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- Countability of the algebraic extension $L/\mathbb F_p(t)(u_1,\ldots,u_e)$ gives the repeated enumeration. The field $L$ is separably closed of characteristic $p\ne q$, so every element of $L$ has a $q$-th root in $L$.
- [A valuation extension of index prime to $q$](ziegler-prime-to-q-valuation-extension.md) preserves both divisibility and nondivisibility by $q$ under the rescaling of normalized values in step 1.
- [Adjoining a $q$-th root without enlarging the value group](ziegler-qth-root-preserves-value-group.md) preserves the old witnesses when adjoining roots of elements whose values are divisible by $q$ at every old witness. This is used in steps 2 and 3. These valuations are trivial on $F^\times$, so their residue characteristic is $p$.
- For step 3, a nonconstant element has a pole at a discrete valuation trivial on $F$. Indeed $F$ is relatively algebraically closed in $E_i$: an element algebraic over the separably closed field $F$ is purely inseparable over $F$, and separability of $E_i/F(u)$ then places it in $F(u)$ and hence in $F$. For an element transcendental over $F$, extend the valuation at infinity of the rational function field it generates to $E_i$.
- At any valuation trivial on $F^\times$, a shift $u^q-r$ can have value not divisible by $q$ only if its value is positive: if $v(u)<0$, every shift has value $qv(u)$. If one shift has positive value, every other shift has value zero, since the difference of two distinct shifts is a nonzero constant. Thus in step 3, if adding the pole valuation breaks the second invariant, it marks only one shift, and that shift has value divisible by $q$ at all old witnesses. Adjoin a $q$-th root of that shift to remove the new mark while preserving the old witnesses.
- Distinct discrete valuation rings are independent, meaning the subring they generate is the whole field. After identifying equal valuation rings, the approximation theorem for finitely many independent valuations gives a $b$ of value $1$ at the normalized pole valuation and of sufficiently negative value divisible by $q$ at every other witness. At the pole, $1+b$ has value zero and $a_n^q+b^{-1}$ has value $qv(a_n)$; at the other witnesses, choose $v(b)<\min(0,-qv(a_n))$ so the two expressions have values $v(b)$ and $qv(a_n)$, respectively. Adjoining their roots leaves $b$ certified as a nonpower.
- For step 4, let $B=\{r\in F:\text{some old witness has }q\nmid v(u^q-r)\}$. The one-shift observation makes $B$ finite. For each $r\in F^\times$, any irreducible factor of the squarefree polynomial $X^q-r$ gives a discrete valuation of $F(u)$ with value $1$ on $u^q-r$ and zero on every other shift. Only finitely many of these base places can ramify in the finite separable extension $E_i/F(u)$, by the nonzero discriminant of a primitive element outside finitely many places. Denote by $C$ the finite set of constants $r$ corresponding to the chosen places that can ramify.
- Choose both $r_1$ and $r_2=a_n-r_1$ outside $R\cup(R-B)$, where $R-B=\{\rho-b:\rho\in R,\ b\in B\}$, and outside the finite set $B\cup C$. The additive quotient $F/R$ is infinite, as witnessed by the distinct classes of $t^{-m}$ for positive integers $m$, so the finitely many excluded cosets and points for both summands do not obstruct the choice. Also avoid $2r_1=a_n$: this excludes one point in odd characteristic and none in characteristic $2$, since $a_n\notin R$. The new witnesses mark only their own shifts. Neither new summand can sum with an old marked constant $b\in B$ to an element of $R$, because that would put the summand in $R-b$. The two new summands sum to $a_n\notin R$, so the second invariant is preserved.

## Sources

- B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; [arXiv:2210.12729v4](https://arxiv.org/pdf/2210.12729v4), §3, invariant (♣), Definition 3.4, Lemma 3.5, and Construction, Cases 1–4, pp. 4–6 of the arXiv version.
