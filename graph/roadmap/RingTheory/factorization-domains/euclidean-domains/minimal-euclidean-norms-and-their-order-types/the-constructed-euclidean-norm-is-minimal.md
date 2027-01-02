# The constructed Euclidean norm is pointwise least

**Lemma (Conidis–Nielsen–Tombs, §4, Lemma 4.7, pp. 5–6).** Fix a field and an ordinal, and let $R$ and $\varphi$ be the associated quotient-adjoining ring and factorization value. If $\tau$ is the least ordinal-valued Euclidean norm on $R$, then $\varphi(d)=\tau(d)$ for every nonzero $d\in R$.

## Depends on

- [The quotient-adjoining ring and its factorization value](quotient-adjoining-ring-and-its-factorization-value.md)
- [The constructed factorization value is a Euclidean norm](the-constructed-factorization-value-is-euclidean.md)
- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)

## Proof depends on

- [The minimal norm of a product bounds the Hessenberg sum](a-product-bound-using-the-natural-sum.md)
- [The factorization value has the prescribed ordinal range](range-of-the-constructed-factorization-value.md)
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

Both norms vanish exactly on units. If equality fails, choose a counterexample $d$ with least $\beta=\tau(d)<\varphi(d)$. Since $\tau\le\varphi$, the Hessenberg product bound forces at least one prime factor of $d$ to be a counterexample: equality on every factor would give equality on the product. Such a factor has least norm at most $\beta$, hence exactly $\beta$. Thus take $d$ to be a positive-value prime in some polynomial stage $R_j$.

Use the fresh ordinary variable $n=x_{\{\beta\},j+1}$, which $d$ does not divide. Division using $\tau$ gives a remainder of least norm below $\beta$, where the two norms agree. Clearing denominators gives $un-q'd=r$ in the polynomial union, with $u$ of value zero and $\varphi(r)<\beta$. Cancel any common factor of $u$ and $q'$. The prime $d$ cannot divide $u$, and $n$ cannot divide $q'd$, since then $n$ would divide $r$ and force $\varphi(r)\ge\beta$. Thus $un$, $q'd$, and $r$ are pairwise coprime.

Setting $n=0$ fixes $d$ and makes the specialized remainder divisible by $d$, so $n$ occurs in a prime factor of $r$. That factor has to be special: the ordinary prime-value rule would give it value at least $\beta$. In particular its corresponding quotient variable has label set containing $\beta$ and stage greater than $j$. Among all such quotient variables occurring in $r$ or $u$, choose one of greatest stage, say $q_1=y_{T_1,k_1,n_1,d_1}$. It cannot occur in a nonspecial factor of $r$ without forcing value at least $\beta$, and all the prime factors of $u$ are special. If it occurred in the coefficients of another special factor, that factor's quotient variable would inherit the label $\beta$ at a later stage. Thus $q_1$ occurs only through powers of its own special prime $n_1-q_1d_1$, in exactly one of $r$ and $u$ by coprimality.

Compare leading coefficients in $q_1$ in $un-q'd=r$. The coefficient from the special-prime power is, up to sign, a power of $d_1$ times the other factors, and also times $n$ if the power occurs in $u$. That coefficient must be divisible by $d$. Since $d$ divides none of the other factors or $n$, primality gives $d\mid d_1$. The factorization rule then gives $\varphi(d_1)\ge\varphi(d)>\beta$. Because $\beta\in T_1$, the special prime has value at least $\beta$, contradicting either $\varphi(r)<\beta$ or $\varphi(u)=0$.

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in arXiv:1703.02631v2: §3, Proposition 3.2 and Lemma 3.3, p. 3; §4, Lemma 4.7 and (4.8)–(4.9), pp. 5–6.
