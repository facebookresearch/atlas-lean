# Bounded real certificate coefficients for a finite rich solution set

**Theorem (Raghavendra–Weitz, Theorem 10, as stated).** Let $P$ and $Q$ be equality and inequality polynomials in $n$ real variables. Let $S$ be a finite nonempty set of solutions of the equalities which is [rich up to degree $d$](rich-solution-set-of-a-polynomial-system.md): the spectral gap is at least $\delta>0$, kernel polynomials have equality derivations of degree at most $k$, and every inequality has slack greater than $\varepsilon>0$ on $S$. Suppose $r$ is nonnegative on $S$ and has a degree-$d$ SoS proof from $P,Q$. The paper concludes that $r$ has a proof of degree at most $k$ in which each polynomial has coefficients of absolute value bounded by

$$2^{\operatorname{poly}(n^k,\log(1/\delta),\log(1/\varepsilon))}.$$

The size convention matters: §2.1 bounds the solution coordinates by $2^{\operatorname{poly}(n^d)}$, and the proof invokes input-size bounds on $P$ and $r$ of the same form and $d\le k$. With $k=O(d)$ and $1/\delta,1/\varepsilon\le2^{\operatorname{poly}(n^d)}$, the paper describes the cost as $\operatorname{poly}(n^d)$ bits per coefficient. A magnitude bound alone is not an exact rational encoding: it does not bound denominators or provide a rounding theorem.

## Depends on

- [Richness for a finite solution set](rich-solution-set-of-a-polynomial-system.md). The lower bounds $\delta$ and $\varepsilon$ are both strictly positive.
- [Certificate of polynomial nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) and the real PSD Gram representation of a sum of squares.

## Proof depends on


- Definition 5 and the projection argument in Theorem 10: remove kernel components using equality derivations; bound projected PSD matrices by averaging over $S$ and using the spectral gap and robustness.
- The final multiplier system is bounded by a Cramer’s-rule argument. Controlling the denominators of its minors and retaining the stated degree $k$ in the kernel correction are proof obligations. The restricted calculation below does not establish those two conclusions for unrestricted real input data.
- [Gram projection preserves a polynomial modulo the equality constraints](sos-gram-projection-mod-equalities.md)
- [A trace bound for Gram matrices supported on the moment-matrix image](sos-gram-trace-bound.md)

## Expansion

**Restricted real-coefficient calculation.** Let $P=(p_i)_{i=1}^m$ be a finite list of integer-coefficient equality polynomials and $Q=(q_j)_{j=1}^{\ell}$ a finite list of real inequality polynomials in $n$ variables. Let $S$ be finite, nonempty, and $(\delta,k,\varepsilon)$-rich up to degree $d$, with $\delta,\varepsilon>0$. Suppose $r$ is real of degree at most $d$ and has a certificate of degree at most $d$. Let $A\ge1$ bound the absolute values of all coefficients of $P,Q,r$ and all coordinates of points of $S$. Put $e=\max(\{0\}\cup\{\deg q_j:q_j\ne0\})$, $D=d+\max(d,k)+e$, $V=\binom{n+d}{d}$, and $U=\binom{n+D}{D}$. Define

$$H=VA^{d+1}\max(1,1/\delta)\max(1,1/\varepsilon),\qquad B=A+V^2H(1+\ell A).$$

There are real positive semidefinite Gram matrices $C,C_1,\ldots,C_\ell$ on $v_d$ and real polynomials $\lambda_i$ satisfying

$$r=v_d^{\mathsf T}Cv_d+\sum_{j=1}^{\ell}q_jv_d^{\mathsf T}C_jv_d+\sum_{i=1}^m\lambda_i p_i.$$

Every Gram entry is bounded in absolute value by $H$, every multiplier coefficient by $U!A^{U-1}B$, and each nonzero certificate term has total degree at most $D$.

- The [projection identity](sos-gram-projection-mod-equalities.md) absorbs the change in each Gram block into equality terms of degree at most $d+k$ before weighting. Multiplying the correction for a weighted block by its nonzero $q_j$ gives degree at most $d+k+e$. The projected square terms have degree at most $2d+e$, so the new certificate has degree at most $D$.
- Evaluation on $S$ is unchanged. The mean of $r$ on $S$ is at most $VA^{d+1}$. The [trace bound](sos-gram-trace-bound.md) therefore bounds each positive semidefinite block's trace by $H$, and its trace bounds the absolute value of each entry.
- The residual equality identity is feasible using multiplier monomials whose products with the corresponding nonzero $p_i$ have degree at most $D$. Coefficient comparison gives at most $U$ rows, with integer matrix entries of absolute value at most $A$. The residual coefficients are bounded by $B$: for each ordered pair of monomials from $v_d$, at most one coefficient of a given $q_j$ contributes to a specified output monomial. Choose independent columns spanning the column space and a nonsingular row minor of rank $s\le U$, setting the other unknowns to zero. The minor has determinant of absolute value at least one. Cramer's rule and the determinant expansion give $s!A^{s-1}B\le U!A^{U-1}B$ for the absolute values of the selected coefficients. When the rank is zero, take all multipliers zero.

**Scope of the calculation.** The degree bookkeeping gives $D$, not the degree $k$ stated in Theorem 10. The integer-minor argument does not control Cramer denominators for unrestricted real equality coefficients. For each positive integer $b$, take $P=(2^{-b}x)$, $Q$ empty, $S=\{0\}$, and $r=x$. The moment matrix in the order $(1,x)$ is $\operatorname{diag}(1,0)$, and richness holds for $d=k=1$, $\delta=1$, and any $\varepsilon>0$. Comparing the coefficient of $x$ in a degree-one certificate forces the multiplier to be $2^b$, although all input magnitudes are at most one. This does not rule out bounds that account for encoded input length. A real magnitude bound alone neither bounds rational denominators nor yields a rounding argument.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, §2.1, p. 80:4 (norms and explicitly bounded solutions); Definition 5, p. 80:5 (richness parameters); Theorem 10 and its proof, pp. 80:8–9 (stated degree $k$, coefficient bound and bit interpretation).
