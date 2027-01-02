# The product-functional map from divided powers of derivations

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra. Write $\operatorname{Der}_k(A)$ for the $A$-module of $k$-linear maps $\eta:A\to A$ with $\eta(ab)=a\eta(b)+b\eta(a)$ for all $a,b\in A$. Let $d:A\to\Omega_{A/k}$ be the universal differential. Set $T=\bigoplus_{n\ge0}\operatorname{Hom}_A(\operatorname{Sym}_A^n\Omega_{A/k},A)$, where the symmetric power is the tensor power modulo differences between tensors that differ by a permutation of factors, and the zeroth power is $A$. The product in $T$ of functionals of degrees $r$ and $s$, evaluated on a product of $r+s$ elements of $\Omega_{A/k}$, sums over the $r$-element subsets of the factor positions. Each summand multiplies the first functional on the selected factors by the second functional on the remaining factors. Empty products are $1$.

For a commutative $A$-algebra $B$, let $E(B)$ consist of the formal series $S(t)\in B[[t]]$ with $S(0)=1$ and $S(t+u)=S(t)S(u)$ in independent variables $t,u$. Its $A$-module addition is multiplication of series, and scaling by $a\in A$ substitutes $at$ for $t$. For an $A$-module $V$, the divided-power algebra $\Gamma_A V$ has a universal $A$-linear assignment $v\mapsto\sum_{n\ge0}\gamma_n(v)t^n$ into $E(\Gamma_A V)$. Every $A$-linear map $V\to E(B)$ is obtained by applying a unique $A$-algebra homomorphism $\Gamma_A V\to B$ to the coefficients of that assignment. The generator $\gamma_n(v)$ has degree $n$, and $\gamma_0(v)=1$.

For $\eta\in\operatorname{Der}_k(A)$ let $w_\eta:\Omega_{A/k}\to A$ be the $A$-linear map with $w_\eta(da)=\eta(a)$. For each $n\ge1$, let $z_n(\eta)$ be the functional on $\operatorname{Sym}_A^n\Omega_{A/k}$ induced by the symmetric multilinear product of $n$ values of $w_\eta$, and put $z_0(\eta)=1$. The series with these coefficients give an $A$-linear map $\eta\mapsto\sum_{n\ge0}z_n(\eta)t^n$ into $E(T)$: the shuffle rule gives the binomial coefficient for a product of two coefficients of the same series, and expansion over subsets gives the series for a sum of derivations. Scaling a derivation by $a$ scales its degree-$n$ coefficient by $a^n$.

Define $\phi:\Gamma_A\operatorname{Der}_k(A)\to T$ as the graded $A$-algebra map induced by this assignment. Thus, for $n\ge1$ and all $a_1,\ldots,a_n\in A$,

$$
\phi(\gamma_n(\eta))(da_1\cdots da_n)=\prod_{i=1}^n\eta(a_i).
$$

In degree zero $\phi$ is the identity on $A$.

## Depends on

- [Module of Kähler differentials](../../differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

None.

## Sources

- Luis Narváez Macarro, "Hasse–Schmidt derivations, divided powers and differential smoothness", Annales de l’Institut Fourier 59 (2009), 2979–3014, doi:10.5802/aif.2513; arXiv:0903.0246v1, Definition (1.3.1) and Proposition (1.3.2), pp. 9–10; (7)–(9), p. 11; Remark (1.3.9), p. 14.
