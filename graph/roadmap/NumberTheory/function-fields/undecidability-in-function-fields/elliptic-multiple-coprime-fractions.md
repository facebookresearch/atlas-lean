# Coprime fractions from elliptic-curve multiples satisfy an integer congruence

Let $C$ be a field of characteristic zero and $K$ a finite extension of $C(t)$ with $t$ transcendental over $C$. Assume every element of $K$ algebraic over $C$ lies in $C$. A prime $\mathfrak q$ means a nontrivial discrete valuation of $K$ trivial on $C$, scaled so its values on $K^\times$ run through $\mathbb Z$; write $\operatorname{ord}_{\mathfrak q}(0)=+\infty$. Its degree is the degree over $C$ of the residue field, the quotient of the ring of elements of nonnegative order by the ideal of elements of positive order. Let $g$ be the genus of the smooth projective curve over $C$ with function field $K$, equivalently the dimension of its space of regular differentials. Let $\mathcal W$ be an infinite set of primes and $\mathfrak p$ a degree-one prime outside $\mathcal W$. Put $R=\{h\in K:\operatorname{ord}_{\mathfrak q}(h)\ge 0\text{ for all }\mathfrak q\notin\mathcal W\}$. Choose a nonconstant $x\in R$ with $\operatorname{ord}_{\mathfrak p}(x)>0$ whose poles are all simple and whose pole degrees sum to at least $2g+2$.

Let $F\in\mathbb Q[T]$ be a separable cubic such that the elliptic curve $Y^2=F(X)$ has no complex multiplication, meaning that over $\overline{\mathbb Q}$ its only algebraic group endomorphisms are integer multiplications. Let $E_x$ be the smooth projective completion of $F(1/x)Y^2=F(X)$ with the chord-and-tangent law and the point at infinity as identity. Assume $E_x(K)=E_x(C(x))$ and that the quotient of this group by the subgroup killed by doubling is infinite cyclic with generator the class of $P=(1/x,1)$.

For a nonzero integer $n$, let $(x_n,y_n)$ be the affine coordinates of the group multiple $[n]P$. Write $x x_n/y_n=\alpha_n/\beta_n$ with $\alpha_n,\beta_n\in C[x]$, $\beta_n\ne 0$, and with a $C[x]$-linear combination of $\alpha_n,\beta_n$ equal to $1$. Suppose $a,b\in R$, $b\ne 0$, satisfy $a/b=x x_n/y_n$ and $Aa+Bb=1$ for some $A,B\in R$. Then $(a,b)=(\varepsilon\alpha_n,\varepsilon\beta_n)$ for some invertible $\varepsilon\in R$, and

$$
a-nb\in xR,\qquad \operatorname{ord}_{\mathfrak p}(b)=0.
$$

Here $xR=\{xw:w\in R\}$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- Laurent Moret-Bailly and Alexandra Shlapentokh, "Diophantine undecidability of holomorphy rings of function fields of characteristic 0", Ann. Inst. Fourier (Grenoble) 59 (2009), 2103–2118, doi:10.5802/aif.2484, arXiv:0805.3458v2, Notation and Assumptions 4.1 and 4.3, Lemma 4.5; Lemma 4.4 for the unexpanded specialization input.
- Jan Denef, "The diophantine problem for polynomial rings and fields of rational functions", Trans. Amer. Math. Soc. 242 (1978), 391–399, Lemma 3.2, cited for the specialization in Moret-Bailly and Shlapentokh’s Lemma 4.4.
