# Degree tests before and after the first small remainder

Let $p$ be prime and $d\ge n\ge 1$ be integers. For $e\ge 1$ write $np^e=d b_e+r_e$
with $0\le r_e<d$. For $0<t\le 1$ put $N_e(t)=\lceil p^e t\rceil-1$, the largest integer
strictly less than $p^e t$. Put $\lambda=n/d$. Then

$$
dN_e(\lambda)>n(p^e-1)\quad\Longleftrightarrow\quad 0<r_e<n.
$$

Let $L$ be the first index satisfying this test, if one exists. Set $t=\lambda$ if there
is no such index and $t=b_L/p^L$ otherwise. Then $0<t\le\lambda$ and

$$
dN_e(t)\le n(p^e-1)\qquad\text{for every }e\ge1.
$$

In the second case $N_e(t)=b_Lp^{e-L}-1$ for $e\ge L$.

## Depends on

- Euclidean division by a positive integer and the ceiling function.

## Proof depends on

- Monotonicity of the ceiling function.

## Expansion

Compare the degree test with Lemma 2.5. Check the zero remainder case and the strict
truncation of the new ratio at the first failed index.

## Sources

Karen E. Smith and Adela Vraciu, *Values of the F-pure threshold for homogeneous polynomials*,
arXiv:2207.11800v1, §2.3, Lemma 2.5, pp. 3–4, and Theorem 4.2, p. 7.
The all-level bound for the chosen ratio is derived here.
