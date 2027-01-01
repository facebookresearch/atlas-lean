# Annihilator localization of a partial Morava K-theory quotient

Fix a prime $p$, an integer $n\ge 2$, and a finite $p$-local spectrum $X$. In the $MU_{(p)}$ cofiber construction of $K(n)$, do not kill $v_{n-1}$, and still invert $v_n$. Denote the resulting complex-oriented ring spectrum by $R$. Put $d_i=2(p^i-1)$ for $i>0$, so that $|v_i|=d_i$. Then

$$
\pi_*R=\mathbb F_p[v_{n-1},v_n^{\pm1}],\qquad R/v_{n-1}\simeq K(n),
$$

where the quotient denotes the cofiber of multiplication by $v_{n-1}$. Let $a,b$ be the least positive pair satisfying $a d_{n-1}=b d_n$, and put $t=v_{n-1}^a v_n^{-b}$. If $K(n)_*X=0$, there is a nonzero $f(t)\in\mathbb F_p[t]$ divisible by $t$ such that $A=R[f(t)^{-1}]$ is nonzero, has formal group of exact height $n-1$, and satisfies $A\wedge X\simeq 0$.

## Proof sketch

Use the relative smash over $MU_{(p)}$ of the cofibers of multiplication by $p$ and by all polynomial generators other than the chosen $v_{n-1}$ and $v_n$. Each finite stage kills a regular sequence of coefficient elements, so its homotopy groups are the corresponding quotient. Passage to the filtered colimit and inversion of $v_n$ give the stated coefficient ring. Taking the omitted $v_{n-1}$ cofiber recovers $K(n)$.

Let $B=\pi_*R$ and $M=\pi_*(R\wedge X)$. Finite cell induction and retracts show that $M$ is a finitely generated graded $B$-module: the long exact sequence of a cell attachment expresses its new homology as an extension of a kernel by a cokernel of maps of finitely generated modules over the noetherian ring $B$. For any integer $k$, a monomial of degree $k$ has the form $v_{n-1}^i v_n^j$ with $i\ge 0$, $j\in\mathbb Z$, and $i d_{n-1}+j d_n=k$. If such monomials exist, start with the one having smallest $i$; all the others are its products by successive powers of $t$. Hence $B_0=\mathbb F_p[t]$, and each $B_k$ is zero or free of rank one over $B_0$. Taking degree $k$ in a finite homogeneous generating set for $M$ shows that $M_k$ is finitely generated over $B_0$.

The cofiber sequence and the hypothesis $K(n)_*X=0$ make multiplication by $v_{n-1}$ an isomorphism from $M_k$ to $M_{k+d_{n-1}}$ for every $k$. Since $v_n$ already acts invertibly, $t$ acts invertibly on $M_k$. Localize at the prime ideal $(t)$ of $B_0$. Nakayama's lemma gives $(M_k)_{(t)}=0$, so finite generation gives a polynomial outside $(t)$ that annihilates $M_k$: take a product of denominators killing its generators. Multiply these annihilators for $0\le k<d_n$. Multiplication by $v_n$ identifies degrees a period apart, so the product kills all of $M$. Multiplying once more by $t$ gives the required nonzero $f(t)$.

For a sufficiently large integer $N$, the product $f(t)v_n^N$ is a homogeneous polynomial in $v_{n-1}$ and $v_n$ and lifts to a homogeneous coefficient of $MU_{(p)}$. Invert that lift on $R$; since $v_n$ is already a unit, this is localization at $f(t)$. Homotopy groups of the localization telescope compute ordinary module localization, so $\pi_*A=B[f(t)^{-1}]\ne 0$ and $\pi_*(A\wedge X)=M[f(t)^{-1}]=0$. In the localized coefficient ring, $t$ is a unit because it divides the unit $f(t)$. Thus $v_{n-1}$ is a unit, whereas $p$ and all positive-height generators below $v_{n-1}$ vanish. These are precisely the coefficient conditions for exact height $n-1$.

## Depends on

- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)
- [Morava K-theory](morava-k-theory.md)
- [Height of a formal group law](../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)

## Proof depends on

- [Relative smash product of module spectra](relative-smash-of-module-spectra.md), for the cofiber construction.
- [Height strata in p-typical coordinates](height-strata.md), for the coefficient criterion for exact height.
- Finite cell induction, Nakayama's lemma, and the computation of localization by a telescope.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Math 252x Lecture 26 (2010), Lemma 4 and its proof, pp. 1–2.
