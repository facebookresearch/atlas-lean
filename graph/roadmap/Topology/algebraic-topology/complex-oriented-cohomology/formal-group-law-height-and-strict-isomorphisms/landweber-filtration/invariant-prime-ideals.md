# Morava–Landweber invariant prime ideal theorem

Fix a prime $p$. Write $A=BP_*=\mathbb Z_{(p)}[v_1,v_2,\ldots]$ for the
[Brown–Peterson coefficient ring](../../brown-peterson-spectrum.md). Let $F$ be
its universal [$p$-typical law](../../p-typical-formal-groups.md). Use Araki's
generators: $v_0=p$, $|v_i|=2(p^i-1)$, and the $p$-fold sum of $T$ under
$F$ is $[p]_F(T)=v_0T+_F v_1T^p+_F v_2T^{p^2}+_F\cdots$. Set

$$
I_0=(0),\qquad I_n=(v_0,\ldots,v_{n-1})\quad(n\geq 1),\qquad
I_\infty=\bigcup_{n\geq 0}I_n.
$$

Let $\eta_L,\eta_R:A\to\Gamma$ be the units of the
[cooperations](../../bp-cooperations.md) $\Gamma=BP_*BP=A[t_1,t_2,\ldots]$.
A graded left $\Gamma$-comodule is a graded $A$-module $N$ with a counital,
coassociative, degree-zero $A$-linear coaction $N\to\Gamma\otimes_A N$.
Here $\Gamma$ is an $A$-bimodule via $\eta_L$ on the left and $\eta_R$
on the right. On $A$ the coaction is $\eta_L$ under the identification
$\Gamma\otimes_A A\cong\Gamma$.

A homogeneous ideal $J$ is **invariant** if $\eta_R(J)\subseteq\eta_L(J)\Gamma$, equivalently if
$J$ is a subcomodule of $A$. For such $J$, the primitive elements of $A/J$
are the classes of $a$ for which $\eta_L(a)$ and $\eta_R(a)$ agree modulo
$\eta_L(J)\Gamma$.

The invariant prime ideals of $A$ are precisely the $I_n$ for
$n\in\{0,1,2,\ldots,\infty\}$. The primitive subring of $A/I_0$ is
$\mathbb Z_{(p)}$, and that of $A/I_n$ for $0<n<\infty$ is $\mathbb F_p[v_n]$.
For each finite $n\geq 0$ there is a short exact sequence of graded
$\Gamma$-comodules

$$
0\longrightarrow \Sigma^{2(p^n-1)} A/I_n
\xrightarrow{\ \cdot v_n\ } A/I_n
\longrightarrow A/I_{n+1}\longrightarrow 0.
$$

The last nonzero map is the quotient map. The suspension convention is
$(\Sigma^d N)_k=N_{k-d}$ for integers $d,k$; in particular the first
multiplication map, at $n=0$, is multiplication by $p$ without a shift.

## Expansion

- Compute the right unit on the Araki generators from the universal strict $p$-typical isomorphism (Ravenel, (4.3.1)).
- Determine the dependence of $\eta_R(v_{n+j})$ on $t_j$ modulo $I_n$ and $t_1,\ldots,t_{j-1}$ for $j>0$, as in the proof of Ravenel's Theorem 4.3.2(b).

## Depends on

- [The Brown–Peterson spectrum](../../brown-peterson-spectrum.md)
- [p-typical formal group laws](../../p-typical-formal-groups.md)
- [Brown–Peterson cooperations](../../bp-cooperations.md)
- [Integer-graded modules](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Prime ideals](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Quotient rings](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Integer shifts of graded modules](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/shift.md), with $\Sigma^d N=N(-d)$.

## Proof depends on

- [p-typical formal group laws](../../p-typical-formal-groups.md)
- [Strict isomorphisms of formal group laws](../../formal-group-isomorphisms.md)
- [Compatibility of multiplication series with homomorphisms](../n-series-comm.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., online revision of April 29, 2026, Theorems 4.1.18–4.1.19, (4.3.1) and Theorem 4.3.2(a)–(d), p. 118; Definitions A1.1.1–A1.1.2 and A1.1.21 for the conventions, (A2.2.2)–(A2.2.4) and Theorem A2.2.6 for the generators and right unit.
