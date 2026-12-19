# Augmentation rank is the sum of the Hattori–Stallings trace coordinates

**Lemma (a consequence of the augmentation diagram in Berrick–Chatterji–Mislin, §2, p. 4 of the arXiv version).** Let $G$ be a discrete group and $\operatorname{Cl}(G)$ its set of conjugacy classes. The complex group algebra $\mathbb C[G]$ consists of finite sums $\sum_{g\in G} a_g g$ with $a_g\in\mathbb C$, with multiplication given by bilinear extension of the group product. The augmentation homomorphism $\varepsilon:\mathbb C[G]\to\mathbb C$ sends such a sum to $\sum_{g\in G}a_g$.

For a unital ring $A$, let $K_0(A)$ be the Grothendieck group of finitely generated projective left $A$-modules. Extension of scalars along $\varepsilon$ induces $K_0(\varepsilon):K_0(\mathbb C[G])\to K_0(\mathbb C)$, where $K_0(\mathbb C)$ is identified with $\mathbb Z$ by dimension. The Hattori–Stallings trace is the homomorphism $\operatorname{HS}:K_0(\mathbb C[G])\to\bigoplus_{C\in\operatorname{Cl}(G)}\mathbb C$ defined as follows. Given an idempotent matrix $M=(m_{ij})$ of size $n$, let $[M]$ be the class of the image of right multiplication by $M$ on the free left module of row vectors. If $m_{ii}=\sum_{g\in G}a_{i,g}g$, the $C$-coordinate $\operatorname{HS}_C([M])$ is $\sum_{i=1}^n\sum_{g\in C}a_{i,g}$. The formula extends additively to $K_0(\mathbb C[G])$. Only finitely many coordinates are nonzero for each matrix, and hence for each class $u\in K_0(\mathbb C[G])$. With the integer on the left viewed in $\mathbb C$,

$$
K_0(\varepsilon)(u)=\sum_{C\in\operatorname{Cl}(G)}\operatorname{HS}_C(u).
$$

**Proof.** For a unital $\mathbb C$-algebra $A$, let $[A,A]$ be the complex span of the commutators $ab-ba$ for $a,b\in A$, and write $\operatorname{HH}_0(A)=A/[A,A]$. The universal trace $A\to\operatorname{HH}_0(A)$ is the quotient map. It induces $T_A:K_0(A)\to\operatorname{HH}_0(A)$ by taking the sum of an idempotent representative's diagonal entries modulo $[A,A]$. Block sums add these traces. Isomorphic projective images have idempotent representatives of the form $XY$ and $YX$ for rectangular matrices $X,Y$ representing the isomorphism and its inverse extended by the projections; their diagonal sums differ by a sum of commutators. This gives a well-defined homomorphism on the Grothendieck group.

For $A=\mathbb C[G]$, summing coefficients within each conjugacy class identifies $\operatorname{HH}_0(\mathbb C[G])$ with $\bigoplus_{C\in\operatorname{Cl}(G)}\mathbb C$: the commutator subspace is spanned by differences of conjugate group elements. Under this identification $T_{\mathbb C[G]}$ is $\operatorname{HS}$, and the map $\operatorname{HH}_0(\varepsilon)$ induced by $\varepsilon$ sends each conjugacy-class basis vector to $1$ in $\operatorname{HH}_0(\mathbb C)=\mathbb C$. It therefore sums the finitely many nonzero coordinates.

Applying $\varepsilon$ entrywise to an idempotent representative induces extension of scalars, and applying it to the diagonal sum gives the same result as summing the augmented diagonal entries. Thus

$$
\operatorname{HH}_0(\varepsilon)\circ T_{\mathbb C[G]}=T_{\mathbb C}\circ K_0(\varepsilon).
$$

For a nonnegative integer $d$, the class $[\mathbb C^d]$ has identity matrix representative $I_d$, so $T_{\mathbb C}([\mathbb C^d])=\operatorname{tr}(I_d)=d$. Hence the right-hand composite is augmentation rank viewed in $\mathbb C$, and the left-hand composite is the sum of the trace coordinates.

## Sources

- A. J. Berrick, I. Chatterji and G. Mislin, *From acyclic groups to the Bass conjecture for amenable groups*, Math. Ann. 329 (2004), 597–621, <https://doi.org/10.1007/s00208-004-0521-6>: §1, p. 1 (matrix representatives and the conjugacy-class quotient), and §2, pp. 3–4 of [arXiv:1004.1941v1](https://arxiv.org/abs/1004.1941v1), especially the augmentation diagram and the description of the Hattori–Stallings trace on p. 4.
