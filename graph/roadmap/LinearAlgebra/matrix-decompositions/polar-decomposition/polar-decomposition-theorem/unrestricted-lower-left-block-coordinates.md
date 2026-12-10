# Block polar coordinates for the special pseudo-orthogonal group

Let $p,q\geq 1$ and $J=\operatorname{diag}(-I_p,I_q)$. A special pseudo-orthogonal transformation is a real $(p+q)\times(p+q)$ matrix $g$ with $g^{\mathsf T}Jg=J$ and $\det g=1$ whose upper-left $p\times p$ block has positive determinant; these matrices form the group written $\mathrm{SO}(p,q)$ by Ungar. For a real $q\times p$ matrix $C$ put

$$S=(I_p+C^{\mathsf T}C)^{1/2},\qquad T=(I_q+CC^{\mathsf T})^{1/2},$$

using positive-definite square roots. A real $(p+q)\times(p+q)$ matrix $g$ is a special pseudo-orthogonal transformation if and only if

$$g=\begin{pmatrix}U&0\\0&I_q\end{pmatrix}\begin{pmatrix}S&C^{\mathsf T}\\ C&T\end{pmatrix}\begin{pmatrix}I_p&0\\0&V\end{pmatrix}$$

for some $U\in\mathrm{SO}(p)$, real $q\times p$ matrix $C$ and $V\in\mathrm{SO}(q)$, and then the triple $(U,C,V)$ is unique.

## Expansion

Derived here, not stated by the cited sources. **The full indefinite orthogonal group.** Multiplying out, the matrix above is

$$\begin{pmatrix}US&UC^{\mathsf T}V\\ C&TV\end{pmatrix},$$

so its lower-left block is $C$, which can be any real $q\times p$ matrix: **the lower-left block is a free coordinate**. Allowing $U$ and $V$ to be any orthogonal matrices gives the whole indefinite orthogonal group $O(p,q)=\{g:g^{\mathsf T}Jg=J\}$, with its embedded real matrix-group structure. Write $g=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$, with $A$ of size $p\times p$. The map

$$O(p)\times\mathbb R^{q\times p}\times O(q)\longrightarrow O(p,q),\qquad
(U,C,V)\longmapsto\begin{pmatrix}US&UC^{\mathsf T}V\\ C&TV\end{pmatrix}$$

is a diffeomorphism of manifolds, not an assertion about a direct product of groups, and $U$ and $V$ are the orthogonal polar factors of $A$ and $D$. The four components of $O(p,q)$ are distinguished by $(\operatorname{sgn}\det A,\operatorname{sgn}\det D)$. Exactly two of them have determinant $+1$; only the $(+,+)$ component contains the identity, and it is the group of the statement above.

First complete a rectangular matrix to a square one. In singular-value bases for $C$, the identity $SC^{\mathsf T}=C^{\mathsf T}T$ amounts to $\sqrt{1+s^2}\,s=s\sqrt{1+s^2}$ for each singular value $s$. Define

$$H(C)=\begin{pmatrix}S&C^{\mathsf T}\\ C&T\end{pmatrix}.$$

Multiplying out $H(C)^{\mathsf T}JH(C)$ now gives $J$: the diagonal equations are $S^2-C^{\mathsf T}C=I_p$ and $T^2-CC^{\mathsf T}=I_q$, and the off-diagonal blocks vanish. In the same bases, $H(C)$ has blocks with diagonal entries $\sqrt{1+s^2}$ and off-diagonal entries $s$, and identity on unpaired directions. Their eigenvalues $\sqrt{1+s^2}\pm s$ are positive and multiply to one. Thus $H(C)$ is positive definite with determinant one. Multiplying it on the left by $\operatorname{diag}(U,I_q)$ and on the right by $\operatorname{diag}(I_p,V)$ gives the displayed matrix, still in $O(p,q)$.

Conversely, $g^{\mathsf T}Jg=J$ implies $g^{-1}=Jg^{\mathsf T}J$, so also $gJg^{\mathsf T}=J$. Reading the diagonal and off-diagonal block equations from the appropriate sides gives

$$A^{\mathsf T}A=I_p+C^{\mathsf T}C,\qquad DD^{\mathsf T}=I_q+CC^{\mathsf T},\qquad A^{\mathsf T}B=C^{\mathsf T}D.$$

In particular $A,D$ are invertible. Their polar decompositions, on the right for $A$ and the left for $D$, give $U=AS^{-1}$ and $V=T^{-1}D$. The last block equation becomes $S U^{\mathsf T}B=C^{\mathsf T}TV=SC^{\mathsf T}V$, forcing $B=UC^{\mathsf T}V$. This gives the inverse in the actual entries of $g$; no logarithm or choice of singular vectors enters it.

Both maps are smooth, including where singular values coincide. Indeed, on the open cone of positive-definite symmetric matrices the derivative of $P\mapsto P^2$ sends $Y$ to $PY+YP$. In orthonormal eigen-coordinates of $P$ it multiplies $Y_{ij}$ by $\lambda_i+\lambda_j>0$, so it is invertible on symmetric matrices. The [inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md) and the uniqueness of the positive root give a smooth square root there. All remaining operations in the two formulas are smooth. The groups here have their embedded structures, so these restrictions of smooth matrix formulas are smooth into the indicated groups.

Shrinking $C$ to $(1-t)C$ in these coordinates retracts the group onto $\operatorname{diag}(O(p),O(q))$, fixing that subgroup throughout. In $O(k)$ each determinant fibre is path connected: a determinant-one element has real orthogonal normal form in rotation blocks and fixed directions (pair any $-1$ eigenlines), so shrink each angle to zero; multiplication by a fixed reflection gives the other fibre. This includes $k=1$, where the fibres are points. Since $S,T$ have positive determinant, the two signs are precisely $\det U,\det V$; they cannot change along a path, and all four choices occur. Block-diagonal representatives multiply their signs coordinatewise, so the component group is $(\mathbb Z/2)^2$.

For example, take $p=q=2$, $C=\operatorname{diag}(3/4,0)$ and $U=V=\operatorname{diag}(-1,1)$. The result is

$$\begin{pmatrix}-5/4&0&3/4&0\\0&1&0&0\\3/4&0&-5/4&0\\0&0&0&1\end{pmatrix}.$$

It has determinant $+1$ but both diagonal blocks have negative determinant. It cannot be joined to the identity even inside $O(2,2)$.

This makes explicit, with the lower-left block as the Euclidean coordinate, the homeomorphism $O(p,q)\simeq O(p)\times O(q)\times\mathbb R^{pq}$ and the component group $\mathbb Z/2\times\mathbb Z/2$ in Paulin's table (see the Sources).

## Depends on

- [Polar decomposition of invertible real matrices](polar-decomposition-gl-real.md): its positive-definite symmetric factor is the square root used in the statement, and its orthogonal factor recovers $U$ and $V$ from the diagonal blocks.

## Proof depends on

- [Real singular value decomposition](../../singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): the two square roots on paired singular directions.

## Sources

- A. A. Ungar, “Parametric realization of the Lorentz transformation group in pseudo-Euclidean spaces”, *Journal of Geometry and Symmetry in Physics* 38 (2015), 39–108, doi:10.7546/jgsp-38-2015-39-108. The refereed version of the preprint cited next. Locators are those of arXiv:1505.02301v1.
- A. A. Ungar, “Parametric realization of the Lorentz transformation group in pseudo-Euclidean spaces”, preprint arXiv:1505.02301v1 (2015), [Definition 7 and Theorem 8, formula (81), p. 13](https://arxiv.org/pdf/1505.02301v1#page=13), with the form $\operatorname{diag}(I_m,-I_n)$ in place of $J$, which defines the same group; Lemma 1, (53)–(54), p. 8, gives the identities $CS=TC$ and $C^{\mathsf T}T=SC^{\mathsf T}$.
- Frédéric Paulin, [*Introduction aux groupes de Lie pour la physique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=18), lecture notes, Université Paris-Saclay, 2023–2024: §1.1, Proposition 1.5, pp. 18–19, on the embedded matrix groups, $O(p,q)$ included; Theorem 1.8 and Corollary 1.9, pp. 20–23, the polar decomposition of $\mathrm{GL}_n(\mathbb R)$ and, in the table of Corollary 1.9, the homeomorphism $O(p,q)\simeq O(p)\times O(q)\times\mathbb R^{pq}$ and $\pi_0\,O(p,q)=\mathbb Z/2\mathbb Z\times\mathbb Z/2\mathbb Z$, whose proof for $O(p,q)$ is referred to Mneimné–Testard. Exercise E.1(4), p. 13, and the indication for it on p. 50 give the smoothness of the positive-definite square root, via the logarithm.
