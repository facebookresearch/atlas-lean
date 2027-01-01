# Sen's change-of-basis formula for Galois matrices

**Lemma (Fontaine–Ouyang, §4.4.1, proof of Theorem 4.47, p. 107).** Let $K$ be a complete discretely valued field of characteristic $0$ with algebraically closed residue field of characteristic $p$. Let $C$ be the completion of an algebraic closure $\bar K$, let $G_K=\operatorname{Gal}(\bar K/K)$, and let $V$ be a $d$-dimensional continuous $\mathbb Q_p$-representation of $G_K$. Give $W=C\otimes_{\mathbb Q_p}V$ its induced semilinear action. Write $K_\infty/K$ for the cyclotomic $\mathbb Z_p$-extension, $\Gamma=\operatorname{Gal}(K_\infty/K)$, and $W_\infty$ for the Sen decompletion of $W$ over $K_\infty$, on which the $G_K$-action factors through $\Gamma$.

Let $\chi$ be the cyclotomic character and $\log$ the $p$-adic logarithm. Normalize the Sen operator $\Theta$ so that for every $w\in W_\infty$ there is an open subgroup of $\Gamma$ for which $\sigma(w)=\exp(\log\chi(\sigma)\Theta)(w)$ whenever $\sigma\in G_K$ has image in that subgroup. Let $e$ be a $\mathbb Q_p$-basis of $V$ and let $e'$ be a $K_\infty$-basis of $W_\infty$ for which the matrix $T$ defined by $\Theta(e')=e'T$ lies in $M_d(K)$. Write the bases as rows and view both as $C$-bases of $W$. Define $M\in\mathrm{GL}_d(C)$ by $e=e'M$ and $U_\sigma\in\mathrm{GL}_d(\mathbb Q_p)$ by $\sigma(e)=eU_\sigma$.

There is an open subgroup of $\Gamma$ such that for every $\sigma\in G_K$ whose image belongs to that subgroup,

$$
M U_\sigma=\exp\bigl(\log\chi(\sigma)T\bigr)\,\sigma(M),
$$

where $\exp$ on the right is the matrix exponential and $\sigma(M)$ means applying $\sigma$ entrywise.

Indeed, write $\sigma(e')=e'U'_\sigma$. Semilinearity applied to $e=e'M$ yields $\sigma(e)=e'U'_\sigma\sigma(M)$, whereas the definition of $U_\sigma$ gives $\sigma(e)=e'MU_\sigma$. Comparing the two expressions gives $MU_\sigma=U'_\sigma\sigma(M)$. Intersecting the open subgroups in the normalization formula for the finitely many vectors in $e'$ gives a common open subgroup on which $U'_\sigma=\exp(\log\chi(\sigma)T)$.

## Depends on

- [Sen's almost étale descent and decompletion for C-representations](sen-decompletion.md), for $W_\infty$
- [Sen's operator of a C-representation](sen-operator.md), for the local exponential description
- [A basis in which Sen's operator is defined over K](sen-operator-is-defined-over-the-base-field.md), for the choice of $e'$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$ and the cyclotomic extension

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, draft of 2022-05-26, §4.3, Remark 4.32 and Theorem 4.33, (4.17), p. 102, for the normalization and the local exponential action; Proposition 4.38 and Remark 4.39, p. 103, for the basis; §4.4.1, opening of the proof of Theorem 4.47, p. 107, for the matrix comparison. <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>
