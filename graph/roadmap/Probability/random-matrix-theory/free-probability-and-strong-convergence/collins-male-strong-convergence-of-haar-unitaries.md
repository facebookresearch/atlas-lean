# Collins-Male strong convergence of Haar unitaries

Independent Haar unitaries, together with deterministic matrices that converge strongly, converge strongly to free Haar unitaries free from the deterministic limit.

**Theorem (Collins and Male).** Let $r,s\ge1$ and for each $n$ let $U_1^{(n)},\dots,U_r^{(n)}$ be independent Haar-distributed unitary $n\times n$ matrices, independent of a family $Y^{(n)}=(Y_1^{(n)},\dots,Y_s^{(n)})$ of $n\times n$ matrices (possibly random) that converges strongly in distribution to a family $y=(y_1,\dots,y_s)$ in a $C^*$-probability space $(\mathcal A,\tau)$ with faithful trace: for every noncommutative polynomial $Q$, $\frac1n\operatorname{tr}Q(Y^{(n)},Y^{(n)*})\to\tau(Q(y,y^*))$ and $\|Q(Y^{(n)},Y^{(n)*})\|\to\|Q(y,y^*)\|$ almost surely. Let $u_1,\dots,u_r$ be Haar unitaries, free from each other and from $y$, in a $C^*$-probability space with faithful trace. Then almost surely, for every noncommutative polynomial $P$,

$$
\frac1n\operatorname{tr}P\big(U^{(n)},U^{(n)*},Y^{(n)},Y^{(n)*}\big)\to\tau\big(P(u,u^*,y,y^*)\big),\qquad\big\|P\big(U^{(n)},U^{(n)*},Y^{(n)},Y^{(n)*}\big)\big\|\to\big\|P(u,u^*,y,y^*)\big\|,
$$

that is, $(U^{(n)},Y^{(n)})$ converges strongly in distribution to $(u,y)$.

## Expansion

Convergence of traces is Voiculescu's asymptotic freeness of Haar unitaries and independent matrices. For the norms, Collins and Male couple each Haar unitary with a GUE matrix: their Lemma 3.1 couples self-adjoint variables and Hermitian matrices through cumulative distribution functions, so that a Hermitian matrix with Haar eigenvectors and a spectrum of uniform type is a quantile transform of a GUE matrix sharing its eigenvectors; Lemma 3.2 transfers strong convergence to these matrices, and Haar unitaries are then obtained from them by continuous functional calculus. Male's extension of the Haagerup-Thorbjørnsen theorem gives strong convergence of independent GUE matrices together with $Y^{(n)}$, and strong convergence is stable under continuous functional calculus. Pages needed: the quantile coupling of self-adjoint variables and Hermitian matrices, strong convergence of GUE plus deterministic matrices, and stability under functional calculus.

## Depends on

- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)
- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)

## Proof depends on

- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)
- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Haagerup-Thorbjørnsen strong asymptotic freeness of GUE matrices](haagerup-thorbjornsen-strong-asymptotic-freeness.md)

## Sources

- B. Collins and C. Male, The strong asymptotic freeness of Haar and deterministic matrices, Annales Scientifiques de l'École Normale Supérieure 47(1) (2014), 147-163, Theorem 1.4 and Section 3 (Lemmas 3.1-3.2), <https://doi.org/10.24033/asens.2211>
