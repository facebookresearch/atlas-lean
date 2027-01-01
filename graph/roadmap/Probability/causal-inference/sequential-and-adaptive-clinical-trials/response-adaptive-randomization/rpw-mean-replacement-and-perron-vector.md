# Mean replacement and Perron vector of the two-colour urn

In the [randomized play-the-winner urn](randomized-play-the-winner-urn-model.md), put $q_A=1-p_A$, $q_B=1-p_B$ and assume $q_A,q_B>0$. Write $U(n)=(U_A(n),U_B(n))$ as a row vector, $S_n=U_A(n)+U_B(n)$, and $S_0=u_A+u_B$. The total mass obeys $S_n=S_0+n\beta$ pointwise. With rows indexed by the drawn colour and columns by the colour added, the mean replacement matrix is

$$
H=\beta\begin{pmatrix}p_A&q_A\\q_B&p_B\end{pmatrix}.
$$

In particular, the conditional mean increment given the history $\mathcal F_n$ is $(U(n)/S_n)H$ almost surely. The matrix is nonnegative and irreducible. Its simple Perron eigenvalue is $\beta$, the other eigenvalue is $\beta(1-q_A-q_B)$, and its unique nonnegative left eigenvector at $\beta$ with coordinates summing to one is

$$
v=\left(\frac{q_B}{q_A+q_B},\frac{q_A}{q_A+q_B}\right).
$$

The Perron eigenvalue need not be strictly largest in modulus: if $q_A=q_B=1$, the other eigenvalue is $-\beta$.

## Depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)

## Proof depends on

- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Taking out what is known](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- Z. D. Bai and F. Hu, [*Asymptotics in randomized urn models*](https://arxiv.org/abs/math/0503521v1), *Annals of Applied Probability* 15 (2005), 914–940, §1 for the row-vector update, (2.1) for conditional mean replacement, and §5.1 for the two-colour matrix, eigenvalues and normalized left eigenvector. Here the unit replacement of the source is scaled by $\beta$; the eigenvalue and conditional increment scale by the same factor.
- P. C. Matthews and W. F. Rosenberger, [*Variance in randomized play-the-winner clinical trials*](https://math.gmu.edu/~pseshaiy/publications/spl_1997.pdf), *Statistics & Probability Letters* 35 (1997), 233–240, §1, pp. 233–234, for exactly one reinforcement of size $\beta$ at each step.
