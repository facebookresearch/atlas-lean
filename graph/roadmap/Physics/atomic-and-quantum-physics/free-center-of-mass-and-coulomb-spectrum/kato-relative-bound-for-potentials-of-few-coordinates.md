# Potentials of at most three coordinates have relative bound zero

Let $1\le d\le3$, let $N\ge1$ be an integer and let $n=Nd$. Let $V$ be a real-valued function on $\mathbb R^d$ that is the sum of an essentially bounded function vanishing at infinity (for every $\varepsilon>0$ it is bounded by $\varepsilon$ almost everywhere outside some ball) and a square-integrable function. Let $U$ be an orthogonal linear map of $\mathbb R^n$ and let $y(x)\in\mathbb R^d$ be the first $d$ coordinates of $Ux$. On $L^2(\mathbb R^n)$ let $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$, and let $V_y$ be the maximal multiplication operator by $V(y(x))$. Then $D(H_0)\subseteq D(V_y)$ and $V_y$ has $H_0$-bound zero: for every $a>0$ there is $b\ge0$ with $\|V_yf\|\le a\|H_0f\|+b\|f\|$ for all $f\in H^2(\mathbb R^n)$.

## Depends on

- [Self-adjointness of the free Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md): the operator $H_0$ on $H^2(\mathbb R^n)$.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): operators with domains.

## Proof depends on

None.

## Expansion

- Prove that for every $a>0$ there is $b\ge0$ with $\|V_y\psi\|^2\le a^2\|\Delta_1\psi\|^2+b^2\|\psi\|^2$ for every Schwartz function $\psi$ on $\mathbb R^n$, where $\Delta_1$ is the Laplacian in the coordinates $y$; the orthogonal change of variables preserves both the inner product of $L^2(\mathbb R^n)$ and $H_0$ (stated without proof in Teschl, 2014, §11.1, proof of Theorem 11.1, p. 277).
- Prove that $\|\Delta_1\psi\|\le\|H_0\psi\|$ for every Schwartz function $\psi$, since $\sum_{j\le d}p_j^2\le\sum_{j\le n}p_j^2$ under the Fourier transform (Teschl, 2014, §11.1, proof of Theorem 11.1, p. 277).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014; §11.1, Theorem 11.1 (Kato) with proof, p. 277, which treats a finite sum of such potentials and adds that $C_c^\infty(\mathbb R^n)$ is a core; §10.1, Theorem 10.2, p. 258.
