# Coulson's integral formula for total π-electron energy

The graph energy $E(G)=\sum_i|\lambda_i|$, which gives the graph-dependent term in the total Hückel $\pi$-electron energy $n\alpha+\beta E(G)$ when $\beta<0$ and $n$ electrons doubly occupy every bonding orbital and leave every antibonding orbital empty, equals an absolutely convergent integral of the characteristic polynomial along the imaginary axis.

Let $G$ be a finite simple graph with $n\ge1$ vertices, $m$ edges, adjacency eigenvalues $\lambda_1,\dots,\lambda_n$ and characteristic polynomial $\phi(G,x)=\det(xI-A)=\sum_{k=0}^{n}a_kx^{n-k}$. Let $E(G)=\sum_{i=1}^{n}|\lambda_i|$. Then

$$E(G)=\frac1\pi\int_{-\infty}^{\infty}\Big(n-\frac{\mathrm{i}x\,\phi'(G,\mathrm{i}x)}{\phi(G,\mathrm{i}x)}\Big)\,dx,$$

where the integrand, $\sum_j\lambda_j/(\lambda_j-\mathrm{i}x)$ with the terms for $\lambda_j=0$ read as $0$, is continuous on $\mathbb R$ (its value at $x=0$ is $\operatorname{rank}A$) and absolutely integrable, because $\operatorname{tr}A=0$. Equivalently, in real form,

$$E(G)=\frac{1}{2\pi}\int_{-\infty}^{\infty}\frac{1}{x^{2}}\ln\Big[\Big(\sum_{j\ge0}(-1)^ja_{2j}x^{2j}\Big)^{2}+\Big(\sum_{j\ge0}(-1)^ja_{2j+1}x^{2j+1}\Big)^{2}\Big]dx,$$

whose integrand extends continuously to $x=0$ with value $2m$.

## Context

Graduate quantum chemistry. With $H=\alpha I+\beta A$, $\beta<0$ and $n$ electrons, every bonding orbital doubly occupied and every antibonding orbital empty, the total $\pi$-energy is $n\alpha+\beta E(G)$, so $E(G)$ carries the topology dependence. Coulson's formula is the standard tool for comparing energies of isomers through their characteristic polynomials.

## Depends on

- [Graph energy](graph-energy.md)

## Proof depends on

- [Sachs' coefficient theorem for molecular characteristic polynomials](sachs-coefficient-theorem.md)

## Proof sketch

Logarithmic differentiation gives $n-\mathrm{i}x\phi'(\mathrm{i}x)/\phi(\mathrm{i}x)=\sum_j\lambda_j/(\lambda_j-\mathrm{i}x)=\sum_j\big(\lambda_j^2+\mathrm{i}\lambda_jx\big)/(\lambda_j^2+x^2)$. The real parts integrate to $\sum_j\pi|\lambda_j|$. The imaginary part is odd in $x$ and, since $\sum_j\lambda_j=0$, equals exactly $-\sum_j\lambda_j^3/\big(x(\lambda_j^2+x^2)\big)$, which is $O(x^{-3})$ at infinity and bounded near $0$, so it is absolutely integrable with integral $0$. For the real form, $|x^n\phi(\mathrm{i}/x)|^2=\prod_j(1+\lambda_j^2x^2)$ and $\int_{-\infty}^{\infty}x^{-2}\ln(1+\lambda^2x^2)\,dx=2\pi|\lambda|$; expanding $x^n\phi(\mathrm{i}/x)=\mathrm{i}^n\sum_ka_k(-\mathrm{i})^kx^k$ separates the even and odd coefficients into the two squares. Near $0$ the bracket is $1-2a_2x^2+O(x^4)$ (as $a_1=0$) and $a_2=-m$ by Sachs' theorem.

## Sources

- C. A. Coulson, *On the calculation of the energy in unsaturated hydrocarbon molecules*, Mathematical Proceedings of the Cambridge Philosophical Society 36(2) (1940) 201–203. <https://doi.org/10.1017/s0305004100017175>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, Ch. 12, *Thermodynamic Stability of Conjugated Molecules*, pp. 135–154. <https://doi.org/10.1007/978-3-642-70982-1>
