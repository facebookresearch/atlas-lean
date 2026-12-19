# Extending an abelian character over its stabilizer

Suppose the finite group $H$ acts by automorphisms on the finite abelian group $A$, via a group homomorphism $\alpha:H\to\operatorname{Aut}(A)$. On $\widehat A=\operatorname{Hom}(A,\mathbb C^\times)$ use the action $(h\cdot y)(a)=y(\alpha(h^{-1})(a))$ for every $h\in H$, $y\in\widehat A$ and $a\in A$. Given $x\in\widehat A$, write $H_x$ for its stabilizer in $H$, and form $A\rtimes H_x$ using the restriction of $\alpha$ to $H_x$.

There is a group homomorphism $\widetilde x:A\rtimes H_x\to\mathbb C^\times$ satisfying
$$
\widetilde x(a,s)=x(a)\qquad(a\in A,\ s\in H_x)
$$
and whose restriction along $a\mapsto(a,1)$ is $x$. Let $V=\mathbb C_{\widetilde x}$ be the complex representation on $\mathbb C$ in which $g\in A\rtimes H_x$ acts by multiplication by $\widetilde x(g)$. Then $\dim_{\mathbb C}V=1$ and its character satisfies $\chi_V(g)=\widetilde x(g)$ for every $g\in A\rtimes H_x$, with the values of $\widetilde x$ viewed in $\mathbb C$.

## Sources

- T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, [*Homogeneous spaces of semidirect products and finite Gelfand pairs*](https://arxiv.org/pdf/2405.08371v1), arXiv:2405.08371v1, §4, p. 9, equation (4.1) and the extension immediately following it ([journal publication](https://doi.org/10.1007/s11139-025-01220-5)).

- G. Venkataraman, [*On irreducibility of induced modules and an adaptation of the Wigner–Mackey method of little groups*](https://arxiv.org/pdf/0908.0026v1), arXiv:0908.0026v1, §4, p. 8, construction before Theorem 4.1 (extension trivial on $H_x$).
- A. Singh, *Representation Theory of Finite Groups*, arXiv:1001.0462v2, Chapter 21, p. 97, before Theorem 21.3.
