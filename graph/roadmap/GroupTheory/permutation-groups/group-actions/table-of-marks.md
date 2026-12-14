# Table of marks of a finite group

The mark of a subgroup $H$ of a finite group $G$ on a finite $G$-set is the number of points fixed by every element of $H$; the table of marks records the marks of representatives of the conjugacy classes of subgroups on the transitive $G$-sets $G/K$.

Let $G$ be a finite group [acting](group-action.md) on a finite set $Y$. For a subgroup $H\le G$, the *mark* of $H$ on $Y$ is

$$\beta_Y(H)=\lvert\{y\in Y:\ h\cdot y=y\ \text{for all}\ h\in H\}\rvert ,$$

the number of points fixed by every element of $H$. Conjugate subgroups have equal marks, and isomorphic $G$-sets give equal marks. Let $K_1,\dots,K_s$ be representatives of the conjugacy classes of subgroups of $G$, numbered so that $\lvert K_1\rvert\le\lvert K_2\rvert\le\dots\le\lvert K_s\rvert$; thus $K_1=\{e\}$ and $K_s=G$. The *table of marks* of $G$ is the $s\times s$ matrix $M$ with

$$M_{ij}=\beta_{G/K_j}(K_i)=\lvert\{xK_j\in G/K_j:\ kxK_j=xK_j\ \text{for all}\ k\in K_i\}\rvert ,$$

where $G$ acts on the left cosets $G/K_j$ by left multiplication. With this numbering $M_{ij}=0$ for $i>j$ and $M_{jj}\ge1$, so $M$ is upper triangular with positive diagonal and invertible over $\mathbb Q$; its first row is $M_{1j}=[G:K_j]$.

For $G$ of prime order $p$, $s=2$ and

$$M=\begin{pmatrix}p&1\\0&1\end{pmatrix}.$$

## Depends on

- [Action of a monoid or a group on a set](group-action.md)

## Proof depends on

None.

## Sources

- W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911, Ch. XII (*On the representation of a group of finite order as a permutation-group*), §§180–181, pp. 236–238.
- Shinsaku Fujita, *Subduction of coset representations. An application to enumeration of chemical structures with achiral and chiral ligands*, Journal of Mathematical Chemistry 5 (1990), no. 2, 121–156. <https://doi.org/10.1007/bf01166424>
