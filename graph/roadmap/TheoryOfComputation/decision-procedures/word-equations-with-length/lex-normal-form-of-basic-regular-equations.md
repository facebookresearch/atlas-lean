# Lex Normal Form for basic regular equations

Fix a total order on the variables. A basic regular word equation is in **normal form** if it can be written

$$
x\alpha_1\cdots\alpha_n y
=
y\alpha_1^R\cdots\alpha_n^R x,
$$

where every $\alpha_i$ is nonempty and $|\alpha_i|\le 3$ for $i<n$.

For such an equation, a **standard block** is a pair

$$
(\alpha_1\cdots\alpha_j,\alpha_1^R\cdots\alpha_j^R)
$$

with $j\ge1$, $|\alpha_1|\in\{1,3\}$ and $|\alpha_i|=2$ for $i>1$; it is Type A when $|\alpha_1|=1$ and Type B when $|\alpha_1|=3$. An **initial block** is

$$
(x\alpha_1\cdots\alpha_j,y\alpha_1^R\cdots\alpha_j^R)
$$

with $j\ge0$, $x\ne y$, no $\alpha_i$ containing $x$ or $y$, and $|\alpha_i|=2$; it is Type A. A **final block** is $(\gamma_1\delta y,\gamma_2\delta^R x)$, where $x\ne y$, $|\delta|\ge1$, and $(\gamma_1,\gamma_2)$ is an initial or standard block; its type is the type of $(\gamma_1,\gamma_2)$.

For an equation in normal form, let

$$
I=\{i:1\le i<n\text{ and }|\alpha_i|\ne2\}
=\{i_1<\cdots<i_k\}.
$$

If $I$ is empty, its block decomposition is the one-block sequence $(E)$. Otherwise its block decomposition is $(B_0,\ldots,B_k)$, where

$$
\begin{aligned}
B_0&=(x\alpha_1\cdots\alpha_{i_1-1},y\alpha_1^R\cdots\alpha_{i_1-1}^R),\\
B_j&=(\alpha_{i_j}\cdots\alpha_{i_{j+1}-1},\alpha_{i_j}^R\cdots\alpha_{i_{j+1}-1}^R)\quad(0<j<k),\\
B_k&=(\alpha_{i_k}\cdots\alpha_n y,\alpha_{i_k}^R\cdots\alpha_n^R x).
\end{aligned}
$$

Write $B_i=(\gamma_i,\gamma_i')$. Put $S_i=\{\gamma_i[2],y\}$ when $B_i$ is Type B and $S_i=\{y\}$ otherwise, and set

$$
\Gamma_i^E=\left(\bigcup_{i\le j\le k}\operatorname{var}(\gamma_j)\right)\setminus S_i.
$$

The block $B_i$ is **lex-minimal** if its first variable $\gamma_i[1]$ is the least element of $\Gamma_i^E$. The equation $E$ is in **Lex Normal Form** if every internal block $B_i$ with $0<i<k$ is lex-minimal.

## Depends on

- [Basic quadratic word equations](basic-word-equations.md)

## Proof depends on

None.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Definitions 7.4, 7.7, 7.8 and 7.10, and Fact 7.9.
