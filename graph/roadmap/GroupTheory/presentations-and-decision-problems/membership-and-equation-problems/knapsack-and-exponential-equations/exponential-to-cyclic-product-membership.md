# Reduction from integer exponential equations to cyclic-product membership

Let $G$ be a group with a fixed finite generating set $\Sigma$, let $\ell\ge 1$ be an integer, and let $g_1,\ldots,g_\ell\in G$. Let $x_1,\ldots,x_\ell$ be formal variables that may repeat, and put $X=\{x_1,\ldots,x_\ell\}$. In the additive group $\mathbb Z^\ell$, let $e_i$ be the vector with a $1$ at position $i$ and zeros elsewhere. In $G\times\mathbb Z^\ell$, with coordinatewise operations, put $u_x=(1,\sum_{1\le i\le\ell,\,x_i=x} e_i)$ for $x\in X$ and $v_i=(g_i,-e_i)$ for $1\le i\le\ell$, where $1$ denotes the identity of $G$. For every $g\in G$, there exists a map $\nu:X\to\mathbb Z$ with $g_1^{\nu(x_1)}\cdots g_\ell^{\nu(x_\ell)}=g$ if and only if

$$
(g,0)\in \left(\prod_{x\in X}\langle u_x\rangle\right)\langle v_1\rangle\cdots\langle v_\ell\rangle.
$$

The product of subgroups denotes the set of ordered products with one element from each factor. The factors indexed by $X$ can be taken in any order; the factors indexed by positions occur in increasing order.

For fixed bases and variables, the input to the source problem is a word over $\Sigma$ and its formal inverses representing $g$, and the question is whether the equation has an integer solution. Use the finite generating set $\Sigma'=\{(s,0):s\in\Sigma\}\cup\{(1,e_i):1\le i\le\ell\}$ for the target group. Replacing each generator letter $s$ by the letter for $(s,0)$ and each inverse letter by the corresponding formal inverse computes a word over $\Sigma'$ and its formal inverses representing $(g,0)$. This is a computable many-one reduction: an input word is a yes-instance exactly when the element represented by its output word belongs to the fixed product of cyclic subgroups above.

## Sources

- D. König, M. Lohrey and G. Zetzsche, "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups", in Algebra and Computer Science, Contemporary Mathematics 677, American Mathematical Society (2016), 129–144, doi:10.1090/conm/677/13625; arXiv:1507.05145v1, Section 6.2, construction immediately preceding Theorem 6.4, pp. 11–12.
