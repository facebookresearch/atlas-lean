# The two Asai representations

Let $N$ be a positive integer, put $V=\mathbb C^N$, and let $C_2=\{1,c\}$ be the group of order two. Set $H_0=\operatorname{GL}(V)\times\operatorname{GL}(V)$ and $H=H_0\rtimes C_2$, where $c$ interchanges the two factors of $H_0$. On $U=V\otimes_{\mathbb C}V$, an element $(g_1,g_2)\in H_0$ acts by the linear map $g_1\otimes g_2$, so that $(g_1,g_2)\cdot(x\otimes y)=g_1x\otimes g_2y$ for $x,y\in V$. For $\varepsilon\in\{+1,-1\}$, the Asai representation $\mathrm{Asai}^{\varepsilon}$ is the $N^2$-dimensional summand of $\operatorname{Ind}_{H_0}^{H}U$ on which the element $c$ of the semidirect product has trace $\varepsilon N$.

An explicit model follows from this definition. The flip $T(x\otimes y)=y\otimes x$ squares to the identity and conjugates $g_1\otimes g_2$ to $g_2\otimes g_1$, so the actions $c\mapsto T$ and $c\mapsto -T$ give two extensions of the tensor action to $H$. The induced representation is the positive extension tensored with the regular representation of $C_2$ acting through $H/H_0$. The trivial and sign summands of that regular representation give the two extensions. In a tensor-product basis, $T$ fixes exactly the $N$ diagonal basis tensors and swaps the others in pairs, giving the stated traces.

*Remark (Weil-group formulation).* Let $E/F$ be a quadratic Galois extension of local or global fields. The Weil group $W_F$ acts on $H_0$ through the quotient $W_F\to\operatorname{Gal}(E/F)\cong C_2$, with the nonidentity element interchanging the two factors. The Weil-group Asai representations are the pullbacks along $H_0\rtimes W_F\to H_0\rtimes C_2$, given by $(h,w)\mapsto(h,\bar w)$, where $\bar w$ is the image of $w$ in $C_2$. The kernel of $W_F\to C_2$ is the Weil group $W_E$ of $E$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. P. Mok, "Endoscopic classification of representations of quasi-split unitary groups", Mem. Amer. Math. Soc. 235 (2015), no. 1108, arXiv:1206.0882v5, §2.2, pp. 13–14, paragraph immediately before Remark 2.2.2.
