# Gordon’s presentation associated to a word

Let $\Pi=\langle q_1,\ldots,q_m\mid r_1,\ldots,r_n\rangle$ be a finite group presentation, where $m,n\ge 0$, the $q_i$ are distinct symbols, and each $r_j$ is a word in the generators and their inverses imposed as a relator. Let $w$ be any word in the same alphabet. With the convention $[x,y]=xyx^{-1}y^{-1}$, define $\Pi_w$ by keeping every generator and relator of $\Pi$ and adjoining four distinct fresh generators $a,\alpha,b,\beta$ and the relations

$$
\begin{aligned}
a\alpha a^{-1}&=b^2,\\
\alpha a\alpha^{-1}&=b\beta b^{-1},\\
a^{2i}q_i\alpha^{2i}&=\beta^{2(i+1)}b\beta^{-2(i+1)} &&(1\le i\le m),\\
[w,a]&=\beta^2b\beta^{-2},\\
[w,\alpha]&=\beta b\beta b^{-1}\beta^{-1}.
\end{aligned}
$$

An equality of words $u=v$ imposes the relator $uv^{-1}$. Write $G_{\Pi,w}$ for the group presented by $\Pi_w$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Thorben Kastenholz and Mark Pedron, "The minimal genus of homology classes in a finite 2-complex", Algebr. Geom. Topol. 22 (2022), 1375–1415, doi:10.2140/agt.2022.22.1375; arXiv:2002.08485v1, Section 7, p. 26, opening construction, relations (i)–(v).
