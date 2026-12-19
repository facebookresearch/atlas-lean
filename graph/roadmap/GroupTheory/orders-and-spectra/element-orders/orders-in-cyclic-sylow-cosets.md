# Element orders in cosets of a normal cyclic Sylow subgroup

**Lemma (Herzog, Longobardi and Maj, Lemma 2.2(3)–(4)).** Let $p$ be a prime, let $P$ be a nontrivial finite cyclic $p$-group, and let $H$ be a finite group with $|H|>1$ and $p$ not dividing $|H|$. Let $G=P\rtimes H$, with $P$ the normal factor. Write $o(y)$ for the order of an element $y$. For every $u\in P$ and $x\in H$,

$$
o(ux)=\begin{cases}
o(u)o(x), & \text{if }x\text{ centralizes }P,\\
o(x), & \text{otherwise.}
\end{cases}
$$

## Depends on

- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)
- [Order of an element of a group](order-of-an-element.md)

## Proof

Set $m=o(x)$. The image of $ux$ in $G/P$ corresponds to $x$ under the identification of $G/P$ with $H$. Thus $m$ divides $o(ux)$ and $(ux)^m\in P$.

If $x$ centralizes $P$, then $u$ and $x$ commute and their orders are coprime, so the order of their product is the product of their orders.

Suppose instead that $x$ does not centralize $P$. Write $|P|=p^k$ with $k\geq 1$. Conjugation by $x$ induces an automorphism $\alpha$ of $P$ whose order divides $m$, so its order is coprime to $p$. If $\alpha$ fixed a nonidentity element $w\in P$, then it would fix $\langle w\rangle$ pointwise, including the unique subgroup of $P$ of order $p$. For a generator $a$ of $P$, write $\alpha(a)=a^r$ with $r$ a unit modulo $p^k$. Fixing $a^{p^{k-1}}$ forces $r\equiv 1\pmod p$. The units congruent to $1$ modulo $p$ form the kernel of reduction from $(\mathbb{Z}/p^k\mathbb{Z})^\times$ to $(\mathbb{Z}/p\mathbb{Z})^\times$, and there are exactly $p^{k-1}$ such residues. Thus the order of $\alpha$ would also divide $p^{k-1}$, forcing $\alpha$ to be the identity, contrary to the assumption on $x$. Hence $x$ fixes only the identity in $P$.

Now $(ux)^m$ commutes with $ux$ because it is a power of $ux$, and it commutes with $u$ because both lie in the abelian group $P$. It therefore commutes with $x=u^{-1}(ux)$. The fixed-point calculation gives $(ux)^m=1$. Since $m\mid o(ux)$, this proves $o(ux)=m$.

## Sources

- M. Herzog, P. Longobardi and M. Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, Journal of Pure and Applied Algebra **222** (2018), 1628–1642; Lemma 2.2(1)–(4), p. 7 of [arXiv:1610.03669v1](https://arxiv.org/abs/1610.03669v1).
