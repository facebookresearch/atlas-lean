# Order sum of a semidirect product with a normal cyclic p-subgroup of coprime index

Let $G = P \rtimes H$ be a finite group, where $P$ is a normal cyclic $p$-subgroup, $|H| > 1$ and $p \nmid |H|$. Then

$$\psi(G) = |P|\,\psi(H) + (\psi(P) - |P|)\,\psi(C_H(P)).$$

Here $C_H(P)$ consists of the elements of $H$ that act trivially on $P$. The arXiv v1 prints $P\times H$ in Lemma 1.2(5), but the formula is for $P\rtimes H$, as in its application in Lemma 2.3.

## Depends on

- [Sum of element orders](sum-of-element-orders.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

The result is quoted without proof from Herzog, Longobardi and Maj. To separate the argument, let $h\in H$ have order $r$. If it centralizes $P$, the order of $uh$ is $o(u)r$ by coprimeness. If it does not, its action on the cyclic group $P$ is an exponent $a\not\equiv1\pmod p$: the kernel of reduction of the unit group modulo $p$ is a $p$-group, while $r$ is prime to $p$. Thus $a-1$ is invertible modulo $|P|$ and $a^r=1$ there, so $1+a+\cdots+a^{r-1}=0$ modulo $|P|$. It follows that $(uh)^r=1$ for all $u\in P$, and projection to $H$ forces $o(uh)=r$. Summing over the cosets gives the formula. Link the unit-group reduction and the order computation for a coset in a semidirect product.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340v1), read in version 1, whose numbering is used (the source writes $\psi''$ for $\sigma$): Lemma 1.2, item 5), quoted from Herzog, Longobardi and Maj.
