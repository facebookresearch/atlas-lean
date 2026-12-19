# Higher-slope vector by successive approximation

**Lemma (Fontaine–Ouyang, proof of Proposition 8.31).** Let $k$ be a perfect field of characteristic $p$, let $W=W(k)$ be its Witt ring, and put $K_0=W[1/p]$. Let $D$ be a finite-dimensional $\varphi$-module over $K_0$ with bijective Witt-Frobenius-semilinear operator $\varphi$. For integers $h\geq 1$ and $d$, put $T=p^{-d}\varphi^h$. Let $M$ be a $W$-lattice in $D$ with $T(M)\subseteq M$. Suppose the map induced by $T$ on $M/pM$ restricts to a bijection on its image $U=(T(M)+pM)/pM$. If $T(M)\ne M$, there is an $x\in M\setminus pM$ with

$$T^n(x)\in p^nM\qquad\text{for all integers }n\geq 0.$$

In particular, the slope-filtration subspace $D^{(d+1)/h}$ is nonzero.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the slope-filtration test using forward iterates of normalized Frobenius.

## Proof

Choose $a\in M\setminus T(M)$. Since $T(M)$ is a lattice, there is a least integer $j\geq 1$ with $p^ja\in T(M)$. Its preimage $x_1$ under $T$ belongs to $M\setminus pM$: otherwise $T(x_1)=p^ja$ would imply $p^{j-1}a\in T(M)$. Also $T(x_1)\in pM$.

Suppose $x_n\in M$ satisfies $T^i(x_n)\in p^iM$ for $1\leq i\leq n$, and write $T^n(x_n)=p^nz_n$ with $z_n\in M$. The class of $T(z_n)$ lies in $U$. Since $T$ acts bijectively on $U$, one can choose $y\in M$ with $T^{n+1}(y)\equiv -T(z_n)\pmod{pM}$. Setting $x_{n+1}=x_n+p^ny$ retains the first $n$ inclusions and gives $T^{n+1}(x_{n+1})\in p^{n+1}M$.

Completeness gives a limit $x$ with the same nonzero residue as $x_1$ modulo $pM$. Each inclusion passes to the limit because $T$ preserves $p^iM$ for every $i$. The forward iterates of $x$ under $p^{-1}T=p^{-(d+1)}\varphi^h$ thus lie in $M$, which puts $x$ in $D^{(d+1)/h}$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (2022-05-26), §8.2.2, construction of the slope subspaces before Proposition 8.27, p. 201, and proof of Proposition 8.31, p. 204: <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>.
