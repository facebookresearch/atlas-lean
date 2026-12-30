# Normalized evaluation on the Tate curve

Let $k,N\ge 1$ be integers, let $R$ be a commutative ring with $N$ invertible, and let $f$ be a geometric modular form of weight $k$ with roots-of-unity level structure of order $N$ over $R$, meromorphic at infinity. For a formal variable $q$, set $B=\mathbb{Z}[[q]][q^{-1}]$ and $A=B\otimes_{\mathbb{Z}}R$. Take as input an elliptic curve $E$ over $B$, a closed immersion of group schemes $\iota:\mu_{N,B}\to E$, where $\mu_{N,B}$ is the group scheme of $N$th roots of unity over $B$, and a generator $\eta$ of the invariant differential line of $E$. Write $E_A,\iota_A,\eta_A$ for their base changes to $A$. The immersion $\iota_A$ is a level structure on $E_A$ over the $R$-algebra $A$. The normalized evaluation is the unique scalar $F\in A$ satisfying

$$f(E_A,\iota_A)=F\,\eta_A^{\otimes k}.$$

For the Tate input $E=\mathbf{G}_m/q^{\mathbb{Z}}$, with $\iota=\mathrm{Id}$ induced by the inclusion of roots of unity in the multiplicative group and $\eta=dt/t$ for the multiplicative coordinate $t$, this scalar is denoted $f_\infty(q)$.

## Depends on

- [Geometric modular forms with roots-of-unity level structure](geometric-modular-form-with-mu-level.md)

## Proof depends on

None.

## Sources

- P. Deligne and J.-P. Serre, Formes modulaires de poids 1, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, doi:10.24033/asens.1277, §2.5, p. 511.
