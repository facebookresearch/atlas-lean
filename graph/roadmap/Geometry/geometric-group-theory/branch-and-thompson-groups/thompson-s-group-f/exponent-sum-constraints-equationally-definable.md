# Exponent-sum constraints in Thompson's group F are equationally definable

Let $F$ be Thompson's group, $F=\langle x_0,x_1\mid [x_0x_1^{-1},x_0^{-1}x_1x_0]=[x_0x_1^{-1},x_0^{-2}x_1x_0^2]=1\rangle$, where $[a,b]=aba^{-1}b^{-1}$, with its standard generators $x_0,x_1$. For $i\in\{0,1\}$ and $g\in F$, write $\mathrm{expsum}_{x_i}(g)\in\mathbb Z$ for the exponent sum of $x_i$ in a word in $x_0,x_1$ representing $g$.

The following sets are [equationally definable](equationally-definable-subsets.md) in $F$:

1. $\{g\in F:\mathrm{expsum}_{x_0}(g)=0\}$;
2. $\{g\in F:\mathrm{expsum}_{x_1}(g)=0\}$;
3. $\{(g,h)\in F\times F:\mathrm{expsum}_{x_0}(g)=\mathrm{expsum}_{x_0}(h)\}$;
4. $\{(g,h)\in F\times F:\mathrm{expsum}_{x_1}(g)=\mathrm{expsum}_{x_1}(h)\}$;
5. $\{(g,h)\in F\times F:\mathrm{expsum}_{x_0}(g)=\mathrm{expsum}_{x_1}(h)\geq0\}$.

## Depends on

- [Equationally definable subsets of a group](equationally-definable-subsets.md)

## Proof depends on

- [Equationally definable cyclic subgroups and submonoids of Thompson's group F](equationally-definable-cyclic-subgroups-and-submonoids.md)
- [The commutator subgroup of Thompson's group F is equationally definable](commutator-subgroup-equationally-definable.md)
- [Abelianization of Thompson's group F](abelianization-of-thompson-f.md)
- [The endpoint slopes of Thompson's group F give its abelianization](endpoint-slopes-of-thompson-f.md)
- [Membership in the commutator subgroup of Thompson's group F](commutator-subgroup-endpoint-criterion.md)

## Expansion

- Prove that for $g\in F$ the exponent sums $\mathrm{expsum}_{x_0}(g)$ and $\mathrm{expsum}_{x_1}(g)$ do not depend on the word representing $g$ and are the coordinates of the image of $g$ in the abelianization $\mathbb Z^2$ (used without proof in Elliott–Levine, proof of Lemma 3.4).
- Prove that a product of equationally definable sets is equationally definable (used without proof in Elliott–Levine, proof of Lemma 3.4).
- Prove that an intersection of two equationally definable sets is equationally definable (used without proof in Elliott–Levine, proof of Lemma 3.4).
- Prove that a coordinate projection of an equationally definable set is equationally definable (used without proof in Elliott–Levine, proof of Lemma 3.4).

## Sources

- L. Elliott and A. Levine, "The Diophantine problem in Thompson's group $F$", *Mathematics of Computation* 95(360):2013–2023, 2026 (published online 2025), doi:10.1090/mcom/4113; read as [arXiv:2502.14970v3](https://arxiv.org/abs/2502.14970v3), Section 3, Lemma 3.4 and its proof.
