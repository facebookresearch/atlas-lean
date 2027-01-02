# p-adic exponentiation on principal units of Fontaine's ring

Let $K$ be a complete discretely valued field of characteristic zero with perfect residue field $k$ of characteristic $p>0$. Let $C$ be the completion of an algebraic closure $\bar K$, with $v_C(p)=1$, and write $\bar k$ for its residue field. Use Fontaine's ring $R$ of compatible sequences $x=(x^{(n)})_{n\ge0}$ in $\mathcal O_C$ with $(x^{(n+1)})^p=x^{(n)}$, with $v_R(x)=v_C(x^{(0)})$. Write $U_R^+=1+\mathfrak m_R$ for the principal units. There is a natural $\mathbb Z_p$-module structure on this multiplicative group by $p$-adic exponentiation: for $x\in U_R^+$ and $a\in\mathbb Z_p$, the scalar action $x^a$ is the continuous extension in the exponent of the ordinary integer powers, using the valuation topology on $R$.

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Valuation subgroups of Fontaine's unit group](valuation-subgroups-of-fontaines-unit-group.md)
- [The ring of p-adic integers](../../../../../../p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Module over a semiring](../../../../../../../Algebra/modules/module.md)

## Proof depends on

- [Fontaine's ring R and its valuation](the-ring-r.md), for completeness and the bijectivity of Frobenius
- [The Frobenius power endomorphism](../../../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md), for powers of a difference in characteristic $p$
- [Valuation subgroups of Fontaine's unit group](valuation-subgroups-of-fontaines-unit-group.md), for the depth convention

## Expansion

The following are the depth-one steps to settle separately, not assertions of the exponentiation statement above. Set $U_R^1=\{x\in R:v_R(x-1)\ge1\}$.

- Identify $(U_R^1)^{p^n}$ with the cutoff $v_R(x-1)\ge p^n$ for every $n\ge0$, and show that each principal unit has a $p$-power in $U_R^1$.
- Prove that the canonical map from $U_R^1$ to $\varprojlim_n U_R^1/(U_R^1)^{p^n}$ is a topological group isomorphism for the valuation topology and discrete quotients. Check that the resulting $\mathbb Z_p$-module is torsion-free and its scalar action agrees with exponentiation.
- Identify $\mathbb Q_p\otimes_{\mathbb Z_p}U_R^1$ with $U_R^+$ under $p^{-n}\otimes u\mapsto u^{p^{-n}}$, including well-definedness and uniqueness of the roots.

## Sources

- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=55), preliminary version of 24 June 2009, proof of Lemma 4.3.6, p. 55, for $p$-adic exponentiation on $1+\mathfrak m_R$ using strict neighborhoods of $1$; p. 61, in the discussion of $[\varepsilon]$ and $[\varepsilon^a]$, for the module convention.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=128), book draft of 26 May 2022, §5.1.3, Proposition 5.8(2), p. 118, and proof, p. 119, for the depth-one and rationalization steps below. These steps have only the draft as a source here.
