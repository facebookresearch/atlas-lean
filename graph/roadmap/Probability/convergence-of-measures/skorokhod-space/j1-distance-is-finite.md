# Finiteness of the J1 distance

Let $T>0$ be real and let $f,g\in D[0,T]$ be [real càdlàg paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md). Write $d_T$ for the [J1 extended distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist.md), with both suprema and the infimum taken in $[0,\infty]$. Then

$$
d_T(f,g)<\infty.
$$

## Depends on

- [Real càdlàg paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [J1 extended distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist.md)

## Proof depends on

- [Extended distance on the path space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/edist-def.md)
- [Skorokhod paths are càdlàg](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/is-cadlag.md)
- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md)
- [The J1 distance is at most the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/edist-le-i-sup-edist.md)

## Sources

- S. Sagitov, [*Weak Convergence of Probability Measures*](https://arxiv.org/abs/2007.10293v1), lecture notes (2020), Lemma 6.4, Definition 6.18 and Lemma 6.22 (pp. 25, 27–28) for boundedness and the metric $d$ on $[0,1]$; §9.1 (pp. 42–43), opening paragraph and the paragraph after Definition 9.4, for the finite-interval distances $d_T$.
- A. Søjmark and F. Wunderlich, [*Weak Convergence of Stochastic Integrals on Skorokhod Space in Skorokhod’s J1 and M1 Topologies*](https://arxiv.org/abs/2309.12197v4), preprint (2026), Appendix A, Definition A.1 and the uniform upper bound after (A.1), p. 34 (finite horizon, $k=1$, $x=g$, $y=f$).
- ATLAS, [*Martingale functional CLT in the Skorokhod space*](https://github.com/facebookresearch/atlas-lean/blob/8d287073cd1eee563289b8e98a4228349aeb9927/library/MathlibExt/Probability/Martingale/FunctionalCLT.lean#L190-L196), `SkorokhodSpace.edist_def` and `SkorokhodSpace.edist_le_iSup_edist` for the extended distance and its uniform bound.
