# Perfect k-chessboard models

Fix a natural number $k$ and a root $r$ of a frame $F=(W,R_1,R_2)$ for $[\mathbf{K4},\mathbf{K4}]$. For a model $M$ on $F$, use the [modified relations and ranks](bimodal-model-ranks.md) associated with distinct variables $h,v$. A *perfect $k$-chessboard model* at $r$ satisfies all of the following:

- The value of $v$ is constant along $R_1$-edges and that of $h$ along $R_2$-edges.
- Every $x$ with $r\overline{R}_1^M x$ has finite horizontal rank, and every $y$ with $r\overline{R}_2^M y$ has finite vertical rank.
- For each natural number $n<k$ there are $x,y\in W$ with

    $$
    r\overline{R}_1^M x,\qquad \mathrm{hr}_M(x)=n,\qquad
    r\overline{R}_2^M y,\qquad \mathrm{vr}_M(y)=n.
    $$

There is no equality requirement on $x$ and $y$. For $k=0$ the last condition is vacuous.

## Depends on

- [Point-generated subframes and rooted frames](logics-between-the-commutator-of-s5-and-s5n/point-generated-subframes.md)
- [Kripke frames and validity for polymodal logic](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Kripke models](../../kripke-semantics/kripke-model.md)
- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Commutator](../commutator.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Horizontal and vertical ranks in a bimodal model](bimodal-model-ranks.md)
- [Bimodal chessboards](bimodal-chessboards.md): the first two colour conditions.

## Proof depends on

None.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3) (2005), 993–1021. Numbering follows the [authors’ copy](https://kuag19.github.io/homepage/prod.pdf), §3, pp. 5–6, (2)–(5) and (cb1)–(cb2); §4, p. 12, conditions (a)–(e) in the proof of Lemma 2.
