# The counter operation formulas

With the abbreviations of the [forward grid formula](forward-grid-formula.md) and the variables $p_i$, $q_i$, $\mathsf{start}(p_i)$ and $\mathsf{start}(q_i)$, $i < n$, of the [counter formulas](counter-formulas.md), write

$$
\Diamond_1^{=1}\varphi := \Diamond_1^+(\varphi \wedge \Box_1\neg\varphi).
$$

For each $i < n$ let

$$
\begin{aligned}
\mathsf{fix}_i &:= \Box_1^+\neg\mathsf{start}(p_i) \wedge \Box_1^+\neg\mathsf{start}(q_i),\\
\mathsf{inc}_i &:= \Diamond_1^{=1}\mathsf{start}(p_i) \wedge \Box_1^+\neg\mathsf{start}(q_i),\\
\mathsf{dec}_i &:= \Diamond_1^{=1}\mathsf{start}(q_i) \wedge \Box_1^+\neg\mathsf{start}(p_i),
\end{aligned}
$$

and for each operation $\alpha \in \mathit{Op}_n$ of a [counter machine](counter-machines-given-by-labelled-transitions.md) with $n$ counters let

$$
\mathsf{Do}_\alpha :=
\begin{cases}
\mathsf{inc}_i \wedge \bigwedge_{j < n,\, j \neq i} \mathsf{fix}_j & \text{if } \alpha = i^{++},\\
\mathsf{dec}_i \wedge \bigwedge_{j < n,\, j \neq i} \mathsf{fix}_j & \text{if } \alpha = i^{--},\\
\Box_1^+(p_i \to q_i) \wedge \bigwedge_{j < n} \mathsf{fix}_j & \text{if } \alpha = i^{??}.
\end{cases}
$$

The page reads an empty conjunction, as for $n = 1$, as $\top$.

## Remarks

The thesis writes these formulas as $\mathsf{fix}^{fw}_i$, $\mathsf{inc}^{fw}_i$ and $\mathsf{dec}^{fw}_i$, (8.13)–(8.15) (p. 118), and $\mathsf{Do}^{fw}_\alpha$, (8.16) (p. 120), with $\Box^+_v$ and $\Diamond^{=1}_v$ for $\Box^+_1$ and $\Diamond^{=1}_1$, and defines $\Diamond^{=1}$ as (4.2) (Section 4.2, p. 41). The page adds the reading of the empty conjunction.

The source's claims beyond the statement above. Hampson and Kurucz write: "If $\mathfrak M$ is a model based on a rooted pseudo-equivalence frame, then we can express the uniqueness of a modally definable property in $\mathfrak M$. For any formula $\phi$, $\Diamond^{=1}\phi := \Diamond^+(\phi \wedge \Box\neg\phi)$. Then, $\Diamond^{=1}\phi$ is satisfied in $\mathfrak M$ iff there is a unique $w$ with $\mathfrak M, w \models \phi$." (p. 6).

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [The forward grid formula](forward-grid-formula.md)
- [The counter formulas](counter-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 4.2, p. 41, the abbreviation $\Diamond^{=1}$; Section 8.3.1, p. 118, formulas (8.13)–(8.15), and p. 120, formula (8.16).
- C. Hampson and A. Kurucz, "Undecidable propositional bimodal logics and one-variable first-order linear temporal logics with counting", *ACM Transactions on Computational Logic* 16(3):1–36, 2015, doi:10.1145/2757285; read as arXiv:1407.1386v3, <https://arxiv.org/abs/1407.1386v3>, whose page numbers are used: Section 2.1, p. 6, the uniqueness modality $\Diamond^{=1}$.
