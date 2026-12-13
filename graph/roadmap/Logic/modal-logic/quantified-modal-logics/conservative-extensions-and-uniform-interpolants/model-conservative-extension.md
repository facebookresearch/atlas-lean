# Model conservative extensions in Q¹S5 and Q¹K

Let $L$ be $\mathsf{Q^1S5}$ or $\mathsf{Q^1K}$, with the formulas, constant-domain models, truth relation and signatures of the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md). An *$L$-model* is a model $\mathfrak M = (W, R, D, I)$ with $R = W \times W$ when $L = \mathsf{Q^1S5}$, and any model when $L = \mathsf{Q^1K}$. A formula $\alpha$ is a *model conservative extension* of a formula $\beta$ in $L$ if $\models_L \alpha \to \beta$ and, for every $L$-model $\mathfrak M = (W, R, D, I)$, every $w \in W$ and every $d \in D$ with $\mathfrak M, w, d \models \beta$, there is a model $\mathfrak M' = (W, R, D, I')$ with $\mathfrak M', w, d \models \alpha$ such that $p^{I'(v)} = p^{I(v)}$ for every world $v \in W$ and every predicate symbol $p \notin \mathrm{sig}(\alpha) \setminus \mathrm{sig}(\beta)$.

## Remarks

The source states: "We say that a formula $\alpha$ is a model conservative extension of a formula $\beta$ if $\models_L \alpha \to \beta$ and, for any model $\mathfrak M, w, d$ with $\mathfrak M, w, d \models \beta$, there exists a model $\mathfrak M'$ with $\mathfrak M', w, d \models \alpha$, which coincides with $\mathfrak M$ except for the interpretation of the predicates in $sig(\alpha) \setminus sig(\beta)$." (Section 5, p. 6:27), where "a logic, $L$, is one of $\mathsf{Q^1S5}$ and $\mathsf{Q^1K}$" (Section 2, p. 6:6). The page reads "any model" as any $L$-model, and "coincides with $\mathfrak M$ except for the interpretation of the predicates in $sig(\alpha) \setminus sig(\beta)$" as having the worlds, accessibility relation and domain of $\mathfrak M$ and its interpretation of every other predicate symbol. The source uses the notion for $\mathsf{Q^1S5}$ in the proofs of Lemmas 5.3 and 5.5 (pp. 6:27–6:29) and for $\mathsf{Q^1K}$ in Lemma 7.7: "If $\varphi \wedge \psi$ is not a model conservative extension of $\varphi$, then $\mathfrak T$ has a solution." (p. 6:41).

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 2, pp. 6:5–6:6 (models and the logics), and Section 5, p. 6:27 (model conservative extensions).
