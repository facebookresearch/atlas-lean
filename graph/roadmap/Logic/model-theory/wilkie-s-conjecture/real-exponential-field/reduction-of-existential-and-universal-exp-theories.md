# Reduction of quantifier-free, existential, and universal formulas to exponential polynomials

Let $\mathcal{L}_{\exp} = \{+, -, \cdot, 0, 1, <, \exp\}$ and let $T_{\mathrm{rcf}}$ denote the first-order $\mathcal{L}_{\mathrm{or}}$-theory of real closed fields.

1. For every quantifier-free $\mathcal{L}_{\exp}$-formula $\varphi(\bar{x})$ (including the degenerate case of a quantifier-free sentence with empty tuple $\bar{x}$), there exists (by an effective syntactic normalization) an integer $m \ge 0$ and a depth-$1$ exponential polynomial $p(\bar{x}, \bar{y}) \in \mathbb{Z}[\bar{x}, \bar{y}]_{\exp}$ in the variables $\bar{x}$ and $\bar{y} = (y_1, \dots, y_m)$ such that over $T_{\mathrm{rcf}}$ (for every $\mathcal{L}_{\exp}$-structure whose $\mathcal{L}_{\mathrm{or}}$-reduct models $T_{\mathrm{rcf}}$),

    $$
    T_{\mathrm{rcf}} \vdash \forall \bar{x}\,\bigl(\varphi(\bar{x}) \leftrightarrow \exists \bar{y}\, p(\bar{x}, \bar{y}) = 0\bigr).
    $$

2. If $(K, \exp)$ is a model-complete real closed exponential field, then for every $\mathcal{L}_{\exp}$-formula $\varphi(\bar{x})$ there exists $p(\bar{x}, \bar{y}) \in \mathbb{Z}[\bar{x}, \bar{y}]_{\exp}$ such that

    $$
    (K, \exp) \models \forall \bar{x}\,\bigl(\varphi(\bar{x}) \leftrightarrow \exists \bar{y}\, p(\bar{x}, \bar{y}) = 0\bigr).
    $$

    Here model completeness guarantees only the existence of such an existential depth-$1$ formula; unlike part (1) for quantifier-free formulas, model completeness alone does not provide an effective translation for arbitrary $\mathcal{L}_{\exp}$-formulas.

3. Over $T_{\mathrm{rcf}}$, the existential theory $T_{\exp}^\exists = \operatorname{Th}_\exists(\mathbb{R}_{\exp})$ is axiomatized by its single-equation exponential-polynomial fragment $T_{\exp}^\exists(\mathrm{pol}) = \{\exists \bar{x}\, p(\bar{x}) = 0 \in T_{\exp} \mid p \in \mathbb{Z}[\bar{x}]_{\exp}\}$, and the universal theory $T_{\exp}^\forall = \operatorname{Th}_\forall(\mathbb{R}_{\exp})$ is axiomatized by its single-inequality fragment $T_{\exp}^\forall(\mathrm{pol}) = \{\forall \bar{x}\, p(\bar{x}) > 0 \in T_{\exp} \mid p \in \mathbb{Z}[\bar{x}]_{\exp}\}$:

    $$
    T_{\mathrm{rcf}} \cup T_{\exp}^\exists(\mathrm{pol}) \vdash T_{\exp}^\exists
    \qquad\text{and}\qquad
    T_{\mathrm{rcf}} \cup T_{\exp}^\forall(\mathrm{pol}) \vdash T_{\exp}^\forall.
    $$

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Krapp (2019, Doctoral Thesis, §4.2, Theorem 4.46, p. 71, citing Macintyre and Wilkie 1996, Theorem 2.6 (not read; unverified), and Proposition 4.51, p. 73) records that there is a computable axiom set $T_{\mathrm{unres}} \subseteq T_{\exp}$ such that both $T_{\mathrm{unres}} \cup T_{\exp}^\exists$ and $T_{\mathrm{unres}} \cup T_{\exp}^\forall$ axiomatize $T_{\exp}$; combined with part (3), a decision procedure for $T_{\exp}$ would follow conditionally from an effective procedure deciding either $T_{\exp}^\exists(\mathrm{pol})$ or $T_{\exp}^\forall(\mathrm{pol})$ (pp. 71, 74). Neither $T_{\mathrm{unres}}$ nor part (3) yields an unconditional decision procedure for $T_{\exp}$.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.1, Lemmas 4.3–4.4, pp. 54–55; §4.2, Lemma 4.48, p. 71, and Lemma 4.53, p. 74 (with §4.2, Theorem 4.46, p. 71, and Proposition 4.51, p. 73 for the remarks).
