# O-minimal, definably complete, definably Baire structures and Pfaffian chains

**O-minimal structures.** Let $\mathcal{L}$ be a first-order language containing a binary relation symbol $<$, and let $\mathcal{M} = (M, <, \dots)$ be an $\mathcal{L}$-structure such that $(M, <)$ is a linear order. The structure $\mathcal{M}$ is *o-minimal* if every subset of $M$ definable in $\mathcal{M}$ with parameters from $M$ is a finite union of singletons and open intervals $(a, b) = \{x \in M \mid a < x < b\}$ with $a, b \in M \cup \{-\infty, +\infty\}$ and $a < b$ (where the empty union yields $\emptyset$).

**Definably complete structures and the theory $T_{\mathrm{dc}}$.** An $\mathcal{L}$-structure $\mathcal{M} = (M, <, \dots)$ expanding a linear order $(M, <)$ (in particular, an expansion of an ordered field) is *definably complete* if every nonempty parametrically $\mathcal{L}$-definable subset of $M$ that is bounded from above has a least upper bound in $M$; equivalently, every parametrically definable subset of $M$ has a supremum in $M \cup \{-\infty, +\infty\}$ (taking $\sup \emptyset = -\infty$ and $\sup A = +\infty$ when $A$ is unbounded above).

For each $\mathcal{L}_{\exp}$-formula $\varphi(x, \bar{y})$ in a single variable $x$ and a finite tuple of parameter variables $\bar{y}$, let $\psi_\varphi(\bar{y})$ be the first-order $\mathcal{L}_{\exp}$-formula asserting that whenever $\{x \mid \varphi(x, \bar{y})\}$ is nonempty and bounded from above, it has a least upper bound:

$$
\bigl(\exists x\,\varphi(x, \bar{y}) \land \exists z\,\forall x\,(\varphi(x, \bar{y}) \to x \le z)\bigr)
\to \exists u\,\Bigl(\forall x\,(\varphi(x, \bar{y}) \to x \le u) \land \forall u'\,\bigl(\forall x\,(\varphi(x, \bar{y}) \to x \le u') \to u \le u'\bigr)\Bigr).
$$

Let $T_{\mathrm{of}}$ denote the first-order $\mathcal{L}_{\mathrm{or}}$-theory of ordered fields (commutative ordered rings with $0 < 1$ in which every nonzero element has a multiplicative inverse). The *theory of definably complete $\mathrm{EXP}$-fields* is the recursively axiomatized $\mathcal{L}_{\exp}$-theory given by the computable axiom set

$$
T_{\mathrm{dc}} = T_{\mathrm{of}} \cup \{\mathrm{EXP}\} \cup \bigl\{\forall \bar{y}\,\psi_\varphi(\bar{y}) \;\big|\; \varphi(x, \bar{y}) \text{ is an } \mathcal{L}_{\exp}\text{-formula}\bigr\},
$$

where $\mathrm{EXP}$ expresses $\exp(0) = 1$ and $\exp'(a) = \exp(a)$ for all $a$. (Here $T_{\mathrm{dc}}$ is a computable set of axioms, so its set of logical consequences is recursively enumerable; it is not asserted to be a complete or decidable theory.)

**Definably Baire structures.** Let $\mathbb{K}$ be a definably complete expansion of an ordered field $(K, <, +, \cdot)$, equipped with the order topology on $K$. A subset $X \subseteq K$ is *nowhere dense* in $K$ if $\operatorname{int}_K(\operatorname{cl}_K(X)) = \emptyset$. The structure $\mathbb{K}$ is *definably Baire* if there exists no parametrically $\mathbb{K}$-definable set $Y \subseteq K^{>0} \times K$ such that:

1. for every $t \in K^{>0}$, the fibre $Y_t = \{a \in K \mid (t, a) \in Y\}$ is nowhere dense in $K$;
2. $Y_s \subseteq Y_t$ for all $s, t \in K^{>0}$ with $s < t$; and
3. $\bigcup_{t \in K^{>0}} Y_t = K$.

**Pfaffian chains and Pfaffian maps.** Let $\mathbb{K}$ be an expansion of an ordered field $(K, <, +, \cdot)$, and let $n, s \ge 1$ be natural numbers. A tuple $(f_1, \dots, f_s)$ of parametrically $\mathbb{K}$-definable continuously differentiable ($C^1$) functions $f_i : K^n \to K$ is a *Pfaffian chain* of length $s$ in $\mathbb{K}$ if for every $i \in \{1, \dots, s\}$ and every $j \in \{1, \dots, n\}$,

$$
\frac{\partial f_i}{\partial x_j} \in K[x_1, \dots, x_n, f_1, \dots, f_i].
$$

For $m \ge 1$, a definable map $F = (F_1, \dots, F_m) : K^n \to K^m$ is *Pfaffian* in $\mathbb{K}$ if there exists a Pfaffian chain $(f_1, \dots, f_s)$ in $\mathbb{K}$ such that $F_1, \dots, F_m \in K[x_1, \dots, x_n, f_1, \dots, f_s]$.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)

## Proof depends on

None.

## Remarks

Fornasiero and Servi (`arXiv:0803.3560v3`, §2, Definitions 2.1, 2.2, and 2.9, pp. 8–11) call a definably complete structure Baire when no nonempty open definable subset of $K$ is definably meager, that is, covered by a definable increasing family $(A(t))_{t \in K}$ of nowhere dense sets (and Remark 2.6, p. 11 records that $K$ is Baire if and only if $K$ is not definably meager in itself). Krapp (2019, Doctoral Thesis, §4.1.3, p. 59, citing Fornasiero and Servi 2010, Remark 2.13 (not read; unverified)) restates this as: no such family covers $K$, and notes that restricting the index to $K^{>0}$ gives an equivalent condition because the family is increasing.

In Krapp (2019, Doctoral Thesis, §4.1.3, equation (4.1) and Definition 4.29, p. 62), the displayed schema omits the nonemptiness hypothesis $\exists x\,\varphi(x, \bar{y})$, writes strict inequality $x < u$ in place of $x \le u$, and writes the base theory as $T_{\mathrm{or}}$ (ordered rings) rather than $T_{\mathrm{of}}$ (ordered fields), while appealing on p. 59 to the intermediate value property for definably complete ordered fields and on p. 63 to Miller (2001, Proposition 2.5 (not read; unverified)); the formulation above uses $T_{\mathrm{of}}$ (matching Fornasiero and Servi, `arXiv:0803.3560v3`, §8, Corollary 8.3, p. 45, and Krapp's Appendix A.2, Example A.2.2(viii), p. 220) together with the non-strict inequality of a least upper bound as in Definition 4.17 (p. 58) and the nonemptiness conjunct. Definition 4.17 states no nonemptiness hypothesis (it asks that every definable subset bounded from above have a least upper bound), so the conjunct is implicit there; it is explicit in the form of Fornasiero and Servi (Definition 1.5, p. 5), which asks for a supremum in $K \cup \{-\infty, +\infty\}$ and so covers the empty set. In Definition 4.20 of Krapp (p. 60) and Definition 8.1 of Fornasiero and Servi (`arXiv:0803.3560v3`, p. 45), the prose prints $(f_1, \dots, f_n)$ as a typographical slip for $(f_1, \dots, f_s)$.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.1, Definition 4.1, p. 54; §4.1.3, Definitions 4.17–4.20, pp. 58–60, and equation (4.1) and Definition 4.29, p. 62; Appendix A.2, Example A.2.2(vii)–(viii), p. 220.
- P. Hieronymi, "An analogue of the Baire Category Theorem", *Journal of Symbolic Logic* 78(1) (2013), 207–213, doi:10.2178/jsl.7801140 (not read; unverified), read in arXiv:1101.1194v5 (23 May 2012, <https://arxiv.org/abs/1101.1194v5>), whose page numbers are used: §1, p. 1; §2, p. 2.
- A. Fornasiero and T. Servi, "Definably complete Baire structures", *Fundamenta Mathematicae* 209(3) (2010), 215–241, doi:10.4064/fm209-3-2 (not read; unverified), read as the full version *Definably complete Baire structures and Pfaffian closure*, version 4.1, arXiv:0803.3560v3 (17 May 2010, <https://arxiv.org/abs/0803.3560v3>), whose numbering and page numbers are used: §1.2, Definition 1.5, p. 5; §2, Definitions 2.1–2.2, pp. 8–9, and Remark 2.6, p. 11; §2.1, Definition 2.9, p. 11; §8, Definition 8.1, p. 45.
