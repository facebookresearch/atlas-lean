# Order-preserving continuous embeddings between Gödel sets transfer first-order validity

A *Gödel set* is a topologically closed subset $V \subseteq [0, 1]$ containing $0$ and $1$, regarded as a subalgebra of the standard [Gödel chain](goedel-chains.md) $[0, 1]_{\mathrm{G}}$ (in particular, $(V, \leq)$ is a [complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md) under the usual order on $[0, 1]$, so every $V$-model is safe). Let $V$ and $W$ be Gödel sets. A *G-embedding* $h : V \to W$ is a strictly increasing ($a < b$ implies $h(a) < h(b)$), continuous map with $h(0) = 0$ and $h(1) = 1$.

Fix a countable first-order language with finitely or countably many predicate symbols and finitely or countably many function symbols of each finite arity (where constant symbols are $0$-ary function symbols; in particular this covers the language of predicate and constant symbols on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md) and its monadic fragment of unary predicate symbols only), with connectives $\wedge$, $\vee$, $\to$, $\bot$ and quantifiers $\forall$, $\exists$.

1. For every $V$-model $\mathbf{M}$ (with nonempty domain $M$, interpretations $f^{\mathbf{M}} : M^k \to M$ for $k$-ary function symbols, and $r_P : M^n \to V$ for $n$-ary predicate symbols), let $\mathbf{M}_h$ be the $W$-model with the same domain and function interpretations and with predicate interpretations $h \circ r_P : M^n \to W$. Then for every formula $\varphi$ and every evaluation $v$ of the variables in $M$,

$$
\|\varphi\|^{W}_{\mathbf{M}_h, v} = h(\|\varphi\|^{V}_{\mathbf{M}, v}).
$$

2. Every formula valid over $W$ is valid over $V$: $\mathrm{TAUT}_{W}\forall \subseteq \mathrm{TAUT}_{V}\forall$, and in particular $\mathrm{monTAUT}_{W}\forall \subseteq \mathrm{monTAUT}_{V}\forall$.
3. If $h$ is bijective, then $\mathrm{TAUT}_{V}\forall = \mathrm{TAUT}_{W}\forall$ and $\mathrm{monTAUT}_{V}\forall = \mathrm{monTAUT}_{W}\forall$.

## Remarks

The source's claims beyond the statement above. Baaz, Preining and Zach state Lemma 2.11 more generally for semantic entailment $\Gamma \models_W A$, meaning $\inf\{\mathcal{I}(B) : B \in \Gamma\} \leq \mathcal{I}(A)$ for every $W$-interpretation $\mathcal{I}$: a G-embedding $h : V \to W$ gives $\Gamma \models_W A \implies \Gamma \models_V A$, and a bijective G-embedding gives $\Gamma \models_W A \iff \Gamma \models_V A$ (Definition 2.3, p. 6; Definition 2.10 and Lemma 2.11, p. 8). They derive Lemma 2.11 from Lemma 2.8, which transfers truth values along any strictly monotonic map on the set of subformula values that preserves $0$, $1$ and existing infima and suprema (Definition 2.7 and Lemma 2.8, pp. 7–8).

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [Gödel chains](goedel-chains.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)

## Proof depends on

None.

## Sources

- M. Baaz, N. Preining and R. Zach, "First-Order Gödel Logics", *Annals of Pure and Applied Logic* 147(1–2):23–47, 2007, doi:10.1016/j.apal.2007.03.001 (not read; unverified); read in the authors' 41-page copy at <https://richardzach.org/wp-content/uploads/2022/01/bpz-apal.pdf>, whose numbering and page numbers are cited, and checked against arXiv:math/0601147v1, <https://arxiv.org/abs/math/0601147v1>: Section 2.1, Definitions 2.1–2.4, pp. 5–6 (Gödel sets, semantics and entailment), Definition 2.7 and Lemma 2.8, pp. 7–8, and Definition 2.10 and Lemma 2.11 with proof, p. 8.
