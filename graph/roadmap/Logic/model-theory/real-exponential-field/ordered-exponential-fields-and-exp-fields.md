# Ordered exponential fields, EXP-fields and the real exponential field

**Languages.** The first-order *language of ordered rings* is $\mathcal{L}_{\mathrm{or}} = \{+, -, \cdot, 0, 1, <\}$, with binary function symbols $+, \cdot$, unary function symbol $-$, constant symbols $0, 1$, and binary relation symbol $<$. The first-order *language of ordered exponential rings* (or *ordered exponential fields*) is $\mathcal{L}_{\exp} = \mathcal{L}_{\mathrm{or}} \cup \{\exp\}$, where $\exp$ is a unary function symbol (also written $E$).

**Ordered exponential fields.** Let $(K, +, -, \cdot, 0, 1, <)$ be an ordered field. An *exponential* on $K$ is an order-preserving group isomorphism $\exp : (K, +, 0, <) \to (K^{>0}, \cdot, 1, <)$ from the ordered additive group of $K$ onto the ordered multiplicative group of positive elements of $K$; its inverse is denoted $\log$. The $\mathcal{L}_{\exp}$-structure $(K, +, -, \cdot, 0, 1, <, \exp)$ is an *ordered exponential field*, abbreviated $(K, \exp)$, and the first-order $\mathcal{L}_{\exp}$-theory of ordered exponential fields is denoted $T_{\mathrm{oef}}$. A subfield $F \subseteq K$ is *exponentially closed* in $(K, \exp)$ if the restriction $\exp|_F$ is an exponential on $F$ (that is, $\exp(F) = F^{>0}$).

**Real exponential field and its theories.** The *real exponential field* is $\mathbb{R}_{\exp} = (\mathbb{R}, +, -, \cdot, 0, 1, <, \exp_{\mathbb{R}})$, where $\exp_{\mathbb{R}}(x) = e^x$ is the standard real exponential function. Its [complete theory](../../first-order-logic/theory-of-structure.md) in $\mathcal{L}_{\exp}$ is $T_{\exp} = \operatorname{Th}(\mathbb{R}_{\exp})$; models of $T_{\exp}$ are called *models of real exponentiation*. For any $\mathcal{L}$-structure $\mathcal{M}$, its *existential theory* $\operatorname{Th}_\exists(\mathcal{M})$ is the set of all existential $\mathcal{L}$-sentences true in $\mathcal{M}$, and its *universal theory* $\operatorname{Th}_\forall(\mathcal{M})$ is the set of all universal $\mathcal{L}$-sentences true in $\mathcal{M}$. In particular, $T_{\exp}^\exists = \operatorname{Th}_\exists(\mathbb{R}_{\exp})$ and $T_{\exp}^\forall = \operatorname{Th}_\forall(\mathbb{R}_{\exp})$.

**First-order differentiability and $\mathrm{EXP}$-fields.** On an ordered field $K$, a function $f : K \to K$ is *continuous* at $a \in K$ if for every $\varepsilon \in K^{>0}$ there exists $\delta \in K^{>0}$ such that for all $x \in K$, $|x - a| < \delta \to |f(x) - f(a)| < \varepsilon$, and is *differentiable* at $a \in K$ with derivative $f'(a) = b \in K$ if for every $\varepsilon \in K^{>0}$ there exists $\delta \in K^{>0}$ such that for all $h \in K$,

$$
0 < |h| < \delta \implies \left|\frac{f(a + h) - f(a)}{h} - b\right| < \varepsilon
$$

(equivalently, $|f(a + h) - f(a) - b h| < \varepsilon |h|$). The function $f$ is continuous (respectively, differentiable) on $K$ if this holds for all $a \in K$. Denote by $\mathrm{EXP}$ the first-order $\mathcal{L}_{\exp}$-sentence expressing that $\exp$ is differentiable on $K$ with $\exp'(x) = \exp(x)$ for all $x$ and $\exp(0) = 1$. An *$\mathrm{EXP}$-field* is an ordered exponential field satisfying $\mathrm{EXP}$, and its exponential is called an *$\mathrm{EXP}$-exponential*.

**Exponential polynomials of depth $1$.** Let $K$ be an ordered field, let $e : K \to K$ be a unary function, let $A \subseteq K$ be a subring, and let $n \ge 1$ be a natural number. The ring of *$e$-polynomials* over $A$ in $n$ variables is

$$
A[x_1, \dots, x_n]_e = \bigl\{p\bigl(x_1, \dots, x_n, e(x_1), \dots, e(x_n)\bigr) \;\big|\; p \in A[x_1, \dots, x_n, y_1, \dots, y_n]\bigr\}
$$

(for $n = 0$, the ring reduces to $A$). When $e = \exp$ is an exponential, $A[\bar{x}]_{\exp}$ is the ring of *exponential polynomials* (of exponentiation depth $1$) over $A$. Denote by $T_{\exp}^\exists(\mathrm{pol}) = \{\exists \bar{x}\, p(\bar{x}) = 0 \in T_{\exp} \mid p \in \mathbb{Z}[\bar{x}]_{\exp}\}$ and $T_{\exp}^\forall(\mathrm{pol}) = \{\forall \bar{x}\, p(\bar{x}) > 0 \in T_{\exp} \mid p \in \mathbb{Z}[\bar{x}]_{\exp}\}$ the existential and universal exponential-polynomial subtheories of $T_{\exp}$.

**Natural valuation and residue exponential fields.** On an ordered field $K$, two elements $x, y \in K^\times$ are *archimedean equivalent* ($x \sim y$) if there exists a positive integer $m$ with $m|x| \ge |y|$ and $m|y| \ge |x|$; write $x \ll y$ if $m|x| < |y|$ for all positive integers $m$. The *natural valuation* $v : K \to v(K^\times) \cup \{\infty\}$ maps $x \in K^\times$ to its equivalence class $[x]$ and $0$ to $\infty$, where $v(K^\times)$ is an ordered abelian group with $[x] + [y] = [xy]$, identity $0 = [1]$, and order $[y] < [x] \iff x \ll y$. Its *valuation ring* is $\mathcal{O}_v = \{x \in K \mid v(x) \ge 0\}$, its maximal ideal of *infinitesimals* is $\mathcal{I}_v = \{x \in K \mid v(x) > 0\}$, its group of *positive units* is $\mathcal{U}_v^{>0} = \{x \in K^{>0} \mid v(x) = 0\}$, and its ordered *residue field* is $\overline{K} = \mathcal{O}_v / \mathcal{I}_v$ (with residue map $a \mapsto \overline{a}$ and order $\overline{a} > 0 \iff a > \mathcal{I}_v$). An exponential $\exp$ on $K$ is *$v$-compatible* if $\exp(\mathcal{O}_v) = \mathcal{U}_v^{>0}$ and $\exp(\mathcal{I}_v) = 1 + \mathcal{I}_v$; it then induces the *residue exponential* $\overline{\exp}(\overline{a}) = \overline{\exp(a)}$ on $\overline{K}$, forming the *residue exponential field* $(\overline{K}, \overline{\exp})$. In the degenerate archimedean case, $v(K^\times) = \{0\}$, $\mathcal{O}_v = K$, $\mathcal{I}_v = \{0\}$, $\overline{K} \cong K$, and every exponential on $K$ is $v$-compatible with $(\overline{K}, \overline{\exp}) \cong (K, \exp)$.

## Depends on

- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Language of rings with exponentiation](../wilkie-s-conjecture/exp-ring.md): orderless reduct $\mathcal{L}_{\mathrm{ring}} \cup \{\exp\}$; here $\mathcal{L}_{\exp}$ additionally includes the binary order symbol $<$

## Proof depends on

None.

## Remarks

Krapp (2019, *J. Log. Anal.* 11:1, §2, p. 3) writes $\mathcal{L}_{\exp} = (+, \cdot, 0, 1, <, \exp)$ without an explicit unary minus symbol and writes $R_v, I_v$ for $\mathcal{O}_v, \mathcal{I}_v$; Krapp (2019, Doctoral Thesis, Notation 2.2, p. 7) and Krapp (2024, *Bull. Lond. Math. Soc.* 56(3), §1, p. 908) include unary minus in $\mathcal{L}_{\mathrm{or}} = \{+, -, \cdot, 0, 1, <\}$. Both signatures define the same definable sets and theories over rings.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): Chapter 2, Definitions 2.1, 2.4–2.5, 2.8, 2.10, 2.12, 2.19–2.20 and Notations 2.2, 2.16, 2.18, pp. 7–13; §4.1.1, Definition 4.2, p. 54; §4.2, Definition 4.45, p. 70, Notation 4.47, p. 71, and Notation 4.52, p. 74; Appendix A.4, Definitions A.4.3, A.4.10–A.4.11, pp. 227–230.
- L. S. Krapp, "Value Groups and Residue Fields of Models of Real Exponentiation", *Journal of Logic and Analysis* 11:1 (2019), 1–23, doi:10.4115/jla.2019.11.1 (<https://kops.uni-konstanz.de/handle/123456789/54697>, direct PDF <https://kops.uni-konstanz.de/server/api/core/bitstreams/89b7c4e7-8f76-4853-a9aa-3e51be06c279/content>): §2, p. 3; §3, pp. 6–7.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §1 and §1.1, pp. 907–909; §3, p. 910.
