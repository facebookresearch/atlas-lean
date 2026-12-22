# Transitive closure logic of the infinite grid is undecidable

The theory of the infinite grid $(\omega^2, S_1, S_2)$ in first-order logic with transitive closure is undecidable already when transitive closure is applied only to binary relations, without parameters, with nesting depth two; with unnested transitive closure the theory is decidable.

**Transitive closure logic.** $\mathrm{FO(TC)}$ extends first-order logic by formulas $[\mathrm{TC}_{\bar{x},\bar{y}}\,\varphi(\bar{x},\bar{y},\bar{z})]\,\bar{s},\bar{t}$, where $\bar{x}, \bar{y}, \bar{s}, \bar{t}$ are tuples of variables of the same length $k > 0$ and $\bar{x}, \bar{y}$ are disjoint. Given values $\bar{c}$ of the parameters $\bar{z}$, it holds of $\bar{s}, \bar{t}$ iff $(\bar{s}, \bar{t})$ is in the transitive closure of the relation $\{(\bar{a}, \bar{b}) : \varphi(\bar{a}, \bar{b}, \bar{c})\}$ on $k$-tuples. $\mathrm{FO(TC)}_{(1)}$ allows only $k = 1$ (transitive closures of binary relations), and $\mathrm{FO(TC)}^l_{(1)}$ further bounds the nesting depth of $\mathrm{TC}$ operators by $l$.

**The grid.** $\mathcal{G} = (\omega^2, S_1, S_2)$ with $S_1 = \{((i,j),(i+1,j))\}$ and $S_2 = \{((i,j),(i,j+1))\}$; it is the asynchronous product of two copies of $(\omega, \mathrm{succ})$.

**Theorem (Wöhrle and Thomas).** The $\mathrm{FO(TC)}^2_{(1)}$-theory of $\mathcal{G}$, that is, the set of $\mathrm{FO(TC)}^2_{(1)}$ sentences true in $\mathcal{G}$, is undecidable (Theorem 4.2). This holds already for sentences whose $\mathrm{TC}$ operators use no parameters.

In contrast, the $\mathrm{FO(TC)}^1_{(1)}$-theory of $\mathcal{G}$, parameters allowed, is decidable (Theorem 4.3), and the $\mathrm{FO(TC)}_{(1)}$-theory of each component $(\omega, \mathrm{succ})$ is decidable, being interpretable in its monadic second-order theory.

## Depends on

- [Formulas of first-order logic with transitive closure](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/transitive-closure-logic-and-nl/tcfo.md)
- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tarski's undefinability theorem](../../proof-theory/g-del-s-incompleteness-theorems/tarski-s-undefinability-theorem.md)

## Expansion

Points of $\mathcal{G}$ code pairs of naturals, and $\mathrm{FO(TC)}_{(1)}$ over $\mathcal{G}$ corresponds to $\mathrm{FO(TC)}_{(2)}$ over $(\omega, \mathrm{succ})$ (Lemma 4.1). Addition is $a + b = c$ iff $(0, a)$ reaches $(b, c)$ by simultaneous successor steps. Since $xy = ((x+y)^2 - x^2 - y^2)/2$, multiplication reduces to squaring, and $x^2 = \sum_{i<x} (2i+1)$ is defined by a second, nested transitive closure. Thus first-order arithmetic $\mathrm{FO}(\omega, +, \times)$, whose theory is undecidable, is interpreted without parameters. The decidable case reduces to Presburger arithmetic. The paper's compositional theorem shows that $\mathrm{FO}$ with reachability predicates is preserved by finitely synchronized products, so the grid result marks the limit of that theorem.

- Prove that for every $k \ge 1$ and every $\mathrm{FO(TC)}^n_{(k)}$ sentence $\varphi$ there is an $\mathrm{FO(TC)}^n_{(2k)}$ sentence $\tilde\varphi$ with $\mathcal G \models \varphi$ if and only if $\mathcal N = (\omega, \mathrm{succ})$ $\models \tilde\varphi$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, Lemma 4.1(a)).
- Prove that the maps $\pi_1(x_1, x_2) = (x_1, 0)$, $\pi_2(x_1, x_2) = (0, x_2)$, $\mathrm{swap}_1(x, 0) = (0, x)$, $\mathrm{swap}_2(0, x) = (x, 0)$ and $\mathrm{comb}((x, 0), (0, y)) = (x, y)$ on $\omega^2$ are definable over $\mathcal G$ in $\mathrm{FO(TC)}_{(1)}$ without parameters (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Lemma 4.1).
- Prove that for every $k \ge 1$ and every $\mathrm{FO(TC)}^n_{(2k)}$ sentence $\varphi$ there is an $\mathrm{FO(TC)}^n_{(k)}$ sentence $\hat\varphi$ with $\mathcal N = (\omega, \mathrm{succ})$ $\models \varphi$ if and only if $\mathcal G \models \hat\varphi$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, Lemma 4.1(b)).
- Prove that for every $k \ge 1$ and every $\mathrm{FO(TC)}^n_{(2k)}$ sentence $\varphi$ whose $\mathrm{TC}$ operators have no parameters there is an $\mathrm{FO(TC)}^n_{(k)}$ sentence $\hat\varphi$ whose $\mathrm{TC}$ operators have no parameters, with $\mathcal N = (\omega, \mathrm{succ})$ $\models \varphi$ if and only if $\mathcal G \models \hat\varphi$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Lemma 4.1).
- Prove that for $b \ge 1$, $a + b = c$ holds in $\omega$ if and only if $\mathcal N = (\omega, \mathrm{succ})$ $\models [\mathrm{TC}_{x_1 x_2, y_1 y_2}\, S x_1 y_1 \wedge S x_2 y_2]\, (0, a), (b, c)$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.2).
- Prove that the $\mathrm{FO(TC)}_{(2)}$ formula $\psi(x, y) = [\mathrm{TC}_{x_1 x_2, y_1 y_2}\, y_2 = x_2 + (x_2 - x_1) + 2 \wedge y_1 = x_2]\, (0, 1), (x, y)$ holds in $\mathcal N = (\omega, \mathrm{succ})$ of $(a, b)$ exactly when $(a, b) = ((k - 1)^2, k^2)$ for some $k \ge 2$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.2).
- Prove that the formula $\chi(x, y) = \exists z_1\, \big(\psi(z_1, y) \wedge \tfrac{y - z_1 + 1}{2} = x\big)$ holds in $\mathcal N = (\omega, \mathrm{succ})$ of $(a, b)$ exactly when $a \ge 2$ and $b = a^2$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.2).
- Prove that multiplication is definable in $\mathcal N = (\omega, \mathrm{succ})$ in $\mathrm{FO(TC)}^2_{(2)}$ without parameters (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.2).
- Prove that the first-order theory of $(\omega, +, \times)$ is undecidable (used without proof in Wöhrle and Thomas, 2007, arXiv:0710.5659v2, Section 4).
- Prove that for every first-order formula $\psi(x_1, \dots, x_n)$ over $\mathcal G$ there is an $r > 0$ such that $\psi$ is equivalent over $\mathcal G$ to a disjunction of formulas each fixing the isomorphism type of the union of the $r$-spheres around $x_1, \dots, x_n$ (used without proof in Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.3, citing Hanf, *Model-theoretic methods in the study of elementary logic*, 1965).
- Prove that each such sphere-type formula is equivalent, over the coordinates of $x_1, \dots, x_n$, to a conjunction of conditions $x_{ih} = k$ for $0 \le k \le r$ or $x_{ih} > r$, $(x_{i1}, x_{i2}) = (x_{j1}, x_{j2}) + (k, l)$ for $-2r \le k, l \le 2r$, and $\mathrm{dist}((x_{i1}, x_{i2}), (x_{j1}, x_{j2})) > 2r$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.3).
- Prove that the transitive closure of a finite disjunction of such coordinate formulas can be rewritten as a finite disjunction of transitive closures of single disjuncts of the same format (stated without proof in Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.3).
- Prove that the transitive closure of a single such disjunct is definable in Presburger arithmetic: it is cofinite outside a finite initial segment and the border stripes when the disjunct excludes a $2r$-sphere, and otherwise its reachable set is a finite union of paths in the initial segment and sets $\{(s', t') + y_1 (k_1, l_1) + \dots + y_N (k_N, l_N) : y_i \ge 0\}$ (Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.3).
- Prove that Presburger arithmetic, the first-order theory of $(\omega, +, 0)$, is decidable (used without proof in Wöhrle and Thomas, 2007, arXiv:0710.5659v2, proof of Theorem 4.3).

## Sources

- Stefan Wöhrle and Wolfgang Thomas, "Model checking synchronized products of infinite transition systems", *Logical Methods in Computer Science* 3(4):5, 2007, doi:10.2168/LMCS-3(4:5)2007; read as arXiv:0710.5659v2, <https://arxiv.org/abs/0710.5659v2>: Section 2.2 (transitive closure logic and its fragments $\mathrm{FO(TC)}^l_{(k)}$), Theorems 4.2 and 4.3 and Section 4 of arXiv:0710.5659v2.
- arXiv:0710.5659v2 (2007), read; published as S. Wöhrle and W. Thomas, *Model checking synchronized products of infinite transition systems*, Logical Methods in Computer Science 3(4:5) (2007). The step locators follow the arXiv version.
