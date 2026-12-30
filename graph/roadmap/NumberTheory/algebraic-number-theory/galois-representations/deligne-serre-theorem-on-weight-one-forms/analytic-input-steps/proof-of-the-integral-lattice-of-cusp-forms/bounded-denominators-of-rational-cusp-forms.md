# Bounded denominators of cusp forms on Γ₁(N) with rational q-expansions

Let $k \ge 1$ and $N \ge 1$, let $S$ be the space of cusp forms of weight $k$ on $\Gamma_1(N)$, and for
$d \in (\mathbb{Z}/N\mathbb{Z})^*$ let $R_d$ be the operator $f \mapsto f|_k \gamma$ on $S$, for any $\gamma \in \Gamma_0(N)$ whose
lower right entry is congruent to $d$ modulo $N$, with $(f|_k\gamma)(z) = (cz + d')^{-k} f\bigl(\frac{az + b}{cz + d'}\bigr)$
for $\gamma = \left(\begin{smallmatrix} a & b \\ c & d' \end{smallmatrix}\right)$. Let $f \in S$ have all its $q$-expansion
coefficients in $\mathbb{Q}$. Then there is an integer $m \ge 1$ such that, for every $d \in (\mathbb{Z}/N\mathbb{Z})^*$, all the
$q$-expansion coefficients of $m \cdot (f|R_d)$ lie in $\mathbb{Z}$.

Deligne and Serre deduce this from the Tate curve being defined over $\mathbb{Z}((q)) \otimes \mathbb{Q}$ (Remarque 2.8): for a
form $f$ defined over a ring $R$ they set $f_\infty(q) = f(\mathbf{G}_m/q^{\mathbb{Z}}, \mathrm{Id})/(dt/t)^{\otimes k}$, an element of
$\mathbb{Z}((q)) \otimes R$ (§2.5), so that for $R = \mathbb{Q}$ its coefficients have a common denominator. Each $f|R_d$ again
has rational coefficients ([rational structure](rational-structure-on-cusp-forms.md), item 3), and a common multiple of
the denominators of the finitely many $f|R_d$ is an $m$ as above. They note that for $k \ge 2$ one may instead use
théorème 3.5.2 of Shimura's book, and bring weight $1$ to weight $13$ by multiplying by $\Delta$ (Remarque 2.8).

## Depends on

- [Cusp form](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for the space $S$
- [Congruence subgroup $\Gamma_1(N)$](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Congruence subgroup $\Gamma_0(N)$](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for the operators $R_d$

## Proof depends on


- [Cusp forms on Γ₁(N) with rational q-expansions span all cusp forms](rational-structure-on-cusp-forms.md), for the rationality of the coefficients of each $f|R_d$
- [Normalized evaluation on the Tate curve](normalized-tate-evaluation.md)
- [Common denominators in rationalized integral Laurent series](rationalized-series-common-denominator.md)

## Expansion

Normalized evaluation gives membership in $\mathbb{Z}((q))\otimes_{\mathbb{Z}}R$ once the Tate datum is supplied. For $R=\mathbb{Q}$, the Laurent-series lemma clears denominators directly in the image in $\mathbb{Q}((q))$. Once the evaluation is identified with the analytic expansion of a cusp form, there are no negative powers of $q$, so the cleared series is in $\mathbb{Z}[[q]]$. The remaining steps are:

- Construct the Tate curve $\mathbf{G}_m/q^{\mathbb{Z}}$ over $\mathbb{Z}((q))=\mathbb{Z}[[q]][q^{-1}]$, including the invariant differential $dt/t$ and the natural embedding $\mathrm{Id}$ of $\mu_N$ (Deligne–Rapoport, VII, §1, cited in Deligne–Serre §2.5).
- Identify the formal Tate evaluation with the analytic expansion in $q=e^{2\pi iz}$ for forms holomorphic at infinity, in particular cusp forms (Deligne–Rapoport, VII, §4, cited in Deligne–Serre §2.5).
- Identify analytic cusp forms on $\Gamma_1(N)$ with geometric cusp forms over $\mathbb{C}$ (Deligne–Serre §2.4, p. 511), and use the coefficient criterion of §2.6, p. 512, to show that a form with rational expansion coefficients is defined over $\mathbb{Q}$. Apply this to each $f|R_d$ before evaluating over $\mathbb{Q}$.
- Alternatively, use Shimura’s Theorem 3.5.2 for $k\ge 2$ and justify the weight-one reduction by multiplication by the weight-$12$ discriminant form $\Delta$, including why bounded denominators for $\Delta f$ give bounded denominators for $f$ (Deligne–Serre, Remarque 2.8).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §2.5, pp. 511–512; the proof of Proposition 2.7 ("les séries
  $(f \mid \mathrm{R}_d)_\infty(q)$ appartiennent à $\mathbf{Z}[[q]] \otimes \mathbf{Q}$, donc ont des dénominateurs bornés") and
  Remarque 2.8, p. 512.
- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, in *Modular functions of one variable
  II*, Lecture Notes in Math. 349, Springer (1973), 143–316: VII, §1, as cited in Deligne–Serre (1974), p. 511, and VII, §4,
  as cited there on p. 512; not read.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc. Japan 11, Iwanami
  Shoten and Princeton University Press, 1971: théorème 3.5.2, as cited in Deligne–Serre (1974), Remarque 2.8, p. 512;
  not read.
