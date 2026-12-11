# Eta products that are weight-two cusp forms on $\Gamma_0(N)$

Let $N \ge 1$ be an integer. For each positive divisor $\delta$ of $N$ write $\delta' = N / \delta$, and let
$(r_\delta)_{\delta \mid N}$ be nonnegative integers, one for each positive divisor $\delta$ of $N$. Let $\eta$ be the
[Dedekind eta function](eta.md) and, for $z$ in the upper half-plane,

$$g(z) = \prod_{\delta \mid N} \eta(\delta z)^{r_\delta}.$$

Suppose that

- (A) $\sum_{\delta \mid N} r_\delta \, \delta' \equiv 0 \pmod{24}$,
- (B) $\sum_{\delta \mid N} r_\delta \, \delta \equiv 0 \pmod{24}$,
- (C) $\sum_{\delta \mid N} r_\delta = 4$, and
- (D) $\prod_{\delta \mid N} (\delta')^{r_\delta}$ is the square of an integer.

Then $g$ is a [cusp form](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for the
[congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md).

## Remarks

The source's claims beyond the statement above.

- Ligozat, p. 29: « Remarque. Cette méthode ne permet pas d'obtenir toutes les formes paraboliques de poids 2, même si l'on se limite à $N \in \mathfrak{M}_1$ (cf. (3.1.2)). »

## Depends on

- [The Dedekind eta function](eta.md), for $\eta$
- [Cusp form](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for cusp forms of weight $2$
- [Congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(N)$

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links, following Ligozat's proof of his
Proposition 3.1.1 (p. 29) from the results of Newman that he recalls on p. 28:

- the transformation of $\eta$ under a matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ of $\mathrm{SL}(2, \mathbb{Z})$ with
  $c > 0$, $\eta\bigl(\frac{az + b}{cz + d}\bigr) = \varepsilon \cdot (-i(cz + d))^{1/2} \eta(z)$ with
  $\varepsilon = \exp(-i\pi\alpha)$ for an integer $\alpha$ depending on the matrix (p. 28, (i));
- the congruence modulo $2$ for $\alpha$ when $a$ is prime to $6$ (p. 28, (ii));
- the generators of $\Gamma_0(N)$ that the proof uses (p. 28, (iii));
- the vanishing of $g$ at every cusp of $\Gamma_0(N)$ (p. 29).

The source prints condition (A) of Proposition 3.1.1 as $\sum_{\delta \mid N} r_\delta . \delta \equiv 0 \pmod{24}$, the same as
(B) (p. 28). Its proof (p. 29) uses both $\sum_{\delta \mid N} r_\delta . \delta'$ and $\sum_{\delta \mid N} r_\delta . \delta$, and its
Proposition 3.2.1 (p. 31) prints (A) as $\sum_{\delta \mid N} r_\delta . \delta' \equiv 0 \pmod{24}$; the statement above reads (A)
with $\delta'$.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 28, §3.1 (« On désigne par $\delta$ un diviseur positif de $N$, et par $\delta'$ l'entier défini par $\delta\delta' = N$. On note $\underline{r} = (r_\delta)$ une famille d'entiers positifs ou nuls, indexés par l'ensemble des diviseurs positifs de $N$, et on considère la forme modulaire $g_{\underline{r}}(z) = \prod_{\delta \mid N} \eta(\delta z)^{r_\delta}$. ») and Proposition 3.1.1, pp. 28–29 (« Alors $g_{\underline{r}}(z)$ est une forme parabolique de poids 2 sur $\Gamma_0(N)$. »); p. 31, Proposition 3.2.1, condition (A) (« $\sum_{\delta \mid N} r_\delta . \delta' \equiv 0$ (mod. 24) »).
- M. Newman, *Construction and application of a class of modular functions*, Proc. London Math. Soc. (3) 7 (1957),
  334–350, and *II*, ibid. (3) 9 (1959), 373–387, as cited by Ligozat on p. 28 for (i)–(iii) (reference [22],
  p. 80); not read for this page.
