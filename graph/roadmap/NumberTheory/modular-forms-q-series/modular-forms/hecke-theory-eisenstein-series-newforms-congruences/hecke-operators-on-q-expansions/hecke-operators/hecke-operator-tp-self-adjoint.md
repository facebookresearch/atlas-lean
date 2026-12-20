# Hecke operators $T_p$, $p \nmid N$, are self-adjoint for the Petersson product on $S_2(\Gamma_0(N))$

Let $N \ge 1$, let $p$ be a prime with $p \nmid N$, and let $S_2(\Gamma_0(N))$ be the space of
[cusp forms](../../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for [$\Gamma_0(N)$](../../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let
$\langle f, g \rangle$ be the [Petersson pairing](../../../petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md) on
$S_2(\Gamma_0(N))$,

$$\langle f, g \rangle = \int_{\Gamma_0(N) \backslash \mathbb{H}} \overline{f(\tau)} \, g(\tau) \, (\operatorname{Im} \tau)^2 \, d\mu(\tau),$$

with $d\mu = dx \, dy / y^2$, and let $T_p$ be the [Hecke operator](../../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)

$$T_p f = \sum_{j=0}^{p-1} f \mid_2 \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix} + f \mid_2 \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix},$$

the double coset operator of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$. Then for all
$f, g \in S_2(\Gamma_0(N))$,

$$\langle T_p f, g \rangle = \langle f, T_p g \rangle.$$

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31,
  <https://www.jmilne.org/math/CourseNotes/MF.pdf>: Lemma 5.22, p. 76, $\langle f \mid_k \alpha, g \mid_k \alpha \rangle = \langle f, g \rangle$
  for $\alpha \in \mathrm{GL}_2(\mathbb{R})^+$, computed on a smaller congruence subgroup and normalized by the
  quotient of the volumes of the fundamental domains; Theorem 5.23 and Lemma 5.24, p. 77,
  $\langle T(n) f, g \rangle = \langle f, T(n) g \rangle$ at level one, with $\alpha' = p \, \alpha^{-1}$. Read.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §5.5, Theorem 5.5.3. As cited, not read.
