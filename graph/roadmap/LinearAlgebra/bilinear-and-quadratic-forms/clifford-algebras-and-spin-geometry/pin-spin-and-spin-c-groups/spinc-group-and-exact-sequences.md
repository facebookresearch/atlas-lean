# Exact sequences and unitary lift for Spin^c(n)

The complex spin group $\mathrm{Spin}^c(n) = (\mathrm{Spin}(n) \times \mathrm{U}(1))/\{\pm(1, 1)\}$ sits in canonical exact sequences with $\mathrm{SO}(n)$ and $\mathrm{U}(1)$ and admits a canonical lift from $\mathrm{U}(m)$ into $\mathrm{Spin}^c(2m)$.

Let $n \ge 1$ and $\mathrm{Spin}^c(n) = (\mathrm{Spin}(n) \times \mathrm{U}(1))/\{\pm(1, 1)\} \subset \mathbb{C}\ell_n^\times$.

1. **Covering and determinant homomorphisms:** Define the projection $\xi_c : \mathrm{Spin}^c(n) \to \mathrm{SO}(n)$ by $\xi_c([g, z]) = \widetilde{\operatorname{Ad}}_g$, and the **determinant character** $\det_c : \mathrm{Spin}^c(n) \to \mathrm{U}(1)$ by $\det_c([g, z]) = z^2$. Together they fit into three short exact sequences of compact Lie groups:

$$
1 \longrightarrow \mathrm{U}(1) \longrightarrow \mathrm{Spin}^c(n) \xrightarrow{\;\xi_c\;} \mathrm{SO}(n) \longrightarrow 1,
$$

$$
1 \longrightarrow \mathrm{Spin}(n) \longrightarrow \mathrm{Spin}^c(n) \xrightarrow{\;\det_c\;} \mathrm{U}(1) \longrightarrow 1,
$$

$$
1 \longrightarrow \{\pm 1\} \longrightarrow \mathrm{Spin}^c(n) \xrightarrow{\;(\xi_c,\, \det_c)\;} \mathrm{SO}(n) \times \mathrm{U}(1) \longrightarrow 1.
$$

2. **Canonical lift of $\mathrm{U}(m)$:** For every $m \ge 1$, the standard inclusion $\mathrm{U}(m) \hookrightarrow \mathrm{SO}(2m)$ lifts canonically to a Lie group homomorphism $\tilde{\iota} : \mathrm{U}(m) \to \mathrm{Spin}^c(2m)$ satisfying $\xi_c \circ \tilde{\iota} = \iota$ and $\det_c \circ \tilde{\iota} = \det_{\mathbb{C}} : \mathrm{U}(m) \to \mathrm{U}(1)$.

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Appendix D (pp. 390–401).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
