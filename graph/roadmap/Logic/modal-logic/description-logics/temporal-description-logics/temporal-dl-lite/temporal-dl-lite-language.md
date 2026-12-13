# The temporal description logic $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$

The language of $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ has *object names* $a_0, a_1, \dots$, *concept names* $A_0, A_1, \dots$, *local role names* $P_0, P_1, \dots$ and *rigid role names* $G_0, G_1, \dots$. Its *roles* $R$, *basic concepts* $B$ and *concepts* $C$ are given by

$$
S ::= P_i \mid G_i, \qquad R ::= S \mid S^-, \qquad B ::= \bot \mid A_i \mid {\geq}\, q\, R, \qquad C ::= B \mid \neg C \mid C_1 \sqcap C_2 \mid C_1 \,\mathcal{U}\, C_2 \mid C_1 \,\mathcal{S}\, C_2,
$$

where $q \geq 1$ is a natural number. An *interpretation* $\mathcal{I}$ assigns to each integer $n \in \mathbb{Z}$ an interpretation $\mathcal{I}(n) = (\Delta^{\mathcal{I}}, a_0^{\mathcal{I}}, \dots, A_0^{\mathcal{I}(n)}, \dots, P_0^{\mathcal{I}(n)}, \dots, G_0^{\mathcal{I}(n)}, \dots)$, where the domain $\Delta^{\mathcal{I}}$ is a nonempty set, the same for all $n$, $a_i^{\mathcal{I}} \in \Delta^{\mathcal{I}}$, $A_i^{\mathcal{I}(n)} \subseteq \Delta^{\mathcal{I}}$, $P_i^{\mathcal{I}(n)}, G_i^{\mathcal{I}(n)} \subseteq \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$ and $G_i^{\mathcal{I}(n)} = G_i^{\mathcal{I}(m)}$ for all $i \in \mathbb{N}$ and $n, m \in \mathbb{Z}$, and $a_i^{\mathcal{I}} \neq a_j^{\mathcal{I}}$ for $i \neq j$ (the *unique name assumption*). Roles and concepts are interpreted by

$$
\begin{aligned}
(S^-)^{\mathcal{I}(n)} &= \{(y, x) \mid (x, y) \in S^{\mathcal{I}(n)}\}, \qquad \bot^{\mathcal{I}(n)} = \emptyset, \qquad (\neg C)^{\mathcal{I}(n)} = \Delta^{\mathcal{I}} \setminus C^{\mathcal{I}(n)}, \qquad (C_1 \sqcap C_2)^{\mathcal{I}(n)} = C_1^{\mathcal{I}(n)} \cap C_2^{\mathcal{I}(n)},\\
({\geq}\, q\, R)^{\mathcal{I}(n)} &= \{x \mid \sharp\{y \mid (x, y) \in R^{\mathcal{I}(n)}\} \geq q\},\\
(C_1 \,\mathcal{U}\, C_2)^{\mathcal{I}(n)} &= \textstyle\bigcup_{k > n} \bigl(C_2^{\mathcal{I}(k)} \cap \bigcap_{n < m < k} C_1^{\mathcal{I}(m)}\bigr), \qquad (C_1 \,\mathcal{S}\, C_2)^{\mathcal{I}(n)} = \textstyle\bigcup_{k < n} \bigl(C_2^{\mathcal{I}(k)} \cap \bigcap_{n > m > k} C_1^{\mathcal{I}(m)}\bigr).
\end{aligned}
$$

The operators $\Diamond_F C = \neg\bot \,\mathcal{U}\, C$ (some time in the future), $\Box_F C = \neg \Diamond_F \neg C$, $\bigcirc_F C = \bot \,\mathcal{U}\, C$ (next time), their past counterparts $\Diamond_P$, $\Box_P$ and $\bigcirc_P$ (with $\mathcal{S}$ in place of $\mathcal{U}$), $\Diamond^{*} C = \Diamond_F \Diamond_P C$ (some time) and $\Box^{*} C = \Box_F \Box_P C$ (always), as well as $C_1 \sqcup C_2$, $\exists R$ and $\top = \neg\bot$, are abbreviations.

## Remarks

The source states: "The language of $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ contains *object names* $a_0, a_1, \dots$, *concept names* $A_0, A_1, \dots$, *local role names* $P_0, P_1, \dots$ and *rigid role names* $G_0, G_1, \dots$. *Roles* $R$, *basic concepts* $B$ and *concepts* $C$ are defined as follows" (p. 245), and "where $q \geq 1$ is a natural number (the results obtained below do not depend on whether $q$ is given in unary or binary)." (p. 245). On the unique name assumption it states: "We adopt the unique name assumption according to which $a_i^{\mathcal{I}} \neq a_j^{\mathcal{I}}$, for $i \neq j$, although our complexity results would not change if we dropped it, apart from the NLogSpace bound of Theorem 4, which would increase to NP (Artale *et al.* 2009a)." (p. 245). On the derived operators it states: "We also use the temporal operators $\Diamond_F$ ('some time in the future'), $\Diamond_P$ ('some time in the past'), $\Diamond^{*}$ ('some time'), their duals $\Box_F$, $\Box_P$ and $\Box^{*}$, $\bigcirc_F$ ('next time') and $\bigcirc_P$ ('previous time'), which are all expressible by means of $\mathcal{U}$ and $\mathcal{S}$" (p. 245), and "(Other standard abbreviations we use include $C_1 \sqcup C_2$, $\exists R$ and $\top = \neg\bot$.)" (p. 245). Its introduction calls these operators on roles "the 'undirected' temporal operators 'always' and 'some time'" (p. 244).

## Depends on

None.

## Sources

- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the introduction, p. 244 (the names "always" and "some time"), and the section on $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, p. 245 (syntax, interpretations, the unique name assumption and the derived temporal operators).
