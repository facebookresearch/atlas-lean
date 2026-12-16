# The temporal description logic $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with temporalised roles

The language $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ has the object names, concept names, local role names $P_i$ and rigid role names $G_i$ of [$T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md), and its roles $R$, basic concepts $B$ and concepts $C$ are given by

$$
S ::= P_i \mid G_i, \qquad R ::= S \mid S^- \mid \Diamond^{*} R \mid \Box^{*} R, \qquad B ::= \bot \mid A_i \mid {\geq}\, q\, R, \qquad C ::= B \mid \neg C \mid C_1 \sqcap C_2 \mid \bigcirc_F C,
$$

where $q \geq 1$ is a natural number: $\bigcirc_F$ is the only temporal operator on concepts, and roles may be *temporalised* by $\Diamond^{*}$ (some time) and $\Box^{*}$ (always). In an [interpretation](temporal-dl-lite-language.md) $\mathcal{I}$ of $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, roles and concepts are interpreted at each $n \in \mathbb{Z}$ as in $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, with $(\bigcirc_F C)^{\mathcal{I}(n)} = C^{\mathcal{I}(n + 1)}$ and

$$
(\Diamond^{*} R)^{\mathcal{I}(n)} = \bigcup_{k \in \mathbb{Z}} R^{\mathcal{I}(k)}, \qquad (\Box^{*} R)^{\mathcal{I}(n)} = \bigcap_{k \in \mathbb{Z}} R^{\mathcal{I}(k)}.
$$

## Remarks

The source states: "Denote by $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ the fragment of $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with $\bigcirc_F$ as the only temporal operator over concepts and with roles $R$ of the form $R ::= S \mid S^- \mid \Diamond^{*} R \mid \Box^{*} R$. The extensions of $\Diamond^{*} R$ and $\Box^{*} R$ in an interpretation $\mathcal{I}$ are defined as follows: $(\Diamond^{*} R)^{\mathcal{I}(n)} = \bigcup_{k \in \mathbb{Z}} R^{\mathcal{I}(k)}$ and $(\Box^{*} R)^{\mathcal{I}(n)} = \bigcap_{k \in \mathbb{Z}} R^{\mathcal{I}(k)}$." (p. 247). Among the abbreviations of its basic language it lists "$\bigcirc_F C = \bot \,\mathcal{U}\, C$" (p. 245).

## Depends on

- [The temporal description logic $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md)

## Sources

- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the section on $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, p. 245 ($\bigcirc_F$), and the section "Logics with Temporalised Roles", p. 247 (the language and the semantics of temporalised roles).
