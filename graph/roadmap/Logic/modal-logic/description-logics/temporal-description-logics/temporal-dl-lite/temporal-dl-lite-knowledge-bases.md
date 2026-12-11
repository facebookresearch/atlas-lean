# Knowledge bases of temporal DL-Lite and their satisfiability

Let $\mathcal{L}$ be the language [$T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md) or the language [$T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporalised-roles-with-next-time.md), with their object names, role names, basic concepts, concepts and interpretations. A *TBox* $\mathcal{T}$ in $\mathcal{L}$ is a finite set of *concept inclusions* $C_1 \sqsubseteq C_2$ between $\mathcal{L}$-concepts $C_1$ and $C_2$. An *ABox* $\mathcal{A}$ is a set of assertions $\bigcirc^n B(a)$ and $\bigcirc^n S(a, b)$, where $B$ is a basic concept of $\mathcal{L}$, $S$ a local or rigid role name, $a, b$ object names and $n \in \mathbb{Z}$, with $\bigcirc^n$ a sequence of $n$ operators $\bigcirc_F$ if $n \geq 0$ and of $|n|$ operators $\bigcirc_P$ if $n < 0$. The *knowledge base* (KB) $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ in $\mathcal{L}$ consists of a TBox $\mathcal{T}$ and an ABox $\mathcal{A}$. An interpretation $\mathcal{I}$ satisfies

- $C_1 \sqsubseteq C_2$ if $C_1^{\mathcal{I}(n)} \subseteq C_2^{\mathcal{I}(n)}$ for all $n \in \mathbb{Z}$;
- $\bigcirc^n B(a)$ if $a^{\mathcal{I}} \in B^{\mathcal{I}(n)}$; and
- $\bigcirc^n S(a, b)$ if $(a^{\mathcal{I}}, b^{\mathcal{I}}) \in S^{\mathcal{I}(n)}$.

It is a *model* of $\mathcal{K}$ if it satisfies every concept inclusion of $\mathcal{T}$ and every assertion of $\mathcal{A}$, and $\mathcal{K}$ is *satisfiable* if it has a model. The page assumes that every ABox is finite.

## Remarks

The source states: "A *TBox*, $\mathcal{T}$, in any of our languages $\mathcal{L}$ is a finite set of *concept inclusions* (CIs) of the form $C_1 \sqsubseteq C_2$, where the $C_i$ are $\mathcal{L}$-concepts. An *ABox*, $\mathcal{A}$, consists of assertions of the form $\bigcirc^n B(a)$ and $\bigcirc^n S(a, b)$, where $B$ is a basic concept, $S$ a (local or rigid) role name, $a, b$ object names and $\bigcirc^n$, for $n \in \mathbb{Z}$, is a sequence of $n$ operators $\bigcirc_F$ if $n \geq 0$ and $|n|$ operators $\bigcirc_P$ if $n < 0$. Taken together, the TBox $\mathcal{T}$ and ABox $\mathcal{A}$ form the *knowledge base* (KB) $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ in $\mathcal{L}$." (p. 245). The source does not say that an ABox is finite; the page adds it. The source also states: "We call $\mathcal{I}$ a *model* of a KB $\mathcal{K}$ and write $\mathcal{I} \models \mathcal{K}$ if $\mathcal{I} \models \alpha$ for all $\alpha$ in $\mathcal{K}$. If $\mathcal{K}$ has a model then it is said to be *satisfiable*." (p. 245). On concept inclusions it adds: "(that is, we interpret concept inclusions globally)" (p. 245).

## Depends on

- [The temporal description logic $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md)
- [The temporal description logic $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with temporalised roles](temporalised-roles-with-next-time.md)

## Sources

- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the section on $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, p. 245 (TBoxes, ABoxes, knowledge bases, the truth relation, models and satisfiability).
