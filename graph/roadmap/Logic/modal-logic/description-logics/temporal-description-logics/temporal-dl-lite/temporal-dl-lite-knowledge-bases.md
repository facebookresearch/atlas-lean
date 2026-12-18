# Knowledge bases of temporal DL-Lite and their satisfiability

Let $\mathcal{L}$ be the language [$T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md) or the language [$T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporalised-roles-with-next-time.md), with their object names, role names, basic concepts, concepts and interpretations. A *TBox* $\mathcal{T}$ in $\mathcal{L}$ is a finite set of *concept inclusions* $C_1 \sqsubseteq C_2$ between $\mathcal{L}$-concepts $C_1$ and $C_2$. An *ABox* $\mathcal{A}$ is a set of assertions $\bigcirc^n B(a)$ and $\bigcirc^n S(a, b)$, where $B$ is a basic concept of $\mathcal{L}$, $S$ a local or rigid role name, $a, b$ object names and $n \in \mathbb{Z}$, with $\bigcirc^n$ a sequence of $n$ operators $\bigcirc_F$ if $n \geq 0$ and of $|n|$ operators $\bigcirc_P$ if $n < 0$. The *knowledge base* (KB) $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ in $\mathcal{L}$ consists of a TBox $\mathcal{T}$ and an ABox $\mathcal{A}$. An interpretation $\mathcal{I}$ satisfies

- $C_1 \sqsubseteq C_2$ if $C_1^{\mathcal{I}(n)} \subseteq C_2^{\mathcal{I}(n)}$ for all $n \in \mathbb{Z}$;
- $\bigcirc^n B(a)$ if $a^{\mathcal{I}} \in B^{\mathcal{I}(n)}$; and
- $\bigcirc^n S(a, b)$ if $(a^{\mathcal{I}}, b^{\mathcal{I}}) \in S^{\mathcal{I}(n)}$.

It is a *model* of $\mathcal{K}$ if it satisfies every concept inclusion of $\mathcal{T}$ and every assertion of $\mathcal{A}$, and $\mathcal{K}$ is *satisfiable* if it has a model. The page assumes that every ABox is finite.

## Remarks

In the source (p. 245), a *TBox* $\mathcal{T}$ in a language $\mathcal{L}$ is a finite set of *concept inclusions* (CIs) $C_1 \sqsubseteq C_2$ between $\mathcal{L}$-concepts, and an *ABox* $\mathcal{A}$ is made of assertions $\bigcirc^n B(a)$ and $\bigcirc^n S(a, b)$, with $B$ a basic concept, $S$ a local or rigid role name, $a, b$ object names, and $\bigcirc^n$ ($n \in \mathbb{Z}$) standing for $n$ copies of $\bigcirc_F$ when $n \geq 0$ and $|n|$ copies of $\bigcirc_P$ when $n < 0$; the pair $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ is the *knowledge base* (KB) in $\mathcal{L}$. The source does not say that an ABox is finite; the page adds it. An interpretation $\mathcal{I}$ is a *model* of $\mathcal{K}$, written $\mathcal{I} \models \mathcal{K}$, when $\mathcal{I} \models \alpha$ for each $\alpha$ in $\mathcal{K}$, and $\mathcal{K}$ is *satisfiable* when it has a model (p. 245). The source adds that concept inclusions are read globally (p. 245).

## Depends on

- [The temporal description logic $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md)
- [The temporal description logic $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with temporalised roles](temporalised-roles-with-next-time.md)

## Sources

- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the section on $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, p. 245 (TBoxes, ABoxes, knowledge bases, the truth relation, models and satisfiability).
