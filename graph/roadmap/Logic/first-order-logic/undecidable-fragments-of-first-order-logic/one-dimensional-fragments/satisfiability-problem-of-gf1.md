# The satisfiability problem of the general one-dimensional fragment

Let $\mathcal T = \bigcup_{k \geq 1} \tau_k$ be the relational vocabulary in which $\tau_k = \{R^k_0, R^k_1, R^k_2, \dots\}$ is a countably infinite set of $k$-ary relation symbols, with no equality symbol, and let $x_1, x_2, x_3, \dots$ be the variables. A sentence of the [general one-dimensional fragment](general-one-dimensional-fragment.md) $\mathrm{GF}_1$ over $\mathcal T$ is a formula of $\mathrm{GF}_1$ over the vocabulary $\mathcal T$ with no free variable; it uses finitely many relation symbols. It is *satisfiable* if it is true in some structure, with a nonempty domain, that interprets the relation symbols occurring in it. The *satisfiability problem of $\mathrm{GF}_1$* is the set $\mathrm{Sat}(\mathrm{GF}_1) \subseteq \mathbb N$ of the codes of the satisfiable sentences of $\mathrm{GF}_1$ over $\mathcal T$; a number that codes no sentence of $\mathrm{GF}_1$ is not in it.

The page assumes the names $R^k_j$ of the relation symbols and $x_i$ of the variables, that structures have nonempty domains, and that the sentences of $\mathrm{GF}_1$ over $\mathcal T$ are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence of $\mathrm{GF}_1$ and, if it does, the sentence.

## Remarks

The source fixes its vocabulary and variables with "Let $\mathcal T$ denote a complete relational vocabulary, i.e., $\mathcal T := \bigcup_{k \in \mathbb Z_+} \tau_k$, where $\tau_k$ denotes a countably infinite set of $k$-ary relation symbols. Each vocabulary $\tau$ we consider below is assumed to be a subset of $\mathcal T$." (Section 2, pp. 276–277) and "Let VAR denote the countably infinite set $\{ x_i \mid i \in \mathbb Z_+ \}$ of *variable symbols*." (p. 277). Of the uniform fragment it says "Notice that there is no equality symbol in the language." (Section 3, p. 278), and "The *general one-dimensional fragment* $\mathrm{GF}_1$ of first-order logic is defined in the same way as $\mathrm{UF}_1$, except that the uniformity condition is relaxed." (Section 5, p. 287). It speaks of "the satisfiability problem of $\mathrm{GF}_1$" (Appendix C, pp. 290–291) and fixes no coding of formulas; the page adds the names of the symbols and variables, the coding, and that domains are nonempty.

## Depends on

- [General one-dimensional fragment of first-order logic](general-one-dimensional-fragment.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Section 2, pp. 276–277 (the vocabulary $\mathcal T$ and the variables), Section 3, p. 278 (no equality), Section 5, p. 287 (the definition of $\mathrm{GF}_1$), and Appendix C, pp. 290–291 (its satisfiability problem).
