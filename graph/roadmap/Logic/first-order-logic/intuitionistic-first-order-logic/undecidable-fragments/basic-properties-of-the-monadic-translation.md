# Basic properties of the monadic translation

Let the relation symbols have arity at most two, and let $\psi \mapsto \overline\psi$ be the [monadic translation](monadic-translation-of-easy-formulas.md). For all formulas $\varphi$ and $\psi$ and all object variables $x$ and $y$:

1. $\overline\psi$ and $\psi$ have the same free variables;
2. the translation commutes with substitution of variables: $\overline{\psi[x := y]} = \overline\psi[x := y]$;
3. the translation is injective: $\overline\varphi = \overline\psi$ implies $\varphi = \psi$;
4. if $\psi$ is [easy](monadic-translation-of-easy-formulas.md), then $\overline\psi$ is easy.

## Depends on

- [Easy formulas and their monadic translation](monadic-translation-of-easy-formulas.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of this lemma needs. The read source states it as its Lemma 4.6 and proves it only by the words "routine induction".

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Lemma 4.6 in Section 4.1 (p. 13 of arXiv:1610.02675v3).
