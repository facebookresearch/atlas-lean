# The monadic translation preserves provability of easy formulas

Let $\varphi$ be an [easy formula](monadic-translation-of-easy-formulas.md) and $\Gamma$ a finite set of easy formulas, all with relation symbols of arity at most two, and let $\overline\varphi$ and $\overline\Gamma$ be their [monadic translations](monadic-translation-of-easy-formulas.md). Then $\varphi$ is derivable from $\Gamma$ in [natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\overline\varphi$ is derivable from $\overline\Gamma$.

## Depends on

- [Easy formulas and their monadic translation](monadic-translation-of-easy-formulas.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

- [The monadic translation reflects derivability of easy formulas](the-monadic-translation-reflects-derivability.md)

## Expansion

A good expansion adds a page for the converse direction, from the derivability of $\varphi$ from $\Gamma$ to that of $\overline\varphi$ from $\overline\Gamma$. The read source calls it obvious (p. 14) and gives no argument.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 4.1, Lemmas 4.6–4.8 (pp. 13–14) of arXiv:1610.02675v3, with Proposition 4.10 for higher fixed arities (p. 14). Lemma 4.8 gives the direction from $\overline\Gamma \vdash \overline\varphi$ to $\Gamma \vdash \varphi$. The source calls the converse direction, from $\Gamma \vdash \varphi$ to $\overline\Gamma \vdash \overline\varphi$, obvious (p. 14).
