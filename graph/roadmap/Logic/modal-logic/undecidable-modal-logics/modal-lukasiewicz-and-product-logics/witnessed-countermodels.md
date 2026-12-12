# Countermodels to global standard Łukasiewicz modal consequence can be taken witnessed

Let $K\mathrm{Ł}$ be the class of safe $[0,1]_{\mathrm{Ł}}$-Kripke models over the standard MV-algebra $[0,1]_{\mathrm{Ł}}$. For a model $\mathfrak{M} = \langle W, R, e \rangle$ in $K\mathrm{Ł}$ write $r(v, w) := 1$ if $Rvw$ and $r(v, w) := 0$ otherwise, and call $\mathfrak{M}$ *witnessed* if for every many-valued modal formula $\chi$ and every world $u \in W$ there are worlds $w, w' \in W$ with $e(u, \square\chi) = r(u, w) \to_{\mathrm{Ł}} e(w, \chi)$ and $e(u, \lozenge\chi) = r(u, w') \cdot_{\mathrm{Ł}} e(w', \chi)$. Let $\Gamma \cup \{\varphi\}$ be a finite set of many-valued modal formulas such that $\Gamma \nvdash_{K\mathrm{Ł}} \varphi$. Then there are a witnessed model $\mathfrak{M} = \langle W, R, e \rangle$ in $K\mathrm{Ł}$ and a world $v \in W$ such that $\mathfrak{M} \models \Gamma$ and $e(v, \varphi) < 1$.

## Remarks

The source's version. The source defines witnessed Kripke models as "those for which, for every modal formula $\triangledown\varphi$ (with $\triangledown \in \{\square, \lozenge\}$) and every world $v$ there is some world $w$ such that $Rvw$ and $e(v, \triangledown\varphi) = (w, \varphi)$." (p. 1595), and states: "Lemma 4.6. If $\Gamma \nvdash_{K\mathrm{Ł}} \varphi$ there is a witnessed standard Łukasiewicz Kripke model $\mathfrak{M}$ and $v \in W$ such that $\Gamma \nvdash_{\langle \mathfrak{M}, v \rangle} \varphi$." (p. 1595). This version does not hold as printed (see the Expansion).

## Expansion

The source's version does not hold as printed. Take $\Gamma = \{\square\overline{0}\}$ and $\varphi = \overline{0}$. A model with one world and no successor satisfies $\Gamma$ globally, since $e(v, \square\overline{0}) = 1$ is an empty infimum, and gives $\varphi$ the value $0$, so $\Gamma \nvdash_{K\mathrm{Ł}} \varphi$. A model witnessed in the source's sense gives every world $v$ a successor $w$ with $e(v, \square\overline{0}) = e(w, \overline{0}) = 0$, so no such model satisfies $\Gamma$.

## Depends on

- [The standard MV-algebra](standard-mv-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4.1, the definition of witnessed Kripke models, Lemma 4.6 and its proof (p. 1595). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
