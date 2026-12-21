# A two-variable majority sentence defines shadowy words

Interpret a nonempty finite word as an ordered structure on its positions, with $a(i)$ true exactly when $a\in w_i$. In $\mathrm{FO}^2_{\mathrm{Maj}}[<]$, the only variable symbols are $x,y$; in addition to ordinary first-order quantifiers one may use $\operatorname{Maj} v\,\theta$, which holds when at least half the positions assigned to $v$ make $\theta$ true, keeping any other free variable fixed. Write $H_v(\theta)$ for $(\operatorname{Maj} v\,\theta)\land(\operatorname{Maj} v\,\neg\theta)$. Define

$$
\begin{aligned}
A(x)&=H_y\bigl((y<x\land W(y))\lor(x<y\land S(y))\bigr),\\
B(x)&=H_y\bigl(((y<x\lor y=x)\land S(y))\lor(x<y\land W(y))\bigr).
\end{aligned}
$$

Then the following sentence $\Psi$ holds exactly on the shadowy words for the markers $W,S$:

$$
\begin{aligned}
\Psi={}&\forall x\,(W(x)\leftrightarrow\neg S(x))\land\exists x\,(W(x)\land\neg\exists y\,(y<x))\\
&\land H_x(W(x))\land H_x(S(x))\\
&\land\forall x\,\bigl((W(x)\to A(x))\land(S(x)\to B(x))\bigr).
\end{aligned}
$$

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, “Most of” leads to undecidability: Failure of adding frequencies to LTL, FoSSaCS (2021), doi:10.1007/978-3-030-71995-1_5; arXiv:2007.01233v4, Sections 6 and 6.2, Lemma 6.1.
