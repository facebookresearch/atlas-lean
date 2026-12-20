# Translation of past-majority LTL into two-variable majority logic

On words of length $n\ge 1$, let $\mathrm{LTL}_{\mathbf F,\mathrm{PM}}$ have letter atoms, negation, conjunction, and the operators $\mathbf F$ and $\mathrm{PM}$. A letter is true at a position if it labels that position. At position $i$, $\mathbf F\varphi$ tests whether $\varphi$ holds at some position $i\le j<n$, and $\mathrm{PM}\varphi$ tests whether at least half the positions $0\le j<i$ satisfy $\varphi$. In the target logic $\mathrm{FO}^2_{\mathrm{Maj}}[<]$, positions are ordered by their indices, $a(v)$ tests whether the position assigned to $v$ carries the letter $a$, and $\operatorname{Maj} v\,\theta$ holds if at least half the positions make $\theta$ true when assigned to $v$, with any other free variable held fixed. For $v\in\{x,y\}$ let $\bar v$ be the other variable. With $W$ the white marker, define the position translation $t_v$ recursively by

$$
\begin{aligned}
t_v(a)&=a(v),\\
t_v(\neg\varphi)&=\neg t_v(\varphi),\\
t_v(\varphi\land\chi)&=t_v(\varphi)\land t_v(\chi),\\
t_v(\mathbf F\varphi)&=\exists\bar v\,(v\le\bar v\land t_{\bar v}(\varphi)),\\
t_v(\mathrm{PM}\varphi)&=\operatorname{Maj}\bar v\,\bigl((\bar v<v\land t_{\bar v}(\varphi))\lor(v\le\bar v\land W(\bar v))\bigr).
\end{aligned}
$$

Here $a$ ranges over the letters and $v\le\bar v$ abbreviates $v<\bar v\lor v=\bar v$. For a supplied sentence $\Psi$ of the target logic, the guarded sentence translation is $T_\Psi(\varphi)=\Psi\land\exists x\,((\neg\exists y\,(y<x))\land t_x(\varphi))$.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, “Most of” leads to undecidability: Failure of adding frequencies to LTL, FoSSaCS (2021), doi:10.1007/978-3-030-71995-1_5; arXiv:2007.01233v4, Section 6.3, translation preceding Lemma 6.2.
