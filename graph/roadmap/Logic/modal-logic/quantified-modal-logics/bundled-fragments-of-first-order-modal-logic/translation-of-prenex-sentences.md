# Translation of prenex sentences over one binary relation into the ∀□ bundled fragment

Let $R$ be a binary relation symbol, and let $\alpha = Q_1 x_1\, Q_2 x_2 \cdots Q_n x_n\, \beta$ be a prenex sentence of first-order logic without equality, constants and function symbols whose only relation symbol is $R$, that is, a sentence of the [prefix-vocabulary class](../../../first-order-logic/undecidable-prefix-classes/prefix-vocabulary-classes.md) $[\mathrm{all}, (0, 1), (0)]$ written with $R$: each $Q_i$ is $\exists$ or $\forall$, and the quantifier-free formula $\beta$ is built from atomic formulas $R(x, y)$, with $x$ and $y$ variables, by $\neg$ and $\wedge$, the other connectives being abbreviations. Let $P$ and $Q$ be distinct unary predicate symbols of [B-FOML](bundled-fragment-formulas.md), and fix distinct variables $z$, $z_1$ and $z_2$ that do not occur in $\alpha$. The page assumes that $\top$ is the formula $\neg(P(z) \wedge \neg P(z))$.

The translation $\mathit{Tr}$ of quantifier-free formulas is given by

$$
\mathit{Tr}(R(x, y)) = \exists z \Diamond \big(P(x) \wedge Q(y)\big), \qquad \mathit{Tr}(\neg\beta) = \neg\, \mathit{Tr}(\beta), \qquad \mathit{Tr}(\beta_1 \wedge \beta_2) = \mathit{Tr}(\beta_1) \wedge \mathit{Tr}(\beta_2).
$$

Let $Q_i x_i \Delta_i$ be $\exists x_i \Diamond$ if $Q_i = \exists$ and $\forall x_i \Box$ if $Q_i = \forall$, and let $(\forall z \Box)^j$ and $(\exists z \Diamond)^j$ denote $j$ successive copies of the bundle. Then

$$
\psi_\alpha = Q_1 x_1 \Delta_1\, Q_2 x_2 \Delta_2 \cdots Q_n x_n \Delta_n\, \big(\mathit{Tr}(\beta)\big),
$$

for every $m \geq 0$

$$
\lambda_m = \bigwedge_{j=0}^{m} (\forall z \Box)^j (\exists z \Diamond \top),
$$

and

$$
\gamma_n = \forall z_1 \Box\, \forall z_2 \Box \Big( (\exists z \Diamond)^n \big(\exists z \Diamond (P(z_1) \wedge Q(z_2))\big) \to (\forall z \Box)^n \big(\exists z \Diamond (P(z_1) \wedge Q(z_2))\big) \Big).
$$

The *translation* of $\alpha$ is the formula of the [∀□ bundled fragment](universal-box-bundled-fragment.md)

$$
\varphi_\alpha = (\forall z \Box)^2 (\psi_\alpha) \wedge \lambda_{n+2} \wedge \gamma_n .
$$

## Remarks

The source writes: "Consider FO($R$), the first order logic with only variables as terms and no equality, and the single binary predicate $R$. [...] To translate FO($R$) sentences to $\mathsf{B}^{\forall\Box}$-FOML formulas, we use two unary predicate symbols $P, Q$ in the latter." and "For any *quantifier-free* FO($R$) formula $\beta$, we define the translation of $\beta$ to $\mathsf{B}^{\forall\Box}$-FOML formula $\varphi_\beta$ inductively as follows. $Tr(R(x, y)) := \exists z\Diamond\big(P(x) \wedge Q(y)\big)$, where $z$ is distinct from $x$ and $y$. $Tr(\neg\beta) := \neg Tr(\beta)$ and $Tr(\beta_1 \wedge \beta_2) := Tr(\beta_1) \wedge Tr(\beta_2)$." (p. 43:6). For an FO($R$) sentence "presented in prenex form: $Q_1x_1\, Q_2x_2 \cdots Q_nx_n(\beta)$ where $\beta$ is quantifier-free" it defines "$\psi_\alpha := Q_1x_1\Delta_1\, Q_2x_2\Delta_2 \cdots Q_nx_n\Delta_n\, (Tr(\beta))$ where $Q_ix_i\Delta_i := \exists x_i\Diamond$ if $Q_i = \exists$ and $Q_ix_i\Delta_i := \forall x_i\Box$ if $Q_i = \forall$", "$\lambda_n := \bigwedge_{j=0}^{n} (\forall z\Box)^j(\exists z\Diamond\top)$" and "$\gamma_n := \forall z_1\Box\, \forall z_2\Box\, \big((\exists z\Diamond)^n\, (\exists z\Diamond\, (P(z_1)\wedge Q(z_2))) \to (\forall z\Box)^n(\exists z\Diamond(P(z_1)\wedge Q(z_2)))\big)$ where $z_1, z_2$ and $z$ do not appear in $\alpha$", and states: "Definition 4. Given a FO($R$) sentence $\alpha := Q_1x_1Q_2x_2 \cdots Q_nx_n\beta$ in prenex normal form, the translated $\mathsf{B}^{\forall\Box}$-FOML formula $\varphi_\alpha$ is given by: $\varphi_\alpha := (\forall z\Box)^2(\psi_\alpha) \wedge \lambda_{n+2} \wedge \gamma_n$ where $z$ does not occur in $\alpha$." (p. 43:6). The source defines $\top$ "in the standard way" (p. 43:4). The page takes the variable of $\mathit{Tr}$ to be the $z$ of Definition 4, which is distinct from every variable of $\alpha$, reads $P$ and $Q$ and the variables $z$, $z_1$ and $z_2$ as distinct, reads the connectives of $\beta$ other than $\neg$ and $\wedge$ as abbreviations, and adds the assumption on $\top$.

## Depends on

- [Prefix-vocabulary classes](../../../first-order-logic/undecidable-prefix-classes/prefix-vocabulary-classes.md)
- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [The ∀□ bundled fragment of first-order modal logic](universal-box-bundled-fragment.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 2, p. 43:4 ($\top$), and Section 3, p. 43:6 ($\mathrm{FO}(R)$, $\mathit{Tr}$, $\psi_\alpha$, $\lambda_n$, $\gamma_n$ and Definition 4).
