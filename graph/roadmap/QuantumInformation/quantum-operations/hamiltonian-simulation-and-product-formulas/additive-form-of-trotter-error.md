# Additive form of Trotter error

Every product formula $\mathscr{S}(t)$ for $e^{tH}$ has additive error $\mathscr{S}(t) - e^{tH} = \int_0^t e^{(t-\tau)H}\mathscr{S}(\tau)\mathscr{T}(\tau)\,d\tau$ with an explicit error operator $\mathscr{T}(\tau)$ built from conjugations of matrix exponentials.

Let $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ be an operator with $\Gamma$ summands, and let $\mathscr{S}(t) = \prod_{\upsilon=1}^{\Upsilon}\prod_{\gamma=1}^{\Gamma} e^{t a_{(\upsilon,\gamma)} H_{\pi_\upsilon(\gamma)}}$ be a product formula for $e^{tH}$ ($t \in \mathbb{R}$), with the source's convention $\prod_{j=1}^{n} A_j = A_n \cdots A_1$, so that the factors act in lexicographic order of $(\upsilon, \gamma)$; the source writes the evolution as $e^{tH}$ with $H$ anti-Hermitian for quantum dynamics.

**Theorem.** (Childs–Su–Tran–Wiebe–Zhu 2021, Theorem 3(1)) The Trotter error can be expressed in the additive form $\mathscr{S}(t) = e^{tH} + \int_0^t e^{(t-\tau)H}\mathscr{S}(\tau)\mathscr{T}(\tau)\,d\tau$, where

$$
\mathscr{T}(\tau) = \sum_{(\upsilon,\gamma)} \prod^{\longrightarrow}_{(\upsilon',\gamma') \prec (\upsilon,\gamma)} e^{-\tau a_{(\upsilon',\gamma')} H_{\pi_{\upsilon'}(\gamma')}} \bigl(a_{(\upsilon,\gamma)} H_{\pi_\upsilon(\gamma)}\bigr) \prod^{\longleftarrow}_{(\upsilon',\gamma') \prec (\upsilon,\gamma)} e^{\tau a_{(\upsilon',\gamma')} H_{\pi_{\upsilon'}(\gamma')}} - \prod^{\longrightarrow}_{(\upsilon',\gamma')} e^{-\tau a_{(\upsilon',\gamma')} H_{\pi_{\upsilon'}(\gamma')}}\, H \prod^{\longleftarrow}_{(\upsilon',\gamma')} e^{\tau a_{(\upsilon',\gamma')} H_{\pi_{\upsilon'}(\gamma')}}.
$$

## Proof sketch

Write $\frac{d}{dt}\mathscr{S}(t) = H\mathscr{S}(t) + \mathscr{S}(t)\mathscr{T}(t)$ by differentiating each factor and moving it to the right end, and apply the variation-of-parameters formula.

## Depends on

- [Variation-of-parameters representation for product-formula error](bch-integral-representation-and-trotter-error-variation-of-parameters.md)

## Proof depends on

- [Variation-of-parameters representation for product-formula error](bch-integral-representation-and-trotter-error-variation-of-parameters.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Section III.B, Theorem 3(1). <https://doi.org/10.1103/PhysRevX.11.011020>
