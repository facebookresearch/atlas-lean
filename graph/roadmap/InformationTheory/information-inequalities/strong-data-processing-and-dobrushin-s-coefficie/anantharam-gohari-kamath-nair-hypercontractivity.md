# Anantharam–Gohari–Kamath–Nair hypercontractivity and strong data processing

The strong data-processing constant for mutual information through a channel equals the one for relative entropy, tensorizes over i.i.d. pairs, and lies between the squared maximal correlation and one.

**Theorem (Anantharam–Gohari–Kamath–Nair, 2014).** Let $(X, Y)$ have law $P_{XY} = P_X P_{Y \mid X}$ on finite alphabets with $P_X$ of full support, $X$ not independent of $Y$. Define

$$
s^*(X; Y) = \sup_{U - X - Y,\ I(U; X) > 0} \frac{I(U; Y)}{I(U; X)}, \qquad s^*_D(X; Y) = \sup_{Q_X \ne P_X} \frac{D(Q_Y \,\|\, P_Y)}{D(Q_X \,\|\, P_X)},
$$

where $Q_Y = \sum_x Q_X(x) P_{Y \mid X}(\cdot \mid x)$ is the output law when the input has law $Q_X$. Then $s^*(X; Y) = s^*_D(X; Y)$; for i.i.d. pairs $s^*(X^n; Y^n) = s^*(X; Y)$; and $\rho_m(X; Y)^2 \le s^*(X; Y) \le 1$, where $\rho_m$ is the maximal correlation. Moreover $s^*(X; Y)$ is the edge of the hypercontractivity ribbon of $(X, Y)$, as characterized by Ahlswede and Gács.

## Expansion

One inequality, $s^* \le s^*_D$, writes $I(U; Y)$ and $I(U; X)$ as averages over $u$ of divergences between conditional and marginal laws. The reverse takes $U$ binary with a tiny probability of a tilted law $Q_X$, so that the mutual-information ratio approaches the divergence ratio. Tensorization uses a chain-rule argument for $U - X^n - Y^n$, and the bound by maximal correlation follows from local (second-order) expansion of the divergence ratio near $P_X$.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong data-processing inequalities for relative entropy and mutual information.
- Maximal correlation and its tensorization.
- Hypercontractivity ribbons and the Ahlswede–Gács characterization.

## Depends on

- [Strong data-processing inequality for KL divergence](kl-div-comp-le-dobrushin-coeff-mul.md)
- [Data-processing inequality](../data-processing-inequality/measure-mutual-information-comp-le.md)

## Proof depends on

- [Strong data-processing inequality for KL divergence](kl-div-comp-le-dobrushin-coeff-mul.md)
- [Data-processing inequality](../data-processing-inequality/measure-mutual-information-comp-le.md)
- [Bonami–Beckner hypercontractive inequality](../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/bonami-beckner-hypercontractivity-on-the-uniform/vtp-hypercontractivity.md)
- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Chain rule for mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- V. Anantharam, A. Gohari, S. Kamath and C. Nair, "On hypercontractivity and a data processing inequality", *Proceedings of the IEEE International Symposium on Information Theory* (2014), 3022–3026, [doi:10.1109/ISIT.2014.6875389](https://doi.org/10.1109/ISIT.2014.6875389) (main theorems).
