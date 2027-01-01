# The union mass behind the signed witness sum

Fix a natural cutoff $H$, a real phase $s\in[0,1)$ and a totient value $v$. Let
$W=W_{H,s}(v)$ be the set of admissible tail data in the
[arithmetic approximants](finite-coefficients.md). With $\rho,\gamma,\alpha$ and
$D_h(\eta)$ as there, write the weight of a finite nonempty subset $T\subseteq W$ as

$$
K(T)=\exp\!\left(-\frac{\gamma}{\alpha}
  \sum_{j\ge0}\rho^{H+j}\max_{\eta\in T}D_{H+j}(\eta)\right).
$$

There exist a single measure space with measure $\mu$ and measurable events $E_\eta$
indexed by $\eta\in W$ such that for every such $T$,

$$
\mu\!\left(\bigcap_{\eta\in T} E_\eta\right)=K(T),
$$

and the signed inner sum of the coefficient satisfies

$$
\sum_{\substack{\varnothing\ne T\subseteq W\\T\text{ finite}}}
  (-1)^{|T|-1}K(T)
=\mu\!\left(\bigcup_{\eta\in W} E_\eta\right).
$$

The subset sum uses the finite-support convention of the approximants. The displayed
masses are finite and written as real numbers. When $W=\varnothing$ the union is empty
and the sum is zero.

## Depends on

- [Arithmetic approximants for the totient-counting coefficient](finite-coefficients.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [The renewal root of the totient coefficients](renewal-root-of-the-totient-coefficients.md)
- [Finite support of the tail witnesses](witness-support.md)

## Expansion

Check convergence of the weighted maxima. For finitely many coordinates, realize the
intersection weights as volumes of boxes. Pass to the limit in the mass of each exact
membership pattern before applying inclusion–exclusion to the union.

## Sources

- ATLAS, [Arithmetic approximants for the totient-counting coefficient](finite-coefficients.md), for the tail data and the signed sum. The simultaneous realization and union formula are derived here.
