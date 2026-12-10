# Ball–Rivoal's dimension bound for odd zeta values

For every real $\varepsilon$ with $0<\varepsilon<1$, there is an integer $S\ge3$ such that for every odd integer $s\ge S$,

$$
\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}
\{1,\zeta(3),\zeta(5),\ldots,\zeta(s)\}
\ge \frac{1-\varepsilon}{1+\log 2}\log s.
$$

Here the span is a subspace of $\mathbb R$, and $\log$ denotes the natural logarithm. The threshold $S$ may depend on $\varepsilon$. The constant $1$ is included in the spanning set.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)
- [Linearly independent families](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](zeta-series-at-integers.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Partial-fraction linear form in odd zeta values for the Ball–Rivoal series](hypergeometric-linear-forms/ball-rivoal-odd-zeta-linear-form.md)
- [Denominator and coefficient bounds for Ball–Rivoal linear forms](hypergeometric-linear-forms/ball-rivoal-denominator-and-coefficient-bounds.md)
- [Asymptotic decay of the Ball–Rivoal hypergeometric series](hypergeometric-linear-forms/ball-rivoal-saddle-point-asymptotics.md)
- [Nesterenko's linear-independence criterion](../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/nesterenko-linear-independence-criterion.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Expansion

The linear-independence criterion and the arithmetic and analytic estimates below are the prerequisites to separate in an expansion.

Separate Nesterenko's linear-independence criterion, the well-poised hypergeometric construction of rational linear forms in $1$ and the odd zeta values, the common-denominator bounds making the coefficients integral, and the exponential estimates for the forms and their coefficients. Preserve the strength of the smallness hypothesis required by the criterion. Optimize the auxiliary parameters to obtain the displayed constant. This is a dimension estimate, not merely a count of irrational values.

## Sources

- K. Ball and T. Rivoal, *Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*, *Inventiones Mathematicae* 146 (2001), pp. 193–207 (original theorem).
- S. Fischler, J. Sprang and W. Zudilin, [*Many odd zeta values are irrational*](https://www.cambridge.org/core/journals/compositio-mathematica/article/many-odd-zeta-values-are-irrational/3F6B80B30009E47D75716A96E618779D), *Compositio Mathematica* 155 (2019), Theorem 1 (Ball–Rivoal) and the discussion of formula (0.1), which specify this normalization and proof route.
