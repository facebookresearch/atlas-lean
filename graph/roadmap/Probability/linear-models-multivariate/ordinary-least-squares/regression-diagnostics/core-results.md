# Regression diagnostics: core results

Checking a fitted linear model: observations with high leverage or large residuals, their influence on the coefficients, near-dependence among predictors, and tests for violated assumptions.

Mathematics Subject Classification (MSC2020): 62J20.

## Depends on

- [Leave-one-out least squares: leverage and deleted residual](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/leave-one-out-leverage-residual.md)
- [Leverage score](../../../../ComputerScience/algebraic-and-numerical-algorithms/matrix-multiplication-algorithms/leverage-scores/leverage.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Internally and externally studentised residuals and their exact laws
2. Cook's distance by leverage and studentised residual
3. Mean-shift outlier model: testing one shift is the same as testing the deleted residual
4. Variance inflation factor of a coefficient as $1/(1-R_j^2)$
5. Condition indices of a design matrix and the decomposition of coefficient variances
6. Durbin–Watson statistic and its bounds free of the regressors
7. Breusch–Pagan test for unequal error variances
8. Added-variable plot: its slope is the coefficient in the full regression

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Frisch–Waugh–Lovell theorem](../../frisch-waugh-lovell-theorem/README.md)
- [Chi-square law of Gaussian projection residuals](../../chi-square-law-of-gaussian-projection-residuals/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 62J20, for the scope of the subject.
