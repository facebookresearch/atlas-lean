# Subject reduction for the basic bunched lambda-calculus

In the basic bunched $\lambda$-calculus $\alpha\lambda$, $\beta$- and $\eta$-reduction preserve typing.

For every typing bunch $\Gamma$, type $A$ and terms $M, N$ of the [basic bunched $\lambda$-calculus $\alpha\lambda$](bunched-lambda-calculus-alpha-lambda.md), if $\Gamma \vdash M : A$ is derivable and $M \triangleright N$ by a one-step $\beta$- or $\eta$-reduction, then $\Gamma \vdash N : A$ is derivable.

## Depends on

- [The basic bunched lambda-calculus](bunched-lambda-calculus-alpha-lambda.md)

## Proof depends on

None.

## Sources

- P. W. O'Hearn, "On bunched typing", *Journal of Functional Programming* 13(4) (2003), 747-796, <https://doi.org/10.1017/S0956796802004495>; author copy read from the author's publication page, <http://www.cs.ucl.ac.uk/staff/p.ohearn/papers/BunchedTyping.pdf> (45 pp.; numbering of the author copy): Section 4.1, Lemma 2 (Reversibility), Lemma 3 (Substitution Lemma) and Proposition 4 (Subject Reduction), pp. 14-16.
