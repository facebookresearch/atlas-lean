# Signatures for a formula of the modal μ-calculus

Let $\varphi$ be a [μ-calculus formula](../../modal-calculus/mu-formula.md). Its μ-binders are the occurrences in $\varphi$ of subformulas of the form $\mu\psi$. List them as $\mu\psi_1, \dots, \mu\psi_n$ so that $i \le j$ whenever the occurrence $\mu\psi_j$ lies inside the occurrence $\mu\psi_i$. A signature for $\varphi$ is an $n$-tuple $\sigma = (\alpha_1, \dots, \alpha_n)$ of ordinals, one for each μ-binder: the ordinal $\alpha_i$ is meant as the index of the approximant that interprets $\mu\psi_i$, relative to the interpretations of the binders enclosing it. Signatures for $\varphi$ are ordered lexicographically: $(\alpha_1, \dots, \alpha_n) < (\beta_1, \dots, \beta_n)$ when $\alpha_i < \beta_i$ for the least index $i$ with $\alpha_i \neq \beta_i$.

## Remarks

The source takes $\varphi$ in positive normal form. It numbers the least-fixpoint variables $Y_1, \dots, Y_n$ of $\varphi$ so that a fixpoint nested in another gets the larger index: $i \le j$ whenever $\mu Y_j.\psi_j$ lies inside $\mu Y_i.\psi_i$. A signature then chooses an ordinal $\alpha_i$ for each $Y_i$, saying which approximant of the $i$-th least fixpoint to use, with each approximant computed from the approximants chosen for the fixpoints around it; signatures are compared lexicographically (Bradfield and Stirling, §3.6, p. 11, paraphrased). In positive normal form only atomic propositions are negated, no two binders bind the same variable, and no bound variable also occurs free (§3.3, p. 8, paraphrased).

The page adds the reading of the source's least-fixpoint variables, which are distinct in positive normal form, as the μ-binder occurrences of a formula of the [modal μ-calculus](../../modal-calculus/mu-formula.md) as defined here, whose variables are de Bruijn indices and whose only negations are negated atoms.

## Depends on

- [Formulas of the modal μ-calculus](../../modal-calculus/mu-formula.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.6, p. 11, with positive normal form from §3.3, p. 8.
