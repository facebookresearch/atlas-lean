# Satisfaction of a subformula occurrence with a signature

Let $M$ be a [Kripke model](../../kripke-semantics/kripke-model.md), let $\rho$ be an environment assigning a set of worlds to each variable index, and let $\varphi$ be a [μ-calculus formula](../../modal-calculus/mu-formula.md) with μ-binders $\mu\psi_1, \dots, \mu\psi_n$, listed as for [signatures](signature.md), and $\sigma = (\alpha_1, \dots, \alpha_n)$ a signature for $\varphi$. Each occurrence $\theta$ of a subformula of $\varphi$ lies inside the bodies $\chi$ of some number $d \ge 0$ of binder occurrences $\mu\chi$ or $\nu\chi$ of $\varphi$, the binders enclosing $\theta$, and the variables $0, \dots, d - 1$ of $\theta$ refer to them, from the innermost outwards. Assign a set of worlds to each binder occurrence of $\varphi$, by recursion on the number of binders enclosing it, and let $\rho^{\sigma}_{\theta}$ be the environment obtained from $\rho$ by [extending](../../modal-calculus/extend-env.md) it successively by the sets assigned to the binders enclosing $\theta$, from the outermost to the innermost:

- the μ-binder $\mu\psi_i$ is assigned its [approximant](approximants.md) $\mu^{\alpha_i}\psi_i$ of index $\alpha_i$ under the environment $\rho^{\sigma}_{\mu\psi_i}$;
- an occurrence $\nu\chi$ of a subformula of $\varphi$ is assigned the set $[\![\nu\chi]\!]_{\rho^{\sigma}_{\nu\chi}}$ of worlds that [satisfy](../../modal-calculus/sat.md) $\nu\chi$ under $\rho^{\sigma}_{\nu\chi}$.

A world $w$ satisfies the occurrence $\theta$ with signature $\sigma$, written $w \models_{\sigma} \theta$, when $w \in [\![\theta]\!]_{\rho^{\sigma}_{\theta}}$.

## Remarks

The source adds to its language constants $U_1, \dots, U_n$ for the least-fixpoint variables $Y_1, \dots, Y_n$ of $\varphi$ and $V_1, \dots, V_m$ for its greatest-fixpoint variables $Z_1, \dots, Z_m$. Given a signature $\sigma$, the constant $U_i$ denotes the $\alpha_i$-th approximant of $\mu Y_i.\psi_i'$ and $V_j$ denotes $\nu Z_j.\psi_j'$, where $\psi'$ is obtained from $\psi$ by substituting the corresponding constants for the free fixpoint variables of the fixpoint formula; a state $s$ satisfies a subformula $\psi$ of $\varphi$ with signature $\sigma$ when $s$ belongs to the denotation of $\psi$ with the corresponding constants substituted for its free fixpoint variables (Bradfield and Stirling, §3.6, p. 11, paraphrased).

The page adds the reading of the source's constants as the sets assigned to the binder occurrences of a formula of the [modal μ-calculus](../../modal-calculus/mu-formula.md) as defined here, whose variables are de Bruijn indices; the variables free in $\varphi$ are interpreted by $\rho$, as the source interprets them by its valuation.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../../modal-calculus/mu-formula.md)
- [Satisfaction in the modal μ-calculus](../../modal-calculus/sat.md)
- [Extending an environment under a binder](../../modal-calculus/extend-env.md)
- [Approximants of the fixpoint formulas of the modal μ-calculus](approximants.md)
- [Signatures for a formula of the modal μ-calculus](signature.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.6, p. 11.
