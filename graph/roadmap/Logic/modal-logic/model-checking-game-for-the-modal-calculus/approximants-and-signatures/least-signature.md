# The least signature of a world at a subformula occurrence

Let $M$ be a [Kripke model](../../kripke-semantics/kripke-model.md), $\rho$ an environment assigning a set of worlds to each variable index, $\varphi$ a [μ-calculus formula](../../modal-calculus/mu-formula.md), $\theta$ an occurrence of a subformula of $\varphi$, and $w$ a world of $M$ that [satisfies $\theta$ with some signature](satisfaction-with-a-signature.md) $\tau$ for $\varphi$, $w \models_{\tau} \theta$. The least signature of $w$ at $\theta$ is the least [signature](signature.md) $\sigma$ for $\varphi$, in the lexicographic order, such that $w \models_{\sigma} \theta$.

## Remarks

When it explains why the converse of the fundamental semantic theorem holds, the source labels each state $s$ that carries a subformula $\psi$ with the smallest signature $\sigma$ for which $s$ satisfies $\psi$ with signature $\sigma$ (Bradfield and Stirling, §3.6, p. 12, paraphrased).

The page adds the reading of the source's subformulas as subformula occurrences of a formula of the [modal μ-calculus](../../modal-calculus/mu-formula.md) as defined here, whose variables are de Bruijn indices.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../../modal-calculus/mu-formula.md)
- [Signatures for a formula of the modal μ-calculus](signature.md)
- [Satisfaction of a subformula occurrence with a signature](satisfaction-with-a-signature.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.6, p. 12.
