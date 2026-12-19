# Bremer–Freydenberger patterns for terminal-free non-erasing inclusion

This proof obligation concerns the binary patterns that Nowotka and Wiedenhöft adapt in their non-erasing inclusion proof. The two terminals are $0$ and $\#$. Their morphism $\tau$ replaces them by fresh variables $x_0,x_{\#}$ respectively and fixes the old variables. The length constraints require each of the two new variables to have image length one.

For the $\mu$ tester pairs $(\gamma'_i,\delta'_i)$ of Bremer and Freydenberger, the adapted pairs are $(\tau(\gamma'_i),\tau(\delta'_i))$. The same morphism acts on the component patterns $\alpha'_1,\alpha'_2$ from the second case of their §4.4. If $I$ encodes the initial configuration of the universal machine $U_{15,2}$, the additional pair is

$$
\gamma_{\mu+1}=x_0^{|I|+4}y_{\mu+1},\qquad \delta_{\mu+1}=y'_{\mu+1},
$$

with fresh independent variables $y_{\mu+1},y'_{\mu+1}$.

## Expansion

Verify the inherited tests for distinct images of $x_0,x_{\#}$ and the role of the additional pair when those images coincide. In the latter case the proof uses the unary prefix of length $|I|+4$ coming from the image of the initial configuration with its delimiters. These are the binary building blocks; Appendix D gives the modifications for larger terminal alphabets.

## Depends on

- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)
- [Neary–Woods small universal Turing machines](../../../turing-machines/universal-machines/small-universal-turing-and-register-machines/neary-woods-small-universal-turing-machines.md)

## Proof depends on

The verification of the adapted tester pairs is the proof obligation to expand here.

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, proof of Theorem 12, pp. 4:10–4:11 (the morphism, the pairs and the two cases); Appendix B for the machine and Appendix D for larger alphabets.
- The pattern construction identified there as reference [3] is Joachim Bremer and Dominik D. Freydenberger, [“Inclusion Problems for Patterns with a Bounded Number of Variables”](https://doi.org/10.1016/j.ic.2012.10.003), *Information and Computation* 220–221 (2012), 15–43, in particular §4.4.
