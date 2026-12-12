# First-order formulas are computed by first-order for-programs

Every first-order formula over strings can be evaluated by a first-order definable for-program.

**Lemma (Bojańczyk, Kiefer, Lhote).** Let $\varphi(x_1, \dots, x_k)$ be a first-order formula over strings, that is, over the [ordered model](string-to-string-mso-interpretation.md) of a word. There is a first-order definable [for-program](for-program.md) that, given a word $w \in \Sigma^*$ and positions $x_1, \dots, x_k$ of $w$ as the values of its free position variables, produces the answer yes or no, according to whether $w$ satisfies $\varphi(x_1, \dots, x_k)$. The answer is read from a distinguished Boolean variable of the program.

## Depends on

- [For-program](for-program.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [For-program](for-program.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, the paragraph "Evaluating first-order formulas" and Lemma 6 with its proof (a loop over all values of each quantified position, and a Boolean variable that remembers whether a witness has been found).
