# Straight-line constraints extended with integer and character tests

Over a finite alphabet $\Sigma$, an extended straight-line constraint $\Phi$ has the form

$$
\Phi=\varphi\wedge\theta_{\mathrm{int}}\wedge\theta_{\mathrm{char}},
$$

where $\varphi$ is a straight-line string constraint (concatenation or transducer assignments, with a regular constraint), $\theta_{\mathrm{int}}$ is a linear integer constraint on strings, and $\theta_{\mathrm{char}}$ is a character constraint. The class is $\mathrm{SL}_e$. A satisfying assignment gives every string variable a word and every integer variable a natural number, satisfies all three conjuncts, and satisfies the formula-wide validity guard for every character term.

Write $\mathrm{SL}_r$ for the restriction of $\mathrm{SL}$ with no concatenation assignment. Its transducer assignments still use each output at most once and use only source or earlier assigned variables as inputs. The concatenation-free core $\mathrm{SL}_r^e$ is obtained by requiring $\varphi\in\mathrm{SL}_r$ in the displayed formula; the integer and character tests are unchanged.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [Linear integer constraints on strings](linear-integer-constraints-on-strings.md)
- [Character constraints with formula-wide position validity](formula-wide-character-constraints.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §4.2.1 (definition of $\mathrm{SL}_r$), §5 Definition 7 and the following assignment rules, and §5.1 (definition of $\mathrm{SL}_r^e$).
