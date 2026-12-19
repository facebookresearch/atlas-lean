# Deleting an LJ cut against an initial sequent

**Lemma (von Plato, §4).** Let $\Gamma$ and $\Delta$ be lists of formulas, let $A$ and $C$ be formulas, and read commas in an antecedent as list concatenation, with a formula standing for a one-element list. Consider the LJ cut inference

$$
\frac{\Gamma\Rightarrow A\qquad A,\Delta\Rightarrow C}{\Gamma,\Delta\Rightarrow C}.
$$

If either premise is supplied by an initial sequent $B\Rightarrow B$ for some formula $B$, the derivation of the other premise already derives the cut conclusion.

If the first premise is initial, $\Gamma$ consists of $A$ alone, so the conclusion is the second premise. If the second premise is initial, $\Delta$ is empty and $C=A$, so the conclusion is the first premise. In either case the cut can be deleted without changing the end sequent.

## Sources

- J. von Plato, *The Development of Proof Theory*, Stanford Encyclopedia of Philosophy, substantive revision 13 October 2014, §4, “Natural deduction and sequent calculus,” displayed Cut rule and the immediately following discussion of initial sequents. <https://plato.stanford.edu/entries/proof-theory-development/>
