# Parameterized model checking of local executions

Write $E_{\rm fin}$ and $E_{\rm inf}$ for the finite and infinite local words, respectively, of one ordinary process over all positive worker counts. The input to the parameterized model-checking problem is the finite template (two templates with a controller) and a specification denoting a word language $W$. For finite executions the question is $E_{\rm fin}\subseteq W$; for infinite executions it is $E_{\rm inf}\subseteq W$. The letters are sets of state propositions in broadcast systems; in timed networks they also record the observable clock predicates of the process. Finite specifications are nondeterministic finite-word automata (acceptance by a final state) or LTL on finite traces with strong next and until. Infinite specifications are nondeterministic Büchi word automata (an accepting state recurs infinitely often on some run) or ordinary LTL.

## Depends on

- [Local execution words of network processes](local-execution-words.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §§2.1–2.3 (path labels and specification semantics), §3.3, Definition 3.6, the two projections in §3.5, and Definition 4.2.
