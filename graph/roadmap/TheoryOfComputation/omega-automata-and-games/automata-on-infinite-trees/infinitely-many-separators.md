# A simple co-Büchi automaton for infinitely many separators

Let $\Sigma$ be a finite alphabet and $\sharp\notin\Sigma$ a new letter. Consider the simple
probabilistic word automaton $C$ on $\Sigma\cup\{\sharp\}$ with distinct states $p_1,p_2$, starting
in $p_1$. The state $p_2$ is absorbing. At $p_1$ each letter in $\Sigma$ leaves the state unchanged,
whereas $\sharp$ sends the automaton to $p_1$ or $p_2$ with probability $1/2$ each.

With $\{p_1\}$ as the set to visit only finitely often, the [almost-sure language](almost-sure-co-buchi-word-language.md)
$L_{\mathrm{word}}(C,\{p_1\})$ consists exactly of the infinite words in which $\sharp$ occurs
infinitely often.

## Depends on

- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Almost-sure co-Büchi language on infinite words](almost-sure-co-buchi-word-language.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2,
  §2.4, Example 2.6, p. 9, and its use in the proof of Proposition 4.1, p. 18.
