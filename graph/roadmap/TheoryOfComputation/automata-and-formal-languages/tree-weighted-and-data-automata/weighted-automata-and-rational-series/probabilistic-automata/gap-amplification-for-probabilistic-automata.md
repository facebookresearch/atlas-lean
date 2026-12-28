# Gap amplification for probabilistic automata

Let $\mathcal{A}$ be a
[probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md) over a
finite alphabet $\Sigma$ with $d$ states and rational transition probabilities, and let
$\lambda_A$ and $\lambda_B$ be rational numbers with $0 \le \lambda_A \le 1$ and
$0 < \lambda_B < 1$. From $\mathcal{A}$, $\lambda_A$ and $\lambda_B$ one can compute a
probabilistic automaton $\mathcal{B}$ over the alphabet $\Sigma \cup \{\mathrm{end},
\mathrm{check}\}$, obtained by adding two new letters $\mathrm{end}$ and $\mathrm{check}$, with
$2d + 3$ states, rational transition probabilities and a single accepting state, such that:

1. if $P_{\mathcal{A}}(u) \le \lambda_A$ for every word $u$ over $\Sigma$, then
   $P_{\mathcal{B}}(x) \le \lambda_B$ for every word $x$ over $\Sigma \cup \{\mathrm{end},
   \mathrm{check}\}$;
2. if $P_{\mathcal{A}}(u) > \lambda_A$ for some word $u$ over $\Sigma$, then for every
   $\varepsilon > 0$ some word $x$ over $\Sigma \cup \{\mathrm{end}, \mathrm{check}\}$ has
   $P_{\mathcal{B}}(x) > 1 - \varepsilon$, so that the value of $\mathcal{B}$ is $1$.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", in
  *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*,
  LIPIcs 345, paper 86, 2025, doi:10.4230/LIPIcs.MFCS.2025.86; read in arXiv:2412.05198v1:
  Theorem 7 in Section 5.1, pp. 16–17 (stated there with a starting distribution and an output
  vector in $[0, 1]^d$, which cover the initial state and accepting set used here, and with real
  thresholds in the same ranges, of which this page takes the rational ones; Rote credits the case
  $\lambda_A = \lambda_B = 1/2$ to Gimbert and Oualhadj), its
  proof in Appendix A, pp. 19–22, with Table 2 (the transitions of $\mathcal{B}$, whose
  probabilities are formed from $\lambda_B$, $1 - \lambda_B$, the starting distribution, the output
  values and the transition probabilities of $\mathcal{A}$), and Section 4.1, p. 15 (changing the
  threshold $\lambda_A$ to $1/2$ by rescaling the output values).
