# Synthesis for flat non-strict global window formulas is decided by finite approximations in the negative case

A *flat window formula* is a positive Boolean combination, with $\wedge$ and $\vee$, of literals $p,\neg p$ and of inequalities $\sum_{k=1}^nc_k\Pr(\varphi_k)\succcurlyeq c_0$ with integers $c_k$ and ${\succcurlyeq}\in\{\ge,>\}$, where every $\varphi_k$ is one of $\mathbf X^{\ell}\Psi$, $\Psi_1\mathbf U^{\ell}\Psi_2$, $\Psi_1\mathbf W^{\ell}\Psi_2$ with a finite horizon $\ell$ and Boolean combinations $\Psi,\Psi_1,\Psi_2$ of literals. Here $\mathbf X^\ell\Psi$ says that $\Psi$ holds after exactly $\ell$ steps, and $\Psi_1\mathbf U^\ell\Psi_2$ and $\Psi_1\mathbf W^\ell\Psi_2$ are until and weak until within $\ell$ steps. The formula is *non-strict* if every inequality uses $\ge$.

Let $M$ be a finite [Markov decision process](../markov-decision-processes-and-adversaries.md) with rational probabilities and initial state $s_0$, and let $\Phi$ be a flat non-strict window formula. For a strategy $\sigma$ of $M$, history-dependent and randomized, and a history $h$ from $s_0$, say that $\sigma$ is *correct at $h$* if $h$ has probability zero under $\sigma$ or the state $h$ of the induced chain $M[\sigma]$ satisfies $\Phi$.

1. There is a strategy that is correct at every history if and only if for every $N$ there is a strategy that is correct at every history with at most $N$ steps.
2. There is an algorithm that decides, given $M$, $\Phi$ and $N$, whether some strategy is correct at every history with at most $N$ steps.

Consequently the set of pairs $(M,\Phi)$ for which some strategy makes the induced chain satisfy $\forall\mathbf G\,\Phi$ at $s_0$ is co-recognizable.

## Depends on

- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Tychonoff's theorem](../../../../../Topology/compactness/tychonoff-theorem.md)
- [Quantifier elimination preserves truth](../../../../model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)
- [The output of quantifier elimination is quantifier free](../../../../model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)

## Expansion

Compare the statement with the cited theorem, whose proof uses a fixed point of an operator on portfolios of window strategies instead of compactness of the space of strategies.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, "Strategy Synthesis for Global Window PCTL", in *49th International Colloquium on Automata, Languages, and Programming (ICALP 2022)*, Leibniz International Proceedings in Informatics 229, Schloss Dagstuhl, 2022, pp. 115:1–115:20, doi:[10.4230/LIPIcs.ICALP.2022.115](https://doi.org/10.4230/LIPIcs.ICALP.2022.115); in the numbering of arXiv:2204.14107v1, Theorem 24 and Section 3 (not read; unverified), for the membership result.
- The two assertions and the proof by compactness are derived here.
