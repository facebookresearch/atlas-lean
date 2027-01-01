# Language

The language maps `w` to `(A.score mode w).toReal`. The score is finite, so this
is the supremum of the run payoffs as a real number. For an empty alphabet there is no word.

Let $A$ be as in [Automaton](weighted-automaton-with-rational-weights.md) with alphabet $\Sigma$.
A quantitative language is a function $L:\Sigma^\omega\to\mathbb R$ on infinite words. For languages over the same
alphabet, inclusion means $L_1(w)\le L_2(w)$ for every word $w$, and equivalence means equality at every word.
For $w=w_0w_1\cdots$,
a run is a sequence of states $s_0s_1\cdots$ starting at $s_I$ with a transition $(s_i,w_i,s_{i+1})$ for every
$i\ge 0$. Its weight sequence is $v_i=\gamma(s_i,w_i,s_{i+1})$, viewed in $\mathbb R$.

Choose a mode $\mathrm{Val}$ from [Eval](mean-payoff-value-of-a-real-sequence.md). The score is the extended-real
supremum below, and `toReal` reads that finite value as a real number:

$$
L_A(w)=\sup\{\mathrm{Val}(v):v\text{ is the weight sequence of a run of }A\text{ over }w\}.
$$

## Remarks

The source's claims beyond the statement above. Alternating automata also allow universal choices: after one player
chooses an available set of successors, the other chooses a member of that set. Singleton sets give the nondeterministic
case (Chatterjee, Doyen and Henzinger, §2, PDF p. 4, below).

Related results: [Run nonempty](../run-nonempty.md), [Score bounds](../score-bounds.md),
[Coe language](../coe-language.md) and [Score deterministic](../score-deterministic.md).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions*, CONCUR 2010, LNCS 6269, pp. 269–283, doi:10.1007/978-3-642-15375-4_19 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Mean-Payoff_Automaton_Expressions.pdf) and [arXiv:1006.1492v1](https://arxiv.org/abs/1006.1492v1), §2, quantitative languages, runs, the supremum over runs and the decision problems; see also footnote 6 of arXiv:1006.1492v1 on alternation. The extended-real intermediate value is a convention here.
- K. Chatterjee, L. Doyen and T. A. Henzinger, *Alternating Weighted Automata*, FCT 2009, LNCS 5699, pp. 3–13 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Alternating_Weighted_Automata.pdf), §2, PDF p. 4 (universal choice and the singleton case).
