# Lehmann–Romano control of the generalized familywise error rate

Allowing up to $k - 1$ false rejections, the $k$-familywise error rate is controlled under arbitrary dependence by a step-down procedure whose critical values are $k\alpha/n$ at first and then $k\alpha/(n+k-i)$.

**Theorem (Lehmann–Romano).** Let $p_1, \dots, p_n$ be p-values for hypotheses $H_1, \dots, H_n$, where each true null p-value satisfies $\mathbb{P}(p_i \le u) \le u$ for $u \in [0,1]$, with arbitrary dependence among all p-values. Fix $1 \le k \le n$ and $0 < \alpha < 1$, and define the $k$-FWER as the probability of rejecting at least $k$ true null hypotheses. (i) The single-step procedure rejecting $H_i$ whenever $p_i \le k\alpha/n$ controls the $k$-FWER at level $\alpha$. (ii) The step-down procedure with critical values

$$
\alpha_i = \begin{cases} \dfrac{k \alpha}{n}, & i \le k, \\ \dfrac{k \alpha}{n + k - i}, & i > k, \end{cases}
$$

which rejects $H_{(1)}, \dots, H_{(j)}$ where $j$ is the largest index with $p_{(i)} \le \alpha_i$ for all $i \le j$, also controls the $k$-FWER at level $\alpha$. For $k = 1$ these reduce to the Bonferroni and Holm procedures.

## Expansion

Part (i) is a Markov-inequality argument: the number $V$ of true nulls with $p_i \le k\alpha/n$ has $\mathbb{E}V \le n_0 k\alpha/n \le k\alpha$, so $\mathbb{P}(V \ge k) \le \alpha$. Part (ii) considers the first time the step-down procedure rejects its $k$-th true null; at that stage at most $n - n_0 + k - 1$ hypotheses have been rejected, so the index $i$ satisfies $i \le n - n_0 + k$ and $\alpha_i \le k\alpha/n_0$; hence $k$ false rejections imply that at least $k$ true null p-values are at most $k\alpha/n_0$, which has probability at most $\alpha$ by the same Markov argument.

## Depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)
- [Holm's procedure controls the FWER](../../hypothesis-testing/multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)

## Proof depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)
- [Holm's procedure controls the FWER](../../hypothesis-testing/multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Generalizations of the familywise error rate", *The Annals of Statistics*, 2005, Section 2, <https://doi.org/10.1214/009053605000000084>.
