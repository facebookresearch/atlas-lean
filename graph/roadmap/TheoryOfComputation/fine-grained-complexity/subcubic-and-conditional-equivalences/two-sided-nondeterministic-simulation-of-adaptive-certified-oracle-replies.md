# Two-sided nondeterministic simulation of adaptive certified oracle replies

Let $A$ be a decision problem and $B$ an oracle with a unique reply to each valid query. Let the time scales $a(n)$ and $b(s)$ be at least one. Use the same word-RAM operations for the reduction and the certifier, with nondeterministic bit choices in the simulation.

Suppose $A$ has a deterministic [fine-grained reduction](../fine-grained-hypotheses/fine-grained-reductions.md) to $B$. For every $\varepsilon>0$ there are $\delta>0$ and an oracle algorithm deciding $A$ with exact answers. On every sufficiently large input of size $n$ its own work $W$ and the sizes $s_1,\ldots,s_q$ of its valid queries satisfy

$$
W\le a(n)^{1-\delta},\qquad
\sum_{i=1}^q b(s_i)^{1-\varepsilon}\le a(n)^{1-\delta}.
$$

Queries may depend on all earlier answers. Forming queries and accessing replies count toward $W$. An empty sum is zero. For polynomial time scales count a size-zero query as size one.

Suppose that for some fixed $\eta>0$ the entire reply to each size-$s$ query can be [certified nondeterministically](certifying-oracle-answers.md) in $O(1+b(s)^{1-\eta})$ steps on every branch, including guessing and writing it. At least one branch returns the reply, and all others either return it or report failure. For Boolean replies this means

$$
B\in\mathrm{NTIME}(b^{1-\eta})\cap\mathrm{coNTIME}(b^{1-\eta}).
$$

**Lemma.** For some $\delta'>0$,

$$
A\in\mathrm{NTIME}\bigl(a(n)^{1-\delta'}\bigr)
\cap\mathrm{coNTIME}\bigl(a(n)^{1-\delta'}\bigr).
$$

The underlying simulation bound applies to any terminating run with exact replies and valid queries, even without the two total budgets. Fix $0 < \varepsilon < \min\{1,\eta\}$ and hold any coin choices fixed. At least one branch reproduces the exact decision. Every branch either fails or returns that decision. Its certified replies form a prefix of the exact transcript. The time on each branch, including all certification steps even at a failed call, is

$$
O\!\left(1+W+\sum_{i=1}^q b(s_i)^{1-\varepsilon}\right).
$$

No separate bound on the number of adaptive rounds is required.

## Depends on

- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

None.

## Expansion

Account for an unsuccessful certificate at the end of a truthful prefix as well as a complete transcript. Show that one branch can certify the full sequence of replies on the exact run.

## Sources

The citation is for the deterministic reduction to a Boolean oracle. The transcript bound and the extension to unique non-Boolean replies are derived here.

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5 (not read; unverified), [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
