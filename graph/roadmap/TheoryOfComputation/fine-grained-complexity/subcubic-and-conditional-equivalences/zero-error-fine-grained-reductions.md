# Fine-grained reductions with zero error

Let $A$ be a decision problem, $B$ a problem with a unique answer on each valid input, and $a,b$ time scales taking values at least one. A zero-error $(a,b)$-reduction from $A$ to $B$ requires, for every $\varepsilon>0$, a $\delta>0$ and a Las Vegas oracle algorithm for $A$. Each query must be valid and may depend on previous answers. With the exact oracle, every terminating run is correct and termination has probability one.

The algorithm runs on a randomized word RAM that can also call the oracle, and its coins are the random draws of this machine. The rules below, for the length of the words and for the calls, are conventions of this page.

- **Word length.** On inputs of size $n$ the words have $w$ bits. For a given algorithm $w$ depends only on $n$, so it is fixed before any draw, and $w=O(\log(2+n+a(n)))$. This takes the place of the ordinary bound $O(\log n)$, and agrees with it when $a$ is a polynomial. A word can address $2^w$ cells, and the algorithm uses no others, even if the memory is thought of as unbounded.
- **Calls.** A query is a block of consecutive cells. To make a call, the algorithm names this block and the cell where the reply is to start. The call takes one step, whatever the length of the reply. It writes the whole reply, which is the answer of $B$, from that cell on, puts the number of its words in a register, and changes no other cell or register. The algorithm is not charged for this writing.
- **Every call fits.** On every input and for every outcome of the draws, the input, each query and each whole reply lie in the $2^w$ cells. Each query and each reply has fewer than $2^w$ words, so its length fits in a register.
- **Reading and writing.** The algorithm pays one step each time it writes a word of a query and each time it reads a word of a reply, so reading the same word twice costs two steps. Words that are already in place, and words that it never reads, cost it nothing.
- **Size of a call.** This is the size of the query as an input of $B$, which may differ from its number of words.

For each input of size $n$, let $W$ count the algorithm's own steps, including forming queries and accessing replies. Let $q$ be the number of calls and $s_i$ the size of call $i$. For all sufficiently large $n$, on every such input, the bounds over the algorithm's coins are

$$
\mathbb E[W]\le a(n)^{1-\delta},\qquad
\mathbb E\!\left[\sum_{i=1}^{q} b(s_i)^{1-\varepsilon}\right]\le a(n)^{1-\delta}.
$$

Both expectations are for one fixed input. The oracle always gives the same answer to the same query, so only the coins vary. Put $W=\infty$ on a run that never halts. Let $c_i=b(s_i)^{1-\varepsilon}$ when $i\le q$, and $c_i=0$ when $i>q$, where there is no call $i$. Then, with $t$ running over the integers $0,1,2,\ldots$,

$$
\mathbb E[W]=\sum_{t=0}^{\infty}\Pr[W>t],\qquad
\mathbb E\!\left[\sum_{i=1}^{q} b(s_i)^{1-\varepsilon}\right]=\sum_{i=1}^{\infty}\mathbb E[c_i].
$$

As for every Las Vegas algorithm, $\mathbb E[W]$ is finite on every input, also where $n$ is too small for the bounds above. The expectations are not averages over the inputs of size $n$, and a single run may exceed either bound.

An empty sum costs zero. Polynomial time scales use size one for a query of size zero. In the deterministic case the same bounds apply to the run itself. The reduction and its oracle subroutines use the same word operations; a subroutine on an already formed query is charged its actual running time in the simulation. This time includes writing the whole reply.

## Depends on

- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)
- [Las Vegas and Monte Carlo algorithms](../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Randomized word RAM](../../../ComputerScience/sorting-and-searching/word-ram-integer-algorithms/randomized-word-ram.md): the machine, its unit-cost instructions and its independent random draws.
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

None; this is a definition.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
