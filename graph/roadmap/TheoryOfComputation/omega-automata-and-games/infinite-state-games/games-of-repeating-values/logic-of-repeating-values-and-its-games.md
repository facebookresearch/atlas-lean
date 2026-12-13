# The logic of repeating values and its games

In a game of the logic of repeating values (LRV), the system sees the environment's move before it responds. The system **has a winning strategy** for a formula $\phi$ over a data domain $D$ if there is one system strategy $s$ such that, for every environment strategy $e$, the infinite play $\sigma_{e,s}$ satisfies $\phi$ at position zero:

$$
\exists s\;\forall e,\qquad \sigma_{e,s},0\models\phi.
$$

**Moves and play.** The Boolean variables and the data variables each form a disjoint union of environment and system variables. A valuation assigns each Boolean variable a truth value and each data variable an element of $D$. The definition allows arbitrary variable sets and data domains, including empty ones. The usual game problem takes countably many variable names and an infinite domain.

Starting with the empty history, $e$ maps each finite history of completed rounds to a valuation of the environment's variables. The strategy $s$ maps the same history and the current environment move to a valuation of the system's variables. Combining these valuations gives the next letter of $\sigma_{e,s}$, which is appended to the history. Both strategies are total functions. If there is no system strategy the condition fails; if there is a system strategy but no environment strategy the universal condition is vacuous.

**Formulas and satisfaction.** A word $\sigma$ is a finite, possibly empty, or infinite sequence of valuations. Positions are numbered from zero. Outside the word every formula is false, even a negation. At a valid position $i$, the following clauses define the formulas and their truth:

- $\top$ holds, and a Boolean variable holds when its value is true. Negation and conjunction have their usual meanings.
- For data variables $x,y$ and an integer $d$, the test $x\approx\mathsf{X}^d y$ holds when $i+d$ is in range and $x$ at $i$ equals $y$ at $i+d$.
- A future obligation $x\approx\langle\psi?\rangle y$ requires a position $j>i$ where the guard formula $\psi$ holds and $y$ has the value of $x$ at $i$. A past obligation uses $\langle\psi?\rangle^{-1}$ and requires $j<i$. Replacing $\approx$ by $\not\approx$ in either obligation requires a witness with a different value, not merely the absence of an equal one.
- Next and previous require their operand at the next or previous position, respectively, and fail if that position does not exist.
- For formulas $p,q$, $p\mathbin{\mathsf{U}}q$ requires $q$ at some $j\ge i$ and $p$ at every position $k$ with $i\le k<j$. Likewise $p\mathbin{\mathsf{S}}q$ requires $q$ at some $j\le i$ and $p$ at every $k$ with $j<k\le i$.

**Restrictions.** Fragment flags apply to every obligation, including those inside guards: $\top$ requires the guard to be the truth constant, $\approx$ requires equality, $\rightarrow$ permits only future obligations and $\leftarrow$ only past obligations. They do not restrict signed offsets or the ordinary temporal operators. A formula is *single-sided* if all data variables it mentions, including in guards, belong to the system. This alone does not restrict Boolean variables. See the [separate decidability statement](single-sided-lrv-past-decidable.md) for the past fragment with truth guards and only environment Boolean variables.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, "Playing with Repetitions in Data Words Using Energy Games", *Logical Methods in Computer Science* 16(3):1, 2020, doi:10.23638/LMCS-16(3:1)2020, <https://lmcs.episciences.org/4898>; numbering of arXiv:1802.07435v7: the syntax, semantics (Table 1) and fragments of LRV in Section 2, the game of repeating values in Section 3, and the decidability of single-sided $\mathrm{LRV}[\top, \leftarrow]$ games in Section 5 (not read; unverified).
