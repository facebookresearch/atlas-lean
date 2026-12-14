# Binary encoding of width-k CNF formulas

Let $k \in \mathbb N$ and let $\varphi$ be a CNF formula on $n$ variables, a list of clauses $C_1, \dots, C_m$ in the sense of [CNF formulas with list clauses](cnf-formulas-with-list-clauses.md). Put $L = \lfloor \log_2 (2n) \rfloor + 1$ when $n \ge 1$ and $L = 1$ when $n = 0$. A *position* of a clause either holds a literal or is empty, and its *slot number* is $0$ when it is empty, $2i + 1$ when it holds $\neg x_i$, and $2i + 2$ when it holds $x_i$.

The word $\mathrm{enc}_k(\varphi)$ over $\{0, 1\}$ is $1^n 0$ followed, for each clause $C_1, \dots, C_m$ in order, by the slot numbers of its positions $j = 0, 1, \dots, k-1$; position $j$ holds the $(j+1)$-st literal of the clause when the clause has more than $j$ literals, and is empty otherwise. A clause with more than $k$ literals thus contributes only its first $k$ literals, so for $k \ge 1$ the map $\mathrm{enc}_k$ is injective on the formulas whose clauses have at most $k$ literals, but not on all formulas. Each slot number is written as its lowest $L$ binary digits, least significant digit first; every slot number is at most $2n < 2^L$, so these $L$ digits determine it. When $k$ is supplied as part of the input, the word is $1^k 0\, \mathrm{enc}_k(\varphi)$.

Here $n$ is the number of variables the formula is over, whether or not each of them occurs in it.

## Remarks

The source's claims beyond the statement above. "A random-access machine simulates such a machine with a bounded number of operations per step, and it can rewrite a formula on the paper's variables x₁ … xₙ into the input words used here (with x₀ … x_{n−1}) in time polynomial in n and the length of the formula." and "The simulation and the rewriting are standard facts; they are not part of the Lean statements or proofs." (`eth/MainResults.lean`, [lines 36–48](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L36-L48)). The source proves neither claim; no settling source is cited for them.

## Depends on

- [CNF formulas with list clauses and width-k instances](cnf-formulas-with-list-clauses.md)

## Proof depends on

None.

## Sources

- Anthropic, `formal-math` repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, file `eth/MainResults.lean`: the definitions `slot` ([lines 71–75](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L71-L75)), `encClauses` ([lines 82–87](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L82-L87)) and `encInput` ([lines 137–139](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L137-L139)), with their docstrings.
