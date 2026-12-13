# CNF formulas with list clauses and width-k instances

Fix $n \ge 0$ variables $x_0, \dots, x_{n-1}$. A *literal* is a pair $(i, b)$ with $0 \le i < n$ and $b \in \{\mathrm{false}, \mathrm{true}\}$: it stands for $x_i$ when $b$ is true and for $\neg x_i$ when $b$ is false. A *clause* is a finite list of literals, and a *CNF formula* on $n$ variables is a finite list of clauses. Lists are taken as written: a clause may be empty, may repeat a literal or contain both $x_i$ and $\neg x_i$, and the same literals in another order form a different clause.

An assignment $a : \{0, \dots, n-1\} \to \{\mathrm{false}, \mathrm{true}\}$ satisfies the literal $(i, b)$ when $a(i) = b$, a clause when it satisfies at least one literal of the clause, and a formula when it satisfies every clause of the formula. So no assignment satisfies the empty clause, and every assignment satisfies the empty formula. A formula is *satisfiable* when some assignment satisfies it.

For $k \in \mathbb N$, a formula is a *width-$k$ instance* when every clause has at most $k$ literals and no clause occurs twice in the list of clauses, two clauses being the same when they are equal as lists.

## Depends on

None.

## Proof depends on

None.

## Sources

- Anthropic, `formal-math` repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, file `eth/MainResults.lean`: the definitions `Lit`, `CNF` and `IsKCNF` with their docstrings ([lines 58–69](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L58-L69)) and `Satisfiable` ([lines 79–80](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/MainResults.lean#L79-L80)).
