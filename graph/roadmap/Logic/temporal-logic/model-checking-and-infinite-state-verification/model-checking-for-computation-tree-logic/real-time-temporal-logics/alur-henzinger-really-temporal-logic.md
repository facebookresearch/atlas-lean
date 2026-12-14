# Alur–Henzinger: TPTL satisfiability is EXPSPACE-complete

Timed Propositional Temporal Logic (TPTL), with freeze quantifiers and timing constraints whose constants are written in binary, has an EXPSPACE-complete validity and satisfiability problem over discrete timed state sequences, and checking a TPTL formula against a timed state graph is also EXPSPACE-complete.

**Theorem (Alur and Henzinger, 1994).** Let $P$ be a set of propositions and $V$ an infinite set of variables. A *timed state sequence* is a pair $\rho = (\sigma, \tau)$ of an infinite sequence $\sigma = \sigma_0 \sigma_1 \cdots$ of states $\sigma_i \subseteq P$ and an infinite sequence $\tau = \tau_0 \tau_1 \cdots$ of times $\tau_i \in \mathbb N$ with $\tau_i \le \tau_{i+1}$ for all $i$ (monotonicity) and such that for every $t \in \mathbb N$ some $\tau_i \gt t$ (progress). The *terms* $\pi$ and *formulas* $\varphi$ of TPTL are

$$
\pi ::= x + c \mid c, \qquad \varphi ::= p \mid \pi_1 \le \pi_2 \mid \pi_1 \equiv_d \pi_2 \mid \mathit{false} \mid \varphi_1 \to \varphi_2 \mid \bigcirc \varphi \mid \varphi_1 \, \mathcal U \, \varphi_2 \mid x.\varphi,
$$

for $x \in V$, $p \in P$, and constants $c, d \in \mathbb N$ with $d \ne 0$, all written in binary. Thus each timing constraint compares two terms, each containing at most one variable, by $\le$ or by congruence modulo a positive constant. Under an environment $\mathcal E \colon V \to \mathbb N$, with $\mathcal E(x + c) = \mathcal E(x) + c$ and $\mathcal E(c) = c$:

- $\pi_1 \le \pi_2$ holds iff $\mathcal E(\pi_1) \le \mathcal E(\pi_2)$, and $\pi_1 \equiv_d \pi_2$ holds iff $\mathcal E(\pi_1) \equiv \mathcal E(\pi_2) \pmod d$;
- $\bigcirc\varphi$ holds at $\rho$ iff $\varphi$ holds at the suffix $\rho^1$;
- $\varphi_1 \, \mathcal U \, \varphi_2$ holds iff $\varphi_2$ holds at some suffix $\rho^i$ and $\varphi_1$ holds at every $\rho^j$ with $j \lt i$;
- the freeze quantifier $x.\varphi$ holds at $\rho$ under $\mathcal E$ iff $\varphi$ holds at $\rho$ under $\mathcal E[x := \tau_0]$.

Only *closed* formulas are considered, those in which every occurrence of a variable lies in the scope of a freeze quantifier for it. A closed formula is *satisfiable* (*valid*) if some (every) timed state sequence is a model of it.

A *timed state graph* $\mathcal T = (L, \mu, \nu, L_0, \mathcal R)$ consists of the following:

- a finite set $L$ of locations;
- a labelling $\mu \colon L \to 2^P$;
- a labelling $\nu$ assigning to each location either $\mathrm{Prev}_\delta$ for some $\delta \in \mathbb N$ (the time difference from the predecessor is exactly $\delta$) or $\mathrm{Prev}_{\ge 0}$ (the difference is unspecified);
- a set $L_0 \subseteq L$ of initial locations;
- a set $\mathcal R \subseteq L^2$ of transitions.

A timed state sequence $(\sigma, \tau)$ is a *computation* of $\mathcal T$ if there is an infinite path $l_0 l_1 \cdots$ through $\mathcal T$ with $\sigma_i = \mu(l_i)$ for all $i$, and $\tau_i = \tau_{i-1} + \delta$ whenever $\nu(l_i) = \mathrm{Prev}_\delta$, with the convention $\tau_{-1} = 0$. Definition 4 states the path condition without mentioning $L_0$, while the model-checking algorithm of the source (Lemma 7) searches only for paths that start at an initial location; the statement below is taken with paths starting in $L_0$, as in that algorithm. A formula is *valid in $\mathcal T$* if every computation of $\mathcal T$ is a model of it. Then:

(1) The validity problem for closed TPTL formulas is $\mathrm{EXPSPACE}$-complete under polynomial-time reductions. Since $\varphi$ is satisfiable iff $\neg\varphi$ is not valid, and $\mathrm{EXPSPACE}$ is closed under complement, the satisfiability problem is $\mathrm{EXPSPACE}$-complete as well.

(2) Validity of a closed formula $\varphi$ in a timed state graph $\mathcal T$ can be decided in deterministic time linear in the size of $\mathcal T$ and doubly exponential in the length of $\varphi$, and the problem is $\mathrm{EXPSPACE}$-complete.

## Expansion

*Tableau.* Let $n - 1$ be the number of Boolean, temporal and freeze operators of $\varphi$, and let $k$ be the source's *product of all constants occurring in* $\varphi$ (§3.1), defined inductively with the size convention of the source rather than as the literal product of the numerals: each term $x + c$ or $c$ of a timing atom contributes the factor $c + 1$, a timing atom contributes the product of the factors of its two terms, multiplied by its positive modulus $d$ if it is a congruence $\equiv_d$, Boolean, temporal and freeze combinations multiply the factors of their arguments, and the empty product is $1$. Thus $k \ge 1$ always; for example, for the satisfiable formula $x.(x \le x + 0)$ one has $k = 1$, not $0$. The source first restricts to formulas without absolute time references (every term contains a variable). Its Lemma 6 removes this restriction: the transformation $\varphi \mapsto \varphi_R$, replacing each variable-free term $c$ with $x + c$ for a fresh variable $x$, changes neither the number of operators nor $k$, and one then tests $x.\bigcirc\varphi_R$, which preserves satisfiability and adds exactly two operators, a freeze quantifier and a next operator. It first also assumes only $\bigcirc$ and $\Box$ as temporal operators; until operators are added later by a closure and fairness condition.

Satisfiability is reduced to $\Delta$-bounded models, in which consecutive times differ by at most $\Delta$, so that time differences can be recorded by finitely many propositions $\mathrm{Prev}_\delta$ with $0 \le \delta \le \Delta$. Timing constraints are updated along a time step $\delta$ by a syntactic operation that uses monotonicity of time to replace constraints decided by the step by $\mathit{true}$ or $\mathit{false}$ and to reduce congruence offsets modulo $d$ (Lemma 1). The resulting closure of $\varphi$ has at most $2nk$ formulas (Lemma 2). Vertices of the initial tableau are consistent sets of closure formulas together with a time-difference proposition. By Lemma 5, a satisfiable formula has a $k$-bounded model. Let $C$ be the largest constant $c$ in a term $x + c$ of the formula and let $D$ be the product of its moduli ($D = 1$ if there are none). Time steps of at most $C$ are kept, and a step $\delta > C$ is replaced by the least number greater than $C$ that is congruent to $\delta$ modulo $D$. A time difference that contains such a step is greater than $C$ before and after the change, so every comparison keeps its truth value; congruences keep theirs, and the new sequence still satisfies progress, since positive steps stay positive. The new steps are at most $C + D \le (C + 1) D \le k$, which uses the product of the moduli, not their binary lengths. (It would be wrong to shorten a step of exactly $C + 1$: in $x.\bigcirc y.\, \neg(y \le x + 1)$ the step $2$ must not become $1$.) By Lemma 3, if the tableau has a path witnessing satisfiability, it has an eventually periodic one with a loop of length at most $(2nk + 1)m$, where $m$ is the number of tableau vertices. Together these give a deterministic decision procedure in time exponential in $nk$ (Theorem 1), hence doubly exponential in the binary length of $\varphi$. For the $\mathrm{EXPSPACE}$ upper bound, a nondeterministic procedure guesses such a path on the fly, storing only the current vertex, the loop-back vertex and a counter, each of size exponential in the length of $\varphi$; Savitch's theorem then yields deterministic exponential space.

*Lower bound.* For a deterministic $2^n$-space-bounded Turing machine $M$ and an input $X$ of length $n$, the source writes a formula of length $O(n \log n)$ that is valid iff $M$ accepts $X$. The formula is an implication: if the timed state sequence encodes the computation of $M$ on $X$, then this computation accepts. The conjunct $\Box x.\bigcirc y.\, y = x + 1$ belongs to the premise and makes time act as a state counter there; other timed state sequences satisfy the formula trivially. Configurations are encoded as blocks of $2^n$ states separated by marker states, and binary constants such as $2^n + 1$ and $2^n + 2$ relate each cell to the corresponding cell of the next configuration. A space-hierarchy argument turns this into $\mathrm{EXPSPACE}$-hardness.

*Model checking.* The source forms the product of the timed state graph with the tableau of $\neg\varphi$, keeping pairs whose propositions and time-difference labels are compatible. $\varphi$ is valid in $\mathcal T$ iff the product has no initialized path of the required kind (Lemma 7), which gives the time bound in (2) (Theorem 3) and membership in $\mathrm{EXPSPACE}$ by the same on-the-fly search. Hardness follows from the lower bound for (1) (Theorem 4). Take a fixed $2^n$-space-bounded machine $M$ that accepts an $\mathrm{EXPSPACE}$-complete language; the formulas for its inputs use a fixed finite set $P_0 \subseteq P$ of propositions. The fixed graph whose locations are all subsets of $P_0$, all initial, with all transitions and every location labelled $\mathrm{Prev}_{\ge 0}$, has every timed state sequence over $P_0$ as a computation, so a formula over $P_0$ is valid in this graph iff it is valid. (With the subsets of a set of propositions that grows with the input, the graph would be exponentially large.)

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of closed TPTL formulas over timed state sequences with monotone, progressive integer times, and timed state graphs with their computations.
- The update of timing constraints along a time step, the closure bound $2nk$, the bound on the length of eventually periodic tableau paths, and the reduction to $k$-bounded models, with $k \ge 1$ the source's product of constants defined above.
- The elimination of absolute time references and the treatment of until operators in the tableau.
- The encoding of exponential-space Turing machine computations in TPTL with binary constants, and the space hierarchy theorem.

## Depends on

None.

## Proof depends on

- [Savitch's theorem: NPSPACE = PSPACE](../../../../../TheoryOfComputation/complexity-classes/savitch.md)

## Sources

- R. Alur and T. A. Henzinger, "A really temporal logic", Journal of the ACM 41(1) (1994), 181–203, [doi:10.1145/174644.174651](https://doi.org/10.1145/174644.174651). Locators, as numbered in the published text: Definitions 1–3 (timed state sequences, syntax and semantics, closed formulas) in Section 2; Lemmas 1–3, 5 and 6 and Theorem 1 (the tableau decision procedure) in Section 3.1; Theorem 2 (EXPSPACE-completeness of validity) in Section 3.2; Definition 4 (timed state graphs), Lemma 7, Theorem 3 (model checking time bound) and Theorem 4 (EXPSPACE-completeness of model checking) in Section 3.3.
