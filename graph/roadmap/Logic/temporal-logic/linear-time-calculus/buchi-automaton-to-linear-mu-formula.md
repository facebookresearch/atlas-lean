# Every finite-state Büchi automaton translates to a linear-time μ-calculus formula

Let $\Sigma$ be a finite set of atomic propositions, and let $\mathcal{A} = (Q, q_0, \Delta, F)$ be a finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) over the alphabet $2^\Sigma$ (equivalently, with transitions $q \xrightarrow{a} q'$ labelled by pairs $a = (a^+, a^-)$ of subsets of $\Sigma$, enabled on a letter $b \in 2^\Sigma$ when $a^+ \subseteq b$ and $a^- \cap b = \emptyset$) having a single initial state $q_0 \in Q$ and such that every state $q \in Q$ has at least one outgoing transition (some $a$ and $q'$ with $q \xrightarrow{a} q'$). Then there is a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) $\mathrm{fm}(\mathcal{A})$ over $\Sigma$ whose position-$0$ language equals the $\omega$-language recognized by $\mathcal{A}$: for every infinite word $\alpha : \mathbb{N} \to 2^\Sigma$, viewed as the valuation $(t, p) \mapsto (p \in \alpha(t))$,

$$\alpha \in L_\omega(\mathcal{A}) \iff \text{$\mathrm{fm}(\mathcal{A})$ holds at position $0$ of $\alpha$ in the empty environment}.$$

Concretely, write $F = \{q_1, \dots, q_m\}$ and let $\mathcal{A}_i$ be $\mathcal{A}$ with accepting set $\{q_i\}$. Introduce one fixpoint variable $X_q$ per state $q \in Q$. For a transition label $a = (a^+, a^-)$ and a formula $\psi$, let

$$a \cdot \psi := \bigcirc \psi \wedge \bigwedge_{p \in a^+} p \wedge \bigwedge_{p \in a^-} \neg p$$

(with empty conjunctions equal to $\top$). For each $\mathcal{A}_i$ and each visited-state set $\rho \subseteq Q$, define $\mathrm{fm}_\rho^{(i)}(q)$ recursively by

$$\mathrm{fm}_\rho^{(i)}(q) := \begin{cases} X_q & \text{if } q \in \rho, \\ \mu X_q.\,\bigvee\{a \cdot \mathrm{fm}_{\rho \cup \{q\}}^{(i)}(q') \mid q \xrightarrow{a} q'\} & \text{if } q \notin \rho \text{ and } q \ne q_i, \\ \nu X_q.\,\bigvee\{a \cdot \mathrm{fm}_{\{q\}}^{(i)}(q') \mid q \xrightarrow{a} q'\} & \text{if } q \notin \rho \text{ and } q = q_i, \end{cases}$$

where every inner disjunction is nonempty because every state has an outgoing transition, and set $\mathrm{fm}(\mathcal{A}) := \bigvee_{i=1}^m \mathrm{fm}_\emptyset^{(i)}(q_0)$ (equal to $\bot$ when $F = \emptyset$). Degenerate cases under these assumptions are included: when $\Sigma = \emptyset$, the alphabet $2^\emptyset = \{\emptyset\}$ has one letter and empty literal conjunctions are $\top$; when $F = \emptyset$, $\mathrm{fm}(\mathcal{A}) = \bot$ and $L_\omega(\mathcal{A}) = \emptyset$.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [The μ unfolding](sat-mu-unfold.md)
- [The ν unfolding](sat-nu-unfold.md)
- [Park induction](mu-induction.md)
- [Coinduction](nu-coinduction.md)
- [Closed formulas do not depend on the environment](sat-closed-env.md)

## Sources

- M. Dam, "Fixed points of Büchi automata", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 1992)*, Lecture Notes in Computer Science 652, Springer, 1992, pp. 39-50, [doi:10.1007/3-540-56287-7_93](https://doi.org/10.1007/3-540-56287-7_93); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/fba.pdf), Section 2, eq. (1) (p. 3), and Section 3, eqs. (2)-(3) and Theorem 1 (p. 4).
- M. Dam, "CTL* and ECTL* as fragments of the modal μ-calculus", *Theoretical Computer Science* 126(1):77-96, 1994, [doi:10.1016/0304-3975(94)90269-0](https://doi.org/10.1016/0304-3975%2894%2990269-0); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/CTLStarECTLStar.pdf), Section 2, Theorem 2.1 (pp. 4-5), and Section 9, eq. (3), Figure 7 and Theorem 9.1 with its proof (pp. 17-18), which proves the correctness of the same visited-table-resetting translation (specialized to single-successor word structures).
