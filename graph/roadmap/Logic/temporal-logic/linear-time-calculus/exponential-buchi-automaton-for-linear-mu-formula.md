# Exponential-size Büchi automaton for a linear-time μ-calculus formula

There exists a universal constant $c > 0$ such that for every finite set $\mathcal{P}$ of atomic propositions and every [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) $\varphi$ over $\mathcal{P}$ of syntactic length $n = |\varphi| \ge 1$, there is a finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) $A_\varphi$ over the alphabet $2^{\mathcal{P}}$ with at most $2^{c n^4}$ states whose accepted $\omega$-language is precisely the set of models of $\varphi$ in Vardi's sense: for every infinite word $\sigma : \mathbb{N} \to 2^{\mathcal{P}}$, viewed as the valuation $(t, p) \mapsto (p \in \sigma(t))$,

$$\sigma \in L_\omega(A_\varphi) \iff \exists i \in \mathbb{N},\ \text{$\varphi$ holds at position $i$ of $\sigma$ in the empty environment}.$$

Concretely, over the alphabet $\mathrm{adat}(\varphi)$ of [adorned atoms](adorned-pre-model.md): a local consistency automaton $A_1$ with $1 + 2|\mathrm{adat}(\varphi)| \le 2^{O(n)}$ states accepts precisely the adorned pre-models of $\varphi$; a one-way nondeterministic Büchi automaton $A_2$ with $O(n^2)$ states accepts precisely the sequences over $\mathrm{adat}(\varphi)$ admitting an infinite regeneration sequence for some least fixpoint subformula in $\mathrm{cl}(\varphi)$; intersecting $A_1$ with a complement Büchi automaton $\overline{A_2}$ (with $2^{O(n^4)}$ states under Sistla-Vardi-Wolper complementation) yields an automaton accepting precisely the well-founded adorned pre-models of $\varphi$; and projecting each adorned atom $(\mathbf{a}, \rho)$ onto the letters $b \in 2^{\mathcal{P}}$ consistent with the literals in $\mathbf{a}$ produces $A_\varphi$ without increasing the state count.

Degenerate cases are included: when $\mathcal{P} = \emptyset$, the alphabet $2^\emptyset = \{\emptyset\}$ has one letter and the state bound remains $2^{c n^4}$; when $\varphi$ is unsatisfiable (for example $\varphi = \bot$), $L_\omega(A_\varphi) = \emptyset$.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Adorned pre-models and well-foundedness for the linear-time μ-calculus](adorned-pre-model.md)
- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Linear-time μ-calculus satisfiability via well-founded adorned pre-models](satisfiability-iff-well-founded-adorned-pre-model.md)
- [Büchi automata are closed under intersection](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/exists-buchi-inf.md)
- [Rank-based Büchi complementation with an explicit state bound](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/buchi-complement-bounded-wanted.md)
- [Büchi automata are closed under projection](../../../TheoryOfComputation/omega-automata-and-games/monadic-logic-on-infinite-words/buchi-automata-are-closed-under-projection.md)

## Remarks

The source's claims beyond the statement above. Vardi notes in Remark 4.5 (p. 12) that a more careful construction reduces the state count of $A_\varphi$ from $O(\exp(n^4))$ to $O(\exp(n^3))$ in the full version of the paper, and extends the construction to the logic $\mu\mathrm{TL}$ with past temporal connectives by converting and complementing a two-way Büchi automaton in Section 4 (Lemma 4.1, Lemma 4.2, Theorem 4.3 and Theorem 4.4, pp. 10-11).

## Sources

- M. Y. Vardi, "A temporal fixpoint calculus", in *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 1988)*, ACM, 1988, pp. 250-259, [doi:10.1145/73560.73582](https://doi.org/10.1145/73560.73582); read in the [author's copy](https://www.cs.rice.edu/~vardi/papers/popl88rj.pdf), Section 3 (pp. 8-9, automata $A_1$ and $A_2$, intersection and projection for $\nu\mathrm{TL}$), Theorem 4.4 (p. 11) and Remark 4.5 (p. 12), citing A. P. Sistla, M. Y. Vardi and P. Wolper, *The complementation problem for Büchi automata with applications to temporal logic*, Theoretical Computer Science 49(2-3):217-237, 1987, for the $O(16^{m^2})$ complementation bound (Theorem 3.2, p. 9; not read; unverified).
