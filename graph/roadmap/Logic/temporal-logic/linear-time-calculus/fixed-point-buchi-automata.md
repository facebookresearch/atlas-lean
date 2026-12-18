# Greatest and least fixed points of Büchi automata

Let $\Sigma$ be a finite set of atomic propositions, let $X \in \Sigma$, and let $\mathcal{A} = (Q, q_0, \{\xrightarrow{a}\}_{a \in \mathrm{At}(\Sigma)}, F)$ be a finite-state nondeterministic [Büchi automaton](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md) over $\Sigma$ whose transitions are labelled by pairs $a = (a^+, a^-)$ of subsets of $\Sigma$ (enabled on a letter $b \in 2^\Sigma$ when $a^+ \subseteq b$ and $a^- \cap b = \emptyset$), such that every state has at least one outgoing transition and $\mathcal{A}$ satisfies:

1. (*Positivity in $X$.*) Whenever $q \xrightarrow{(a^+, a^-)} q'$, $X \notin a^-$.
2. (*Guardedness in $X$.*) Whenever $q_0 \xrightarrow{(a^+, a^-)} q$, $X \notin a^+$.

For each infinite word $\alpha : \mathbb{N} \to 2^{\Sigma \setminus \{X\}}$ and each subset $S \subseteq \mathbb{N}$, write $\alpha[X \mapsto S] : \mathbb{N} \to 2^\Sigma$ for the word given by $(\alpha[X \mapsto S])(j) = \alpha(j) \cup \{X\}$ if $j \in S$ and $\alpha(j)$ otherwise, and write $w^i(k) = w(i + k)$ for the $i$-th suffix of $w$. By positivity, the operator $\Phi_\alpha^{\mathcal{A}} : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ defined by

$$\Phi_\alpha^{\mathcal{A}}(S) := \{i \in \mathbb{N} \mid (\alpha[X \mapsto S])^i \in L_\omega(\mathcal{A})\}$$

is monotone on $\mathcal{P}(\mathbb{N})$ and thus has a least fixed point $\operatorname{lfp}(\Phi_\alpha^{\mathcal{A}})$ and a greatest fixed point $\operatorname{gfp}(\Phi_\alpha^{\mathcal{A}})$.

Then there exist finite-state nondeterministic Büchi automata $\nu X.\mathcal{A}$ (with $2^{O(|Q|)}$ states) and $\mu X.\mathcal{A}$ (with $2^{O(|Q|^2)}$ states) over $\Sigma \setminus \{X\}$ such that for every infinite word $\alpha : \mathbb{N} \to 2^{\Sigma \setminus \{X\}}$,

$$\alpha \in L_\omega(\nu X.\mathcal{A}) \iff 0 \in \operatorname{gfp}(\Phi_\alpha^{\mathcal{A}})$$

and

$$\alpha \in L_\omega(\mu X.\mathcal{A}) \iff 0 \in \operatorname{lfp}(\Phi_\alpha^{\mathcal{A}}).$$

Degenerate cases are included: when $\Sigma = \{X\}$, the remaining alphabet $2^{\emptyset} = \{\emptyset\}$ has one letter; when $F = \emptyset$, $L_\omega(\mathcal{A}) = \emptyset$, so $\Phi_\alpha^{\mathcal{A}}$ is constantly $\emptyset$ and both fixed-point languages are empty.

## Depends on

- [Büchi acceptance condition](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

- [Every finite-state Büchi automaton translates to a linear-time μ-calculus formula](buchi-automaton-to-linear-mu-formula.md)
- [μ-formulas denote least fixed points](sat-mu-eq-lfp.md)
- [ν-formulas denote greatest fixed points](sat-nu-eq-gfp.md)
- [Büchi automata are closed under union](../../../TheoryOfComputation/omega-automata-and-games/boolean-closure-of-b-chi-automata/exists-buchi-sup.md)

## Sources

- M. Dam, "Fixed points of Büchi automata", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 1992)*, Lecture Notes in Computer Science 652, Springer, 1992, pp. 39-50, [doi:10.1007/3-540-56287-7_93](https://doi.org/10.1007/3-540-56287-7_93); read in the [author's copy](https://www.csc.kth.se/~mfd/Papers/fba.pdf), Section 3 (pp. 3-4, atom-labelled Büchi automata and total-transition convention), Section 4 (pp. 5-6, positivity and guardedness properties 1-2, intermediate subset automaton $\mathcal{A}'$, direct/indirect trails, Theorems 2 and 3), Section 5 (pp. 7-8, Lemma 4 and Theorem 5 for $\nu X.\mathcal{A}$), Section 6 (pp. 8-10, Lemma 6 and Theorem 7 for $\mu X.\mathcal{A}$), and Section 8 (p. 11, state-count bounds $2^{O(|Q|)}$ and $2^{O(|Q|^2)}$).
