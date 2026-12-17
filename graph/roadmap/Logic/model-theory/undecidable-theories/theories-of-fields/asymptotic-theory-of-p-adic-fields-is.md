# The asymptotic theory of p-adic fields with a cross-section is undecidable

For a fixed prime $p$, the set of sentences of the language of valued fields with a cross-section that hold in all but finitely many finite extensions of the [field of $p$-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md) $\mathbb{Q}_p$ is undecidable, already for existential-universal sentences, although each single finite extension, with a suitable cross-section, is decidable in that language.

**Language.** $L_{\mathrm{val}}$ is the three-sorted language of valued fields: a field sort and a residue field sort, each with the language of rings $\{0,1,+,\cdot\}$, a value group sort with $\{0,+,<\}$ and a constant $\infty$, and function symbols for the valuation $v$ and the residue map. $L_{\mathrm{val},\times}$ adds a symbol for a *cross-section*, a group homomorphism $s : \Gamma \to K^\times$ with $v \circ s = \mathrm{id}_\Gamma$ (extended by $s(\infty) = 0$). Each finite extension $K$ of $\mathbb{Q}_p$ is viewed as an $L_{\mathrm{val},\times}$-structure with its normalized valuation and a cross-section $s_K$, which exists and corresponds to a choice of uniformizer; the source fixes an arbitrary such choice for each $K$ (Convention 2.2.6), and the result holds for any fixed choice.

**Asymptotic theory.** For a class $\mathcal{C}$ of structures, the *asymptotic theory* of $\mathcal{C}$ is the set of sentences true in all but finitely many members of $\mathcal{C}$ (up to isomorphism).

**Theorem (Kartas).** Fix a prime $p$. The asymptotic $L_{\mathrm{val},\times}$-theory of $\{K : [K : \mathbb{Q}_p] < \infty\}$ is undecidable (Theorem A). More precisely, its restriction to $\exists\forall$-sentences is already undecidable (the restatement of Theorem A in Section 4.3), and so is the asymptotic $\exists\forall$-theory of the totally ramified extensions $\{K : [K:\mathbb{Q}_p] = e(K/\mathbb{Q}_p) < \infty\}$ (Section 4.2).

By contrast, each finite extension of $\mathbb{Q}_p$, with a suitable cross-section, has a decidable $L_{\mathrm{val},\times}$-theory (Remark 1.4.2(b) of the source, which refers to §2.4 of the author's thesis; for $\mathbb Q_p$ itself this is Ax–Kochen and Ershov, Fact 1.4.1).

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Reduction modulo p in a totally ramified extension](totally-ramified-reduction-mod-p.md)
- [Truncated addition and power-of-p divisibility](truncated-p-divisibility-structure.md)
- [A polynomial test for bounded power-of-p divisibility](bounded-p-divisibility-polynomial-test.md)
- [A residue-field guard for totally ramified extensions](residue-field-guard-for-total-ramification.md)

## Expansion

The isomorphism modulo $p$ gives the truncated-ring comparison behind the Krasner–Kazhdan–Deligne approximation, and the residue-field guard transfers cofinite existential-universal truth from totally ramified extensions to all finite extensions.

1. Establish the uniform translation from existential sentences of $R_N=\mathbb F_p[t]/(t^N)$, for $N\ge1$, with the named class of $t$ and the unary predicate $\{0\}\cup\{t^j:0\le j<N\}$, to existential-universal sentences of the totally ramified extensions. The translation must respect congruence modulo $p$, retain the quantifier bound for negated atoms, and pass from cofinite truth over degrees to cofinite truth over extensions using the finite, nonempty families in each degree.
2. Establish the uniform interpretation of $I_N$ in the named-power rings. The bounded polynomial test covers ordered positive inputs below $N/3$; the full interpretation must also account for truncated addition, the named constants, and inputs excluded by the bound, including $0$ and $\infty$.
3. Establish the reduction from the Diophantine problem for $(\mathbb N;0,1,+,\mid_p)$, where $m\mid_p n$ means $n=p^s m$ for some integer $s\ge0$, to the asymptotic existential theory of the $I_N$. This uses Pheidas’s undecidability theorem, which rests on the negative solution of Hilbert’s tenth problem, and requires bounds that prevent overflow in the truncations. Then transfer undecidability to the asymptotic existential theory of the named-power rings and apply the ring-to-field translation to the totally ramified family.

The argument adapts Pheidas’s undecidability proof for $\mathbb F_p((t))$ with a cross-section. The decidability of the common theory of all finite extensions of $\mathbb Q_p$ in the pure language of rings is the separate open question recorded by Kartas.

## Sources

- Konstantinos Kartas, "An undecidability result for the asymptotic theory of p-adic fields", *Annals of Pure and Applied Logic* 174(2):103203, 2023, doi:10.1016/j.apal.2022.103203; read as arXiv:2105.03771v4, <https://arxiv.org/abs/2105.03771v4>: Theorem A of the introduction, Section 1.3 (languages and cross-sections), Section 3.3 (undecidability of fragments) and Sections 4.1–4.3 (the restated Theorem A for $\exists\forall$-sentences) of arXiv:2105.03771v4.
