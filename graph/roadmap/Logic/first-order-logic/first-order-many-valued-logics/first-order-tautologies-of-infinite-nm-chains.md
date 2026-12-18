# First-order tautologies of countably infinite complete NM-chains are not recursively enumerable

For every countably infinite complete subalgebra of the nilpotent minimum algebra on $[0,1]$, the set of first-order tautologies is not recursively enumerable, and for most infinite complete subalgebras even the monadic tautologies are undecidable; in contrast, finite NM-chains have recursively axiomatizable first-order logics.

**Theorem (Bianchi).** For the [first-order nilpotent minimum logics](first-order-nilpotent-minimum-logic.md), over a countable language with countably many predicate symbols of every arity (countably many unary ones for the monadic fragment):

1. If $\mathcal{A}$ is a countably infinite topologically closed (equivalently, countably infinite complete) subalgebra of $[0,1]_{\mathrm{NM}}$, then $\mathrm{TAUT}_{\mathcal{A}}\forall$ is not recursively enumerable (Theorem 18). In particular this holds for $\mathcal{A} \in \{NM_\infty, NM_\infty^-, NM'_\infty\}$ (Corollary 6).
2. If $\mathcal{A}$ is an infinite complete subalgebra of $[0,1]_{\mathrm{NM}}$ other than $NM_\infty$ and $NM_\infty^-$, then $\mathrm{monTAUT}_{\mathcal{A}}\forall$ is undecidable (Theorem 21); in particular $\mathrm{monTAUT}_{NM'_\infty}\forall$ is undecidable (Corollary 7).

The source prints Theorem 18 for countable complete subalgebras without the word "infinite", but the hypothesis is needed: every finite NM-chain $NM_n$ is a complete subalgebra of $[0,1]_{\mathrm{NM}}$, and for finite NM-chains the first-order tautologies are recursively axiomatizable (Theorem 14), so recursively enumerable; for $NM_2 = \{0, 1\}$ they are the classical first-order validities. The monadic tautologies of finite NM-chains are decidable (Theorem 19). The whole chain $[0,1]_{\mathrm{NM}}$ is uncountable, and its first-order tautologies are the theorems of the recursively axiomatized logic $\mathrm{NM}\forall$ (Theorem 3 of the source), so they are recursively enumerable. The cases $NM_\infty$ and $NM_\infty^-$ in clause 2, and the arithmetical complexity of $\mathrm{TAUT}_{NM'^-_\infty}\forall$, are left open by the source.

The source fixes a countable language (Section 2.3 and Remark 3) without stating a richness condition, but the reductions behind the theorem introduce fresh predicate symbols, so the language must supply them; with no predicate symbols every formula is a propositional combination of constants and the tautology problem is decidable.

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [A formula is valid in a complete Gödel chain if and only if its translation is valid in the connected rotation](goedel-validity-via-connected-rotation.md)
- [Adding a negation fixpoint to a complete NM-chain preserves validity of translated formulas](negation-fixpoint-and-translated-validity.md)
- [A Gödel chain is complete if and only if its connected rotation is](connected-rotation-preserves-completeness.md)
- [Recognizability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The proof transfers results on first-order Gödel logics, whose truth values form a [Gödel chain](goedel-chains.md): by results cited in the source (Theorems 17 and 20), the first-order tautologies of a countable topologically closed subalgebra of $[0,1]_{\mathrm{G}}$ are not recursively enumerable (Baaz, Preining and Zach state this for countably infinite sets of truth values), and the monadic tautologies of an infinite complete subalgebra of $[0,1]_{\mathrm{G}}$ are undecidable, with the possible exception of $G_\uparrow$. A complete subalgebra of $[0,1]_{\mathrm{NM}}$ with a fixpoint is taken to be the [connected rotation](connected-rotation-of-a-goedel-chain.md) $\mathcal{B}_{\mathrm{NM}}$ of a complete Gödel chain $\mathcal{B}$ (Remark 2), the [squaring translation](squaring-translation.md) gives $\mathcal{B} \models \varphi$ iff $\mathcal{B}_{\mathrm{NM}} \models \varphi^*$ (Corollary 5), a chain without fixpoint is handled by adding one (Theorem 15), and $G_\uparrow$ corresponds to $NM_\infty$, which explains the exception in clause 2. The linked pages state the steps the source proves, for formulas without $\exists$, the formulas for which its Definition 2 defines $\varphi^*$.

A good expansion still needs pages for: the step that, for a complete subalgebra $\mathcal{A}$ of $[0,1]_{\mathrm{NM}}$ with a negation fixpoint, finds a complete subalgebra $\mathcal{B}$ of $[0,1]_{\mathrm{G}}$, countable when $\mathcal{A}$ is, with $\mathcal{B}_{\mathrm{NM}}$ isomorphic to $\mathcal{A}$; the translation and Corollary 5 for formulas with $\exists$, or the cited results for formulas without $\exists$; and the cited results in the source's first-order language, which has predicate and constant symbols but no function symbols. Leads: M. Baaz, N. Preining and R. Zach, *First-order Gödel logics*, *Annals of Pure and Applied Logic* 147(1–2):23–47, 2007, doi:10.1016/j.apal.2007.03.001, whose Theorem 36 in arXiv:math/0601147v1 reduces validity in all finite structures to $\mathrm{TAUT}_{\mathcal{B}}\forall$ for countably infinite $\mathcal{B}$ in a language with a successor function symbol, and whose Section 6 treats the prenex, $\bot$-free and $\forall$-free fragments but not the $\exists$-free one (Section 6.3, on the $\forall$-free fragments, is the closest); and M. Baaz, A. Ciabattoni and C. G. Fermüller, *Monadic fragments of Gödel logics: decidability and undecidability results*, *LPAR 2007*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91. Further leads, not prerequisites: the existing pages *The superintuitionistic predicate logic of ω is not recursively enumerable* and *The two-variable fragment of the predicate logic of linear frames is Σ⁰₁-complete*, on Kripke models over linear frames in a language without constants or function symbols, and *Bounded commutative integral residuated lattice*, for the residuated-lattice part of an MTL-algebra.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>: Theorems 14, 15, 18, 19 and 21, Corollaries 5, 6 and 7, Definitions 1 and 2, Remark 2, Theorems 17 and 20, and Section 3.1 of arXiv:1103.6025v2.
