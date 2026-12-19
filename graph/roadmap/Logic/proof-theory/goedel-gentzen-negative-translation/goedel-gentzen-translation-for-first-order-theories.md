# Gödel–Gentzen negative translation for first-order theories

Fix a first-order signature $L$. Let $T$ be any set of closed $L$-formulas (sentences, that is, formulas with no free variables), used as nonlogical axioms, and let $\sigma$ be a closed $L$-formula (sentence). Write $g(T) = \{g(\tau) : \tau \in T\}$, where $g$ is the [Gödel–Gentzen negative translation](goedel-gentzen-translation.md). Then

$$T \vdash_c \sigma \quad \text{if and only if} \quad g(T) \vdash_i g(\sigma),$$

where $T \vdash_c \sigma$ denotes derivability in [natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md) ($\Gamma_0 \vdash_c \sigma$ for some finite $\Gamma_0 \subseteq T$) and $g(T) \vdash_i g(\sigma)$ denotes derivability in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md) ($\Delta_0 \vdash_i g(\sigma)$ for some finite $\Delta_0 \subseteq g(T)$).

Here $T$ is an arbitrary set of closed sentences used as axioms (empty, finite or infinite, consistent or inconsistent); it is not assumed to be deductively closed or to be the set of all classically valid sentences.

## Remarks

The source's claims beyond the statement above. Taking $\sigma = \bot$ shows that a classical first-order theory $T$ is consistent if and only if the intuitionistic theory $g(T)$ is consistent; when $T$ and $\sigma$ lie in the negative fragment (formulas built from $\bot$ and doubly negated atomic formulas $\neg\neg P$ using $\wedge$, $\to$ and $\forall$), $g(T)$ is intuitionistically equivalent to $T$, yielding conservation of classical over intuitionistic logic for the negative fragment and relative consistency (Gaspar, §2.5, Definition 2.15 and Theorem 2.17, pp. 57–58). Applied to Peano arithmetic, the translation turns every classical derivation from the Peano axioms into an intuitionistic derivation in Heyting arithmetic, since equality of natural numbers is decidable in Heyting arithmetic and the translation of each induction instance is again an induction instance (Moschovakis, §4.1; Avigad and Feferman, §2.1, Corollary 2.1.2 and Proof 2.1.3, p. 6).

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)
- [Natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md)
- [Gödel–Gentzen negative translation of first-order formulas](goedel-gentzen-translation.md)

## Proof depends on

- [Gödel–Gentzen translation preserves derivability from contexts](goedel-gentzen-translation-preserves-derivability.md)
- [Classical equivalence of a formula and its Gödel–Gentzen translation](classical-equivalence-of-goedel-gentzen-translation.md)

## Sources

- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, Universiteit van Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/1/PP-2006-25.text.pdf>, §3.5, Definition 29, Theorem 30 and the remark following its proof, pp. 22–23 (the biconditional $\Gamma \vdash_{\mathrm{CPC}} \varphi \iff \Gamma^n \vdash_{\mathrm{IPC}} \varphi^n$ for natural deduction and Gentzen systems; their translation $\varphi^n$ is propositional and writes $\neg\neg(\varphi^n \vee \psi^n)$ for disjunction, with Theorem 30 noted to extend to the predicate calculus and arithmetic).
- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.3, Theorem 2.9, p. 54 ($\mathsf{CL} + \Gamma \vdash A$ implies $\mathsf{IL} + \Gamma^{\mathrm{GG}} \vdash A^{\mathrm{GG}}$), §2.4, Theorem 2.12, p. 56 ($\mathsf{CL} \vdash A \leftrightarrow A^{\mathrm{GG}}$), and §2.5, Definition 2.15 and Theorem 2.17, pp. 57–58 (conservation on the negative fragment and relative consistency).
- J. Avigad and S. Feferman, "Gödel's functional ('Dialectica') interpretation", Chapter VI in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998 (not read; unverified), authors' draft of 20 July 1999 at <https://www.andrew.cmu.edu/user/avigad/Papers/dialect.pdf>, §2.1, Theorem 2.1.1, Corollary 2.1.2 and Proof 2.1.3, p. 6 (forward direction for a set of axioms $S$ and application to PA and HA; treating $\bot$ as an atomic formula, so $\bot^N = \neg\neg\bot$).
- H. Schwichtenberg, *Mathematical Logic*, lecture notes, Mathematisches Institut der LMU München, Wintersemester 2025, <https://www.mathematik.uni-muenchen.de/~schwicht/lectures/logic/ws25/ml.pdf>, §1.1.9, Theorem (a)–(b), pp. 18–19 ($\Gamma \vdash_c A \implies \Gamma^g \vdash A^g$ and converse from $\vdash_c B \leftrightarrow B^g$, where disjunction is translated as $\neg A^g \to \neg B^g \to \bot$, classical logic is minimal logic plus stability axioms for atoms, §1.1.8, p. 12, and part (b) is stated only for formulas without $\vee$ and $\exists$).
- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §4.1 (application to classical and intuitionistic arithmetic, using $\neg$ primitive with no $\bot$ and $g(\neg A) = \neg g(A)$).
