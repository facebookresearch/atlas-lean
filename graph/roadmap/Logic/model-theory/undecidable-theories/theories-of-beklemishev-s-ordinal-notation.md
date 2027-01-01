# Theories of Beklemishev's ordinal notation systems below ε₀ are undecidable

The elementary theory of Beklemishev's notation system for ε₀, built from words of reflection operators of the provability logic GLP, is undecidable, and so is the theory of the fragment for ω₄ and of every larger fragment with only the order and two of the operators.

**Theorem (Pakhomov).** Let $W^\omega$ be the set of finite words over the alphabet $\mathbb N$, with $\Lambda$ the empty word, and for $\alpha \le \omega$ let $W^\alpha$ be the set of words whose letters are all at most $\alpha$. For a word $A = n_1 \cdots n_k$ let $A^\#$ be the [worm](../../modal-logic/reflection-calculus-and-worms/worm.md) $\langle n_k\rangle \cdots \langle n_1\rangle\top$, that is, the worm written by the reversed word. Put $A \sim B$ iff $\mathsf{GLP} \vdash A^\# \leftrightarrow B^\#$, $A \prec B$ iff $A^\# <_0 B^\#$ in the [order on worms](../../modal-logic/reflection-calculus-and-worms/worm-lt.md), that is, $\mathsf{GLP} \vdash B^\# \to \langle 0\rangle A^\#$, and $a_i(A) = Ai$, so that $(a_i(A))^\# = \langle i\rangle A^\#$. By the [order type of worms](../../modal-logic/reflection-calculus-and-worms/exists-worm-ordinal.md), $(W^\omega/{\sim}, \prec)$ is isomorphic to $(\varepsilon_0, <)$; the fragments $W^n$ give notation systems for the towers $\omega_{n+1}$ ($\omega_0 = 1$, $\omega_{n+1} = \omega^{\omega_n}$), and:

1. the elementary theory $\mathrm{Th}(W^\omega/{\sim}, \prec, \Lambda, a_0, a_1, \ldots)$ is undecidable;
2. for every $\alpha$ with $3 \le \alpha \le \omega$, the elementary theory $\mathrm{Th}(W^\alpha/{\sim}, \prec, a_1, a_3)$ is undecidable;
3. for every $\alpha$ with $2 \le \alpha \le \omega$, the elementary theory $\mathrm{Th}(W^\alpha/{\sim}, \prec, \Lambda, a_0, a_1, a_2)$ is decidable.

The source defines $\sim$, $\prec$ combinatorially and proves the agreement with $\mathsf{GLP}$. In terms of ordinals, the theories are undecidable for the fragments for $\omega_4$ and above and decidable, with $\Lambda, a_0, a_1, a_2$, for the fragments for $\omega_3$ and above. The elementary theory of every ordinal $(\alpha, <)$ is decidable (Mostowski and Tarski), and with the meet operation $\wedge$ on words the theories of $(W^\alpha/{\sim}, \wedge)$ are undecidable for $2 \le \alpha \le \omega$ (earlier work cited by the source).

## Depends on

- [Worm](../../modal-logic/reflection-calculus-and-worms/worm.md)
- [The order `<₀` on worms](../../modal-logic/reflection-calculus-and-worms/worm-lt.md)
- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Worms have order type `ε₀`](../../modal-logic/reflection-calculus-and-worms/exists-worm-ordinal.md)
- [The ordinal function ψ in Pakhomov's weak monadic reduction](monadic-second-order-theories/cantor-ordinal-function-psi.md)
- [The covering relation from standard fundamental sequences](monadic-second-order-theories/ordinal-covering-relation.md)
- [Finite multisets are interpretable using finite sets over a ψ-closed ordinal](monadic-second-order-theories/finite-multisets-in-weak-monadic-logic.md)
- [The covering relation yields a weak monadic interpretation of ψ](monadic-second-order-theories/ordinal-covering-interprets-psi.md)
- [Elementary equivalence and agreement on sentences](../../first-order-logic/elementary-equivalence-and-agreement-on-sentences.md)

## Expansion

- **Part 1.** Undecidability in the full signature at $\alpha=\omega$ (Theorem 2).
- **Part 2.** Lavrov’s hereditary undecidability theorem for the elementary theory of finite sets with two strict linear orders, and transfer of hereditary undecidability under relative interpretation (Fact 2).
- **Part 2.** Definability of the four-letter fragment inside each larger fragment, including the full word domain (Lemma 5).
- **Part 2.** A parametric relative right-total interpretation of the theory of finite sets with two strict linear orders in the four-letter fragment with the order, $a_1$ and $a_3$ (Section 3, Lemmas 6–8).
- **Part 3, finite $\alpha\ge 2$.** Interpretation of the word structure with $\prec,\Lambda,a_0,a_1,a_2$ in the ordinal structure with order, $\psi$ and a sort of finite multisets (Lemma 12).
- **Part 3, finite $\alpha\ge 2$.** Braud’s decidability theorem for the weak monadic theory of $(\omega_\alpha,R)$, cited as Theory 3 in Section 4.
- **Part 3, $\alpha=\omega$.** Elementary equivalence of the word structures at $\omega$ and $3$ in the common signature $\prec,\Lambda,a_0,a_1,a_2$ (Section 5, Corollary 3).

## Sources

- F. N. Pakhomov, "On elementary theories of ordinal notation systems based on reflection principles", *Proceedings of the Steklov Institute of Mathematics* 289(1):194–212, 2015, <https://doi.org/10.1134/S0081543815040124>; read as arXiv:1312.3002v1, <https://arxiv.org/abs/1312.3002v1>, in which part 1 is the case $\alpha = \omega$ of Theorem 2, part 2 is Theorem 1 and part 3 is Theorem 5 (printed there under the heading "Theory"), with Fact 1, Fact 2 and Lemma 8: the Introduction (the notation system, the three results, related work), the section "Ordinal notation systems with undecidable elementary theories" (Fact 2, on hereditary undecidability under interpretation, and Lemma 8, for $W^3$; Fact 1 gives the equivalences of words), and the section "Some theories of ordinals and words" (decidability via weak monadic theories).
