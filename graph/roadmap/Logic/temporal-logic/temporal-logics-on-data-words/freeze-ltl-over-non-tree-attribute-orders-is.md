# Freeze LTL over attributes that are not a tree-quasi-ordering is undecidable

Satisfiability of freeze LTL with quasi-ordered attributes is $\Sigma^0_1$-complete, hence undecidable, as soon as the attribute ordering is not a tree-quasi-ordering; tree-quasi-orderings, conversely, give decidable satisfiability.

**Theorem (Decker and Thoma).** Let $(A, \sqsubseteq)$ be a quasi-ordered set of attributes that is not a tree-quasi-ordering. Then the satisfiability problem of [$\mathrm{LTL}^{\downarrow}_A$](freeze-ltl-with-quasi-ordered-attributes.md) over $A$-attributed data words is $\Sigma^0_1$-complete.

So satisfiability of $\mathrm{LTL}^{\downarrow}_A$ is decidable iff $(A, \sqsubseteq)$ is a tree-quasi-ordering. The decidable side is shown in the same paper, where satisfiability for tree-quasi-orderings is complete for the fast-growing complexity class $\mathbf{F}_{\varepsilon_0}$. Undecidability already needs only three attributes $x \sqsubseteq z \sqsupseteq y$ with $x$, $y$ incomparable, and no past-time operators.

In the [finite-word setting](freeze-ltl-with-quasi-ordered-attributes.md), $A$ and the alphabet are finite and the data domain is infinite. The question is whether the input [sentence](is-sentence.md) holds on some nonempty finite data word. Take a computable coding of instances by natural numbers with a computable decoder that rejects invalid codes.

Completeness means that the set $S$ of codes of satisfiable sentences belongs to $\Sigma^0_1$ and that for every $B \subseteq \mathbb{N}$ in $\Sigma^0_1$ there is a total computable $f : \mathbb{N} \to \mathbb{N}$ with $n \in B \iff f(n) \in S$ for every $n$.

## Depends on

- [Guarded sentences](is-sentence.md)
- [Finite-word satisfiability](satisfiable.md)
- [Tree-quasi-ordering](is-tree-quasi-order.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The forbidden fork](is-tree-quasi-order-iff-no-fork.md)
- [Freezing a valuation](freeze-iff.md)
- [Checking a stored valuation](check-some-iff.md)
- [Existential projection preserves recursive enumerability](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)
- [The $\Sigma^0_1$ predicates are exactly the recursively enumerable predicates](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recursively enumerable predicate is the halting set of a multi-stack machine with finite alphabets](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/exists-finite-tm2-halts-on-iff-of-re-pre.md)
- [Halting agrees with evaluation for multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm2-halts-on-iff-eval-dom.md)
- [Primitive recursive coding of a finite type](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primcodable-of-fintype.md)
- [The input encoding of the single-tape emulation is primitive recursive](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primrec-tr-init-encode-nat.md)
- [The single-tape emulation preserves and reflects halting](../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-eval-dom.md)
- [A multi-stack machine is supported by all its labels](../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/supports-univ.md)
- [The emulation visits finitely many states](../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-supports.md)
- [Restriction to a supporting set of states preserves evaluation](../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md)
- [Single-tape halting many-one reduces to string rewriting reachability](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-tm0-halts-on-sr.md)
- [Reachability for rules with nonempty sides many-one reduces to PCP](../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/many-one-reducible-sr-pcp.md)
- [PCP over a finite alphabet many-one reduces to binary PCP](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-pcp-bool.md)
- [PCP is recursively enumerable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/re-pred-pcp.md)
- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A full expansion needs three results:

- **Finite certificates.** A computable test on a sentence and a nonempty finite sequence of letters equipped with a partition of the position–attribute pairs. The test must accept exactly when the sentence holds on a word with those letters and that equality pattern of data values.
- **PCP hardness.** A computable many-one reduction from each $\Sigma^0_1$ set to the [Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) over two letters. Here the domino sides may be empty but a [solution](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) must use at least one domino.
- **Freeze encoding.** For each finite non-tree preorder $(A, \sqsubseteq)$, a computable map from these instances $P$ to $\mathrm{LTL}^{\downarrow}_A$ sentences $\varphi_P$ without past operators, with $\varphi_P$ satisfiable if and only if $P$ has a solution. Correctness must cover both the three-attribute fork $x \sqsubseteq z \sqsupseteq y$ with $x,y$ incomparable and the full downward closures in any finite preorder containing the fork. Decker and Thoma adapt the PCP reduction of Bojańczyk, David, Muscholl, Schwentick and Segoufin and use ideas of Demri, Figueira and Praveen to avoid past-time operators.

## Sources

- N. Decker and D. Thoma, "On freeze LTL with ordered attributes", in *Foundations of Software Science and Computation Structures (FoSSaCS 2016)*, Lecture Notes in Computer Science 9634, Springer, 2016, pp. 269–284, doi:10.1007/978-3-662-49630-5_16; read as arXiv:1504.06355v2 (extended version), <https://arxiv.org/abs/1504.06355v2>: the theorem "Undecidability" (Theorem 5 (Section 2)) in the section "Semantics and Undecidability of LTL↓qo", its proof in the appendix (Lemma 16 (Appendix A)), and the complexity results for tree-quasi-orderings.
