# The Boone–Higman conjecture: the embedding question

Let $G$ be a finitely generated group with decidable word problem. This means that for some finite generating tuple of $G$ an algorithm decides, on every finite word in the entries and their formal inverses, whether the word represents $1$. Inputs include unreduced words and the empty word. The tuple may be empty when $G$ is trivial.

Must there be an injective homomorphism $e:G\to S$ into a group $S$ that is both finitely presented and simple? Here simplicity means that $S$ is nontrivial and has no proper nontrivial normal subgroup. Belk, Bleak, Matucci and Zaremsky (2025) state this direction of the Boone–Higman conjecture as open. It asks for existence, not a uniform algorithm to construct $S$.

## Depends on

- [Finite generation](../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Group homomorphisms](../../semigroups-and-monoids/group-homomorphism.md)
- [Signed words](../word-problem-for-groups/word.md) and [solvability of the word problem](../word-problem-for-groups/word-problem-solvable.md)
- [Finite presentation](../finite-generation-and-presentation/finitely-presented-group.md)
- [Simple groups](../../group-basics/simple-group.md)

## Proof depends on

- [Reduced representatives](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md), [primitive recursive free reduction](../word-problem-for-groups/primrec-free-group-reduce.md), [the test for reduced words](reduced-word-test.md) and [preservation of the represented element](free-reduction-value.md), for the input convention.
- [The universal property of free groups](../../free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md), for substitutions on generators.
- [Groups given by generators and relations](../finite-generation-and-presentation/generators-and-relations/presented-group.md) and [finite presentability from finite generators and relators](finite-presentation-witness.md), for the target.
- [Kernels](../../group-basics/group-homomorphism-kernel.md), [the first isomorphism theorem](../../group-basics/first-isomorphism-groups.md) and [injectivity on quotients](injectivity-on-quotients.md), for descent to $G$.
- [Subgroup correspondence for a quotient](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), for simplicity of the target.
- To answer the question affirmatively by this method, one must find a presentation and substitution satisfying both checks below.

## Expansion

Fix a generating tuple witnessing decidability. Write $F_n$ for the free group on its $n$ letters and $\varphi:F_n\to G$ for evaluation. Separate the conversion between the given word test and a test accepting exactly the reduced words in $\ker\varphi$.

For a presentation of a candidate target, let $m\geq 0$ be an integer, $R$ a finite subset of $F_m$, $N$ its normal closure and $q:F_m\to F_m/N$ the quotient map. Describe the images of the original generators by words in the new generators, giving a substitution $u:F_n\to F_m$. Separate two checks on these data:

- **Embedding.** Show that $\ker\varphi\subseteq u^{-1}(N)$ makes $\varphi(w)\mapsto q(u(w))$ well defined, and that the reverse inclusion makes it injective. Conversely, given an embedding into this quotient, lift the images of the generators to recover a substitution satisfying both inclusions.
- **Simplicity.** Check that $N$ is proper and that for each $v\in F_m$ outside $N$, the normal closure of $R\cup\{v\}$ is all of $F_m$. This concerns the whole quotient, not just the image of $G$.

## Sources

- Boone and Higman's conjecture as stated in J. Belk, C. Bleak, F. Matucci and M. C. B. Zaremsky, [*Progress around the Boone–Higman conjecture*](https://arxiv.org/abs/2306.16356v3) (2025), §1, p. 1 (question and open direction), and §3.1, p. 5, item (2) (word problem). The presentation checks are derived here, not a solution of the conjecture.
- For the presentation of a given finitely presented group and surjectivity of its quotient map only: Mathlib, [`Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FinitelyPresentedGroup.lean#L131 "Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup") and [`PresentedGroup.mk_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PresentedGroup.lean#L61 "PresentedGroup.mk_surjective").
