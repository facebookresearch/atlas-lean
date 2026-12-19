# Support of the complex Hattori–Stallings trace, as a statement

Let $G$ be any discrete group and $R=\mathbb C[G]$. On the Grothendieck group of finitely generated projective right $R$-modules (isomorphism and direct-sum relations), take the Hattori–Stallings trace with values in finitely supported complex functions on conjugacy classes. For a module split off a finite free right module, form the idempotent projecting onto it, sum the diagonal entries and sum coefficients in each conjugacy class; extend additively to virtual classes. This is the statement that, for every virtual class, this trace is zero on each conjugacy class represented by an infinite-order element, and its support is contained in the classes represented by finite-order elements. There is no amenability hypothesis or analytic $K$-theory completion.

Bass (1976) conjectured that the Hattori–Stallings rank of a finitely generated projective module over the integral group ring vanishes away from the identity; Berrick, Chatterji and Mislin (2004) write that "In his seminal paper [1], H. Bass made the following conjecture." They state the complex group-ring form as their Conjecture 2.1, the "CG Bass Conjecture": the Hattori–Stallings trace "takes its values in the C-vector space spanned by the conjugacy classes of elements of finite order". They show that the Bost conjecture implies it (their Theorem 1.4 and Lemma 1.5), so that it holds for all amenable groups. A proof for every discrete group has been claimed in an OpenAI preprint, "The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture" (24 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [The commutator quotient of a complex group algebra](complex-group-algebra-commutator-quotient.md)

## Expansion

The [commutator quotient of a complex group algebra](complex-group-algebra-commutator-quotient.md) explains why the universal trace is expressed by summing coefficients over conjugacy classes. The remaining step is to prove that the resulting Hattori–Stallings trace on projective classes vanishes at every infinite-order conjugacy class for arbitrary discrete groups.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BassTrace.RightProjective.bassTraceModules_vanishing_and_support` in the challenge file [lean/ComparatorChallenges/BassTrace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BassTrace.lean#L470-L475), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BassTrace.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- A. J. Berrick, I. Chatterji and G. Mislin, *From acyclic groups to the Bass conjecture for amenable groups*, Math. Ann. 329 (2004), 597–621, <https://doi.org/10.1007/s00208-004-0521-6>: Section 1 (Conjecture 1.1, Theorems 1.3–1.4, Lemma 1.5) and Conjecture 2.1; read in the authors' copy, <https://hal.science/hal-00472044v1>.
- OpenAI, *The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
