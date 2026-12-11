# The problem $C \not\models v = w$ for Tseitin's semigroup reduces to satisfiability in $L_\emptyset(\mathsf{H}_{12})$ and $L_\emptyset(\mathsf{E}_{10})$

From two nonempty words over $a, b, c, d, e$ one can compute a sentence with the single Henkin quantifier $\mathsf{H}_{12}$ in the empty vocabulary, and one with $\mathsf{E}_{10}$, that has a model exactly when some semigroup satisfies the defining relations of Tseitin's semigroup but not the equation between the two words.

**Theorem (Zdanowski).** Let $\Sigma = \{a, b, c, d, e\}$ and let $C$ be [Tseitin's semigroup](tseitin-s-semigroup.md), with its seven defining relations $ac = ca$, $ad = da$, $bc = cb$, $bd = db$, $eca = ce$, $edb = de$ and $cca = ccae$. For nonempty words $v, w$ over $\Sigma$, write $C \models v = w$ when every semigroup satisfies the [quasi-identity](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/quasi-identity.md) whose premises are the seven relations and whose conclusion is $v = w$, in the sense of [Holds In](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/holds-in.md): for every semigroup $M$ and every assignment of elements of $M$ to $a, \dots, e$ under which the two sides of each relation have the same value, $v$ and $w$ have the same value. For a Henkin quantifier $Q$, $L_\emptyset(Q)$ is first-order logic with equality and no other non-logical symbol, extended by $Q$, as on [Henkin quantifiers](henkin-quantifiers.md), with its [formulas](formula.md), [sentences](sentence.md) and their [truth](realize-2.md) in a structure under the [semantics of Henkin prefixes](realize.md); $\mathsf{H}_{12}$ and $\mathsf{E}_{10}$ are the prefixes of [H](h.md) and [E](e.md) for $n = 12$ and $n = 10$. A sentence of $L_\emptyset(Q)$ is *satisfiable* if it is true in some structure with a nonempty universe. Then the problem whether $C \not\models v = w$ reduces to the satisfiability problem for $L_\emptyset(\mathsf{H}_{12})$, and to the satisfiability problem for $L_\emptyset(\mathsf{E}_{10})$: there is a computable map $f$ sending each pair $(v, w)$ of nonempty words over $\Sigma$ to a sentence $f(v, w)$ of $L_\emptyset(\mathsf{H}_{12})$ such that $f(v, w)$ is satisfiable if and only if $C \not\models v = w$, and there is a computable map $g$ sending each such pair to a sentence $g(v, w)$ of $L_\emptyset(\mathsf{E}_{10})$ such that $g(v, w)$ is satisfiable if and only if $C \not\models v = w$ (Section 4 of the source, p. 9, following the proof of Theorem 6, pp. 5–7).

The page assumes that the words $v$ and $w$ are nonempty, and that pairs of nonempty words over $\Sigma$ and the sentences of $L_\emptyset(\mathsf{H}_{12})$ and of $L_\emptyset(\mathsf{E}_{10})$ are coded by natural numbers through codings computable in both directions: the code of an object is computable from the object, and from a number one can compute whether it codes an object and, if it does, the object. A map is *computable* when the code of its value is computable from the code of its argument.

## Remarks

The source states: "Now, to express for arbitrary words $v, w$ over the alphabet $\{a, \ldots, e\}$ that $C \not\models v = w$ it suffices to follow the proof of theorem 6. One need only to add a proper first order prefix to formulas above and the formula $\varphi_{v \neq w}$. Thus, we reduced the problem whether $C \not\models v = w$ to the satisfability problem for $L(\mathsf{H}_{12})$ or $L(\mathsf{E}_{10})$." (p. 9). The formulas it refers to are its formula with the quantifier $\mathsf{H}_{12}$, of which it states "The following formula describes the equations from the semigroup $C$." (p. 8), and its formula with the quantifier $\mathsf{E}_{10}$, introduced by "Now let us describe the equations from $C$ with the quantifier $\mathsf{E}_{10}$." (p. 9). In the proof of Theorem 6 it defines: "The word problem for $E$ is the set of equations $v = w$ of words from $\Sigma^*$ such that any semigroup satisfying $E$ satisfies also $v = w$. We denote this by $E \models v = w$." (p. 5), and it states: "By the representation theorem for semigroups each semigroup is isomorphic to a semigroup of unary functions with the composition as the semigroup operation." (p. 5).

The page adds that $v$ and $w$ are nonempty, where the source takes words from $\Sigma^*$, and it adds the codings and the meaning of a computable map, which the source does not fix.

The source's claims beyond the statement above. For a semigroup $E$ on the alphabet $\{a, b\}$, the proof of Theorem 6 builds a formula (1) from the first-order prefix $\exists t_0 \ldots t_l s_0 \ldots s_k$, a quantifier $\mathsf{H}_n$ and the formula $\varphi_{v \neq w}$ (pp. 6–7), and states: "It follows that the formula (1) is satisfiable if and only if there is a semigroup M with generators a, b such that it satisfies all equations from E and $M \models v \neq w$. Therefore, we reduced the problem whether $E \not\models v = w$ to the satisfability problem for $L(\mathsf{H}_n)$." (p. 7).

## Depends on

- [Tseitin's semigroup](tseitin-s-semigroup.md)
- [Quasi Identity](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/quasi-identity.md)
- [Holds In](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/holds-in.md)
- [Henkin quantifiers](henkin-quantifiers.md)
- [Henkin quantifier semantics](realize.md)
- [H](h.md)
- [E](e.md)
- [Formula](formula.md)
- [Sentence](sentence.md)
- [Realize](realize-2.md)

## Proof depends on

- [Every semigroup is isomorphic to a semigroup of transformations](every-semigroup-is-isomorphic-to-a-semigroup-of-transformations.md)
- [Holds In iff forall hom](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/holds-in-iff-forall-hom.md)

## Sources

- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4), 2019, pp. 375–386, doi:10.3233/FI-2019-1774; read as [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), the only version on arXiv, whose page numbers are used here (the published version could not be read): Section 3, proof of Theorem 6, pp. 5–7 (the word problem $E \models v = w$, the use of the representation theorem, formula (1), the formula $\varphi_{v \neq w}$, and the reduction for $L(\mathsf{H}_n)$), and Section 4, pp. 7–9 (the semigroup $C$, the formulas with $\mathsf{H}_{12}$ and $\mathsf{E}_{10}$, and the reduction for $C$).
