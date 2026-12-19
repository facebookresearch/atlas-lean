# Ol'shanskii's non-amenable Tarski monster

Ol'shanskii constructed a $2$-generated infinite periodic group (a Tarski monster in which every proper nontrivial subgroup is cyclic of large prime order $p$) that admits no left-invariant mean and contains no free subgroup of rank $2$.

**Theorem (Ol'shanskii, 1980).** There exists a $2$-generated infinite group $G$ (a Tarski monster of sufficiently large prime exponent $p$) such that:

1. every proper nontrivial subgroup of $G$ is cyclic of order $p$, so $G$ is periodic and contains no subgroup isomorphic to $F_2$; and
2. $G$ admits no left-invariant mean (is non-amenable).

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Existence of Tarski monsters](../../../../GroupTheory/periodic-and-locally-finite-groups/quasi-finite-groups/tarski-monsters/infinite-group-with-prime-order-subgroup-2.md), for the subgroup condition, not non-amenability
- [Reduced cogrowth of a free presentation](../analytic-tests/reduced-cogrowth-of-a-free-presentation.md), for the convention on reduced words
- [The Grigorchuk–Cohen cogrowth criterion](../analytic-tests/cogrowth-criterion-for-amenability.md), for the analytic step of the expansion

## Proof depends on

- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Ball in the word metric](../f-lner-sets-and-polynomial-growth/word-ball.md)
- [Kesten's spectral radius criterion for amenability](../analytic-tests/kesten-spectral-radius-criterion-for-amenability.md), through the cogrowth criterion

## Expansion

- Give the graded small-cancellation presentation on two generators. For the same presentation, verify infinitude, the exponent and the order of every nontrivial proper subgroup. Check the exclusion of a free subgroup of rank two using element orders. Existence of some group with the stated subgroup restriction is not a non-amenability proof.
- Write $N$ for the kernel in the free group $F_2$ on the chosen basis $X$. Use van Kampen diagrams to bound the number of distinct reduced boundary words in $N$. The estimate must cover all such words, not just the chosen defining relators.
- For the word ball $B_X(n)$ in $F_2$, obtain a strict gap below $3$ for $\limsup_{n\to\infty}|N\cap B_X(n)|^{1/n}$. Pass from balls to spheres and apply the cogrowth criterion with $m=2$.

## Sources

- A. Yu. Ol'shanskii, [*On the problem of the existence of an invariant mean on a group*](https://m.mathnet.ru/eng/rm3788), *Uspekhi Mat. Nauk* 35 (1980), no. 4, pp. 199–200 (not read; unverified).
- A. Yu. Ol'shanskii, [*On the problem of the existence of an invariant mean on a group*](https://doi.org/10.1070/RM1980v035n04ABEH001876), English translation, *Russian Math. Surveys* 35 (1980), no. 4, pp. 180–181 (not read; unverified).
- N. Monod, [*Groups of piecewise projective homeomorphisms*](https://doi.org/10.1073/pnas.1218426110), *Proc. Natl. Acad. Sci. USA* 110 (2013), no. 12, pp. 4524–4527, opening discussion citing references 6–8 (historical attribution of non-amenability to the particular monsters constructed there).
- N. Monod, [*Groups of piecewise projective homeomorphisms*](https://arxiv.org/abs/1209.5229v2), arXiv:1209.5229v2 (2013), introduction, p. 1, and references 6–8, p. 4 (same attribution, not a diagram estimate).
- R. Szwarc, [*A short proof of the Grigorchuk–Cohen cogrowth theorem*](https://www.math.uni.wroc.pl/~szwarc/pdf/cogrowth.pdf), *Proc. Amer. Math. Soc.* 106 (1989), no. 3, pp. 663–665, p. 664, Theorem 3 (the analytic test, not the construction).
