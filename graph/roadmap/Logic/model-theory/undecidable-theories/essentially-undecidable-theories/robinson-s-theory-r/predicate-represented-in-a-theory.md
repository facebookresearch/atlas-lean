# Predicate represented in a theory

Let $T$ be a [theory](../essentially-undecidable-theory.md) in a first-order language $L$, let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$, and let $k \in \mathbb N$. A predicate $P \subseteq \mathbb N^k$ is *represented* in $T$ with respect to $\sigma$ by a formula $\varphi(x_0, \dots, x_{k-1})$ of $L$, whose free variables are among the distinct variables $x_0, \dots, x_{k-1}$, if for all $n_0, \dots, n_{k-1} \in \mathbb N$:

- if $(n_0, \dots, n_{k-1}) \in P$, then $T$ [proves](../../../../first-order-logic/first-order-natural-deduction/provable.md) $\varphi(t_{n_0}, \dots, t_{n_{k-1}})$;
- if $(n_0, \dots, n_{k-1}) \notin P$, then $T$ proves $\neg \varphi(t_{n_0}, \dots, t_{n_{k-1}})$.

Here $\varphi(t_{n_0}, \dots, t_{n_{k-1}})$ is the sentence obtained from $\varphi$ by substituting $t_{n_i}$ for the free occurrences of $x_i$, for each $i < k$. The predicate $P$ is *representable* in $T$ with respect to $\sigma$ when some formula represents it.

## Remarks

The source defines: "A recursive predicate (rp) $P \subseteq \mathbb N^k$ is *represented* in $T$ w.r.t. $\sigma$ by a formula $\varphi(x_0, \dots, x_{k-1})$ if $\langle n_0, \dots, n_{k-1} \rangle \in P \implies T \vdash \varphi(\underline{n_0}, \dots, \underline{n_{k-1}})$, $\langle n_0, \dots, n_{k-1} \rangle \notin P \implies T \vdash \neg\varphi(\underline{n_0}, \dots, \underline{n_{k-1}})$ for all $n_0, \dots, n_{k-1} \in \mathbb N$." (Definition 2.2, p. 6), and notes: "Definition 2.2 formally makes sense for representation of *arbitrary* predicates or partial functions in $T$." (p. 7). The page states the definition for every predicate, as the second sentence allows. The source calls the notion "representable" and adds in a footnote: "In the terminology of [12], *definable*." (p. 6), where [12] is Tarski, Mostowski and Robinson, *Undecidable Theories*.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Provability from a set of formulas](../../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

None.

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, Definition 2.2 and the remarks after it, pp. 6–7.
