# Domination lemma for first-order orders on tuples

A first-order definable linear order on tuples of positions of a word cut into similar blocks orders the tuples of each type by the block order of one coordinate, whenever those coordinates lie in different blocks.

*Types.* For $r \in \{0, 1, \dots\}$, the *rank $r$ type* of a structure $A$ with $k$ distinguished positions $\bar x = (x_1, \dots, x_k)$ is the set of first-order formulas of quantifier rank at most $r$ with $k$ free variables that are true in $A, \bar x$; $k$ is its *arity*. For arity $0$ one speaks of the rank $r$ type of the structure. Write $\equiv_r$ for having the same rank $r$ type. For a binary relation $R$ and $p \in \{1, -1\}$, $R^p$ is $R$ if $p = 1$ and the inverse $\{(v, u) \mid (u, v) \in R\}$ if $p = -1$.

**Lemma (Domination Lemma).** For all $k, m, r \in \{1, 2, \dots\}$ there is $\omega \in \{1, 2, \dots\}$ with the following property. Let $n \in \{1, 2, \dots\}$, let $w_1, \dots, w_n$ be strings over an alphabet $\Sigma$, and let $A$ be the structure of the concatenation $w_1 \cdots w_n$ with its order and letter predicates, extended with the *block order* $\sqsubset$, where $x \sqsubset y$ holds if $x$ is a position in $w_i$ and $y$ a position in $w_j$ for some $i < j$. Let $\prec$ be a linear order on the $k$-tuples of $A$ that is defined by a first-order formula of quantifier rank $r$, and let $t$ be a $k$-ary rank $\omega$ type over the vocabulary of $A$. If $w_i \equiv_\omega w_{i+1}$ for all $i \in \{1, \dots, n-1\}$ with at most $m$ exceptions, then there are a *dominating coordinate* $d \in \{1, \dots, k\}$ and a *polarity* $p \in \{-1, 1\}$ such that

$$x_d \sqsubset^p y_d \implies (x_1, \dots, x_k) \prec (y_1, \dots, y_k)$$

for all $x_1, \dots, x_k, y_1, \dots, y_k$ in $A$ such that $(x_1, \dots, x_k)$ and $(y_1, \dots, y_k)$ are both of type $t$.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Expansion

The statement is precise, but its proof, in Appendix C of the full version, goes through a more abstract Product Domination Lemma and takes several pages of case analysis, so that proof needs pages for that lemma and its parts before this page can be a task. The source proves a special case, the Rational Domination Lemma (Lemma 13 of the proceedings version), for quantifier-free orders on tuples of rational numbers, in which only the increasing tuples $x_1 < \dots < x_k$ are compared.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.1, the paragraph on types and Lemma 12 (Domination Lemma), with Lemma 13 (Rational Domination Lemma); the full proof is in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings), Appendix C, where the Domination Lemma is Lemma 13.
