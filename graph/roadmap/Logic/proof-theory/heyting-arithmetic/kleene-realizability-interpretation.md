# Kleene realizability interpretation

Fix a numbering $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ ($k \ge 1$) of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md), and write $\{e\}$ for its unary ($k = 1$) partial recursive function $a \mapsto \{e\}(a)$ with Gödel number $e$.

For a natural number $e$ and a closed formula $\varphi$ of the language of [Heyting arithmetic](heyting-arithmetic.md) (evaluating closed atomic formulas $s = t$ in the standard model $\mathbb{N}$ where $0$, $S$, $+$, $\cdot$ and each primitive recursive function symbol denote their standard functions, writing $\underline{n}$ for the [numeral](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$, and writing $2^a 3^b$ for the coded pair), *$e$ realizes $\varphi$* (with respect to the fixed numbering) is defined by induction on $\varphi$:

1. $e$ realizes a closed atomic formula $A$ if $e = 0$ and $A$ is true in $\mathbb{N}$;
2. no natural number realizes $\bot$;
3. $e$ realizes $\varphi_1 \wedge \varphi_2$ if $e = 2^a 3^b$ where $a$ realizes $\varphi_1$ and $b$ realizes $\varphi_2$;
4. $e$ realizes $\varphi_1 \vee \varphi_2$ if $e = 2^0 3^a$ with $a$ realizing $\varphi_1$, or $e = 2^1 3^a$ with $a$ realizing $\varphi_2$;
5. $e$ realizes $\varphi_1 \to \varphi_2$ if $\{e\}(a)$ is defined and realizes $\varphi_2$ whenever $a$ realizes $\varphi_1$;
6. $e$ realizes $\exists x\, \varphi(x)$ if $e = 2^n 3^a$ where $a$ realizes $\varphi(\underline{n})$;
7. $e$ realizes $\forall x\, \varphi(x)$ if $\{e\}(n)$ is defined and realizes $\varphi(\underline{n})$ for every $n \in \mathbb{N}$ (so $\{e\}$ is a total recursive function).

A closed formula $\varphi$ is *realizable* (with respect to the fixed numbering) if some $e \in \mathbb{N}$ realizes $\varphi$. A formula $\varphi$ whose free variables are the distinct variables $x_1, \dots, x_k$ with $k \ge 1$ is *realizable* if there exists a total recursive function $f : \mathbb{N}^k \to \mathbb{N}$ such that $f(n_1, \dots, n_k)$ realizes $\varphi(\underline{n_1}, \dots, \underline{n_k})$ for all $n_1, \dots, n_k \in \mathbb{N}$.

## Remarks

Sørensen and Urzyczyn's Definition 11.5.1 (pp. 176–177) states the clauses for closed formulas of arithmetic using the Gödel numbering $\{z\}(x_1, \dots, x_n) = \Phi_n(z, x_1, \dots, x_n)$ with primitive recursive $S^m_n$ functions recalled on p. 177, and applies them to formulas of HA (whose language adds function symbols for all primitive recursive functions, Section 11.4, p. 174) in Theorem 11.5.2 (p. 178); their numerals are $1 + \dots + 1$ in a signature with $1$ instead of $S$ (Section 11.1, p. 169), whereas the page uses the numerals built from $0$ and $S$ on [Numerals](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md). Troelstra (Section 1.2, pp. 577–578) gives corresponding clauses, with some standard primitive recursive pairing $\mathbf{p}$ and its inverses $\mathbf{p}_0, \mathbf{p}_1$ in place of $2^a 3^b$ and with every number realizing a true equation $t = s$, and notes that the definition extends to open formulas via universal closure.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Numerals](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Kleene's enumeration and s-m-n theorems](../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)

## Proof depends on

None.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 11.4, p. 174 (language of HA); Section 11.5, Definition 11.5.1 and pp. 176–177 (Kleene realizability, Gödel numbering $\{z\}(x_1, \dots, x_n)$, and Kleene's normal form and $S^m_n$ theorems).
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 1.2, pp. 577–578 (realizability by numbers).
