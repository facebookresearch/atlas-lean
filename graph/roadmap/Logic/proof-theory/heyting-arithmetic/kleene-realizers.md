# Kleene realizability

Fix an acceptable numbering $e \mapsto \{e\}$ of the unary partial recursive functions on
$\mathbb{N}$. As in the hypotheses of [Rogers's fixed-point theorem](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md),
evaluation $(e,x) \mapsto \{e\}(x)$ is partial recursive, every unary partial recursive function
has an index, and for each partial recursive $g : \mathbb{N}^2 \rightharpoonup \mathbb{N}$ there
is a total computable $s : \mathbb{N} \to \mathbb{N}$ such that $\{s(a)\}(x)$ and $g(a,x)$
agree in definedness and value for all $a,x \in \mathbb{N}$.

In the [program numbering](program-godel-numbers.md), $\{e\}(x)$ means the
[output](program-evaluation-is-partial-recursive.md) $U(c_e,x)$ of program number $e$ on input $x$.
The [primitive recursive pairing](primitive-recursive-pairing.md) used for program inputs is
distinct from the code $2^a 3^b$ for a pair of numbers in the realizability clauses.

For $e \in \mathbb{N}$ and a closed formula $\varphi$ of [Heyting arithmetic](heyting-arithmetic.md),
define *$e$ realizes $\varphi$* by induction on $\varphi$. Below, $a,b,n$ range over
$\mathbb{N}$, and $\varphi(\underline{n})$ is the result of replacing $x$ in $\varphi(x)$ by
the [numeral](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) for $n$.

1. $e$ realizes an atomic formula $A$ if $e = 0$ and $A$ is true in $\mathbb{N}$. No number realizes $\bot$.
2. $e$ realizes $\varphi_1 \wedge \varphi_2$ if $e = 2^a 3^b$ where $a$ realizes $\varphi_1$ and $b$ realizes $\varphi_2$.
3. $e$ realizes $\varphi_1 \vee \varphi_2$ if $e = 2^0 3^a$ with $a$ realizing $\varphi_1$, or $e = 2^1 3^a$ with $a$ realizing $\varphi_2$.
4. $e$ realizes $\varphi_1 \to \varphi_2$ if $\{e\}(a)$ is defined and realizes $\varphi_2$ whenever $a$ realizes $\varphi_1$.
5. $e$ realizes $\exists x\, \varphi(x)$ if $e = 2^n 3^a$ where $a$ realizes $\varphi(\underline{n})$.
6. $e$ realizes $\forall x\, \varphi(x)$ if $\{e\}$ is a total recursive function with $\{e\}(n)$ realizing $\varphi(\underline{n})$ for every $n$.

A closed formula is *realizable* if some number realizes it. A formula $\varphi$ with distinct free
variables $x_1,\ldots,x_k$, where $k \ge 1$, is realizable if there is a total recursive
function $f : \mathbb{N}^k \to \mathbb{N}$ such that for every tuple $(n_1,\ldots,n_k)$,
$f(n_1,\ldots,n_k)$ realizes the closed instance $\varphi(\underline{n_1},\ldots,\underline{n_k})$.

## Remarks

Troelstra (Section 1.2, pp. 577–578) gives corresponding clauses, with some standard primitive recursive
pairing $\mathbf{p}$ and its inverses $\mathbf{p}_0, \mathbf{p}_1$ in place of $2^a 3^b$ and with every number
realizing a true equation $t = s$, and notes that the definition extends to open formulas via universal closure.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Formulas](iformula.md)
- [Simultaneous substitution](subst.md)
- [Numerals](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Pairing natural numbers is primitive recursive](primitive-recursive-pairing.md)
- [Gödel numbers of programs for partial recursive functions](program-godel-numbers.md)
- [Program evaluation is partial recursive](program-evaluation-is-partial-recursive.md)
- [Partial recursive functions are exactly the functions computed by programs](partial-recursive-iff-program.md)
- [Parametrized s-m-n theorem](../../../TheoryOfComputation/computability/exists-computable-code.md): computable choice of program codes for a partial recursive family.

## Proof depends on

None.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Section 11.5, Definition 11.5.1, pp. 176–177, and the remarks after it.
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 1.2, pp. 577–578 (realizability by numbers).
- ATLAS, [the numbering hypotheses of `MetaMathlibExt.acceptableNumbering_fixed_point`](https://github.com/facebookresearch/atlas-lean/blob/748a763f23e14014678ae008b62cdf7341bf2f13/library/MathlibExt/Computability/RiceTheorem.lean#L41-L47).
