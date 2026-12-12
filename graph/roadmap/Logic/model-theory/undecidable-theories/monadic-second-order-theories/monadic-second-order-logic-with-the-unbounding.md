# The unbounding quantifier in full monadic second-order logic

Full monadic second-order logic allows individual variables over elements of a structure and set variables over arbitrary subsets of its domain. MSO+U adds one formation rule: if $\varphi$ is a formula and $X$ a set variable, then $\mathsf U X\,\varphi$ is a formula. Only $X$ becomes bound by this occurrence of $\mathsf U$.

**Semantics.** Let $M$ have domain $D$ and fix an assignment $\nu$ to the other free variables. Then

$$
M,\nu\models\mathsf U X\,\varphi
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N\;\exists S\subseteq D\;\bigl(S\text{ is finite}\ \land\ |S|\ge n\ \land\ M,\nu[X:=S]\models\varphi\bigr).
$$

The witness may depend on $n$; a single infinite witness does not meet the definition. Ordinary set quantifiers in full MSO+U still range over all subsets. In the weak variant WMSO+U they range only over finite subsets; the source reports decidability of *satisfiability* for this weak logic on infinite words and on infinite trees.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/logic-and-tree-automata/part-01/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, §1, pp. 21:1–2 (formation, semantics and the weak fragment); §3, pp. 21:4–7 (formulas defining languages of infinite words). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
