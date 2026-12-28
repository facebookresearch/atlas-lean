# An ω-rational function whose continuity points code the solutions of an infinite correspondence problem

Let $n\ge1$, let $x_1,\dots,x_n$ and $y_1,\dots,y_n$ be nonempty words over a finite alphabet $\Gamma$, and let $\mathcal A$ be a Büchi automaton over the alphabet $\{1,\dots,n\}$. As in [the infinite PCP in a regular ω-language](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md), a *solution* of this instance is a sequence $i_1i_2\cdots\in L(\mathcal A)$ with $x_{i_1}x_{i_2}\cdots=y_{i_1}y_{i_2}\cdots$.

Let $a,b$ be two further letters and let $D$ be the set of infinite words $z=i_1c_1i_2c_2i_3c_3\cdots$ with $i_1i_2\cdots\in L(\mathcal A)$ and all $c_j\in\{a,b\}$. Define $F\colon D\to\Gamma^\omega$ by

$$
F(z)=\begin{cases}x_{i_1}x_{i_2}x_{i_3}\cdots&\text{if }c_j=a\text{ for infinitely many }j,\\ y_{i_1}y_{i_2}y_{i_3}\cdots&\text{otherwise.}\end{cases}
$$

Then $F$ is an [ω-rational function](infinitary-rational-relations-and-omega-rational.md), a Büchi transducer for it can be computed from the instance, and its continuity set is

$$
C(F)=\{i_1c_1i_2c_2\cdots\in D:i_1i_2\cdots\text{ is a solution}\}.
$$

In particular $F$ has a point of continuity if and only if the instance has a solution.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [The infinite PCP in a regular ω-language is Σ¹₁-complete](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md)

## Expansion

Compare the construction with the one in the cited proof, which may use a different coding. A formal proof needs the product of a Büchi automaton with the two conditions on the letters $c_j$.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606); in the numbering of arXiv:1107.5886v1, Theorem 4.6 and Lemma 4.7 (not read; unverified), for the question and the reduction from this correspondence problem.
- The construction and the description of the continuity set are derived here.
