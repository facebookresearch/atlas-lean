# Solvability of symmetric and skew quadratic integer systems is undecidable

For each of the following solvability problems, there exist fixed integers $m,s$ for which there is [no algorithm deciding](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) the problem. The input consists of integers $a_q^{i,j}$ for $1\le i<j\le s$ and $1\le q\le m$, and integers $b_1,\ldots,b_m$.

(a) Decide whether there are integers $x_1,\ldots,x_s$ satisfying

$$
\sum_{1\le i<j\le s}a_q^{i,j}x_ix_j=b_q
\qquad(1\le q\le m).
$$

(b) Decide whether there are integers $x_1,\ldots,x_s,y_1,\ldots,y_s$ satisfying

$$
\sum_{1\le i<j\le s}a_q^{i,j}(x_iy_j-x_jy_i)=b_q
\qquad(1\le q\le m).
$$

(b') Decide whether there are integers $x_1,\ldots,x_s,y_1,\ldots,y_s$ satisfying

$$
\sum_{1\le i<j\le s}2a_q^{i,j}(x_iy_j-x_jy_i)=b_q
\qquad(1\le q\le m).
$$

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Prove that solvability of general integer Diophantine equations reduces effectively to solvability of symmetric quadratic systems of the form in (a), with fixed numbers of variables and equations (used without proof in Skopenkov, 2023, proof of Lemma 1.4(a), citing Čadek–Krčál–Matoušek–Vokřínek–Wagner, Section 2).
- Prove that solvability of general integer Diophantine equations reduces effectively to solvability of skew quadratic systems of the form in (b), with fixed numbers of variables and equations (used without proof in Skopenkov, 2023, proof of Lemma 1.4(b), citing Čadek–Krčál–Matoušek–Vokřínek–Wagner, Section 2).
- Prove that a system in (b') with an odd right-hand side $b_q$ has no integer solution (Skopenkov, 2023, proof of Lemma 1.4(b')).
- Prove that a system in (b') whose right-hand sides are all even has exactly the integer solutions of the system in (b) with right-hand sides $b_q/2$ (Skopenkov, 2023, proof of Lemma 1.4(b')).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), read as [arXiv:2008.00492v2](https://arxiv.org/abs/2008.00492v2): Section 1, Lemma 1.4(a), (b), and (b') and its proof.

Martin Čadek, Marek Krčál, Jiří Matoušek, Lukáš Vokřínek and Uli Wagner, Extendability of continuous maps is undecidable, Discrete Comput. Geom. 51, 24–66, 2014, [published version](https://doi.org/10.1007/s00454-013-9551-8): Section 2, cited in Skopenkov's proof of Lemma 1.4.
