# Hilbert's tenth problem is undecidable over the rational function field in two variables over the complex numbers

There is no algorithm that decides, for a polynomial equation with coefficients in $\mathbb{Z}[t_1, t_2]$, whether it has a solution in the field $\mathbb{C}(t_1, t_2)$ of rational functions in two variables over $\mathbb{C}$.

Let $K = \mathbb{C}(t_1, t_2)$, the field of rational functions in two independent variables $t_1, t_2$ over $\mathbb{C}$.

**Theorem (Kim–Roush).** Hilbert's tenth problem for $K$ with coefficients in $\mathbb{Z}[t_1, t_2]$ is undecidable: there is no algorithm that decides, for a polynomial $f \in \mathbb{Z}[t_1, t_2][x_1, \dots, x_n]$, whether $f$ has a zero in $K^n$.

Conventions: $K$ is uncountable, so the coefficients are restricted to the finitely generated ring $\mathbb{Z}[t_1, t_2]$.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Integer polynomial solvability reduces to the positive existential theory of integer pairs](integer-pair-existential-undecidability.md)
- [Two equations over complex rational functions combine into one](complex-function-field-conjunction.md)
- [A Diophantine model transfers integer-pair undecidability](integer-pair-diophantine-transfer.md)

## Expansion

The integer-pair reduction and the Davis–Putnam–Robinson–Matiyasevich theorem give positive existential undecidability with the fixed parameter $(0,1)$. The model-transfer criterion is conditional; it does not construct the model.

The geometric input is the rank-one calculation in Proposition 4.4. For a curve $E:y^2=x^3+ax+b$ over $\mathbb Q$ without complex multiplication and with $b\ne 0$, one needs to show that each twist $(t_i^3+at_i+b)Y^2=X^3+aX+b$, for $i=1,2$, has its group of $K$-points generated modulo its $2$-torsion subgroup by the infinite-order point $(t_i,1)$. The pair $(m,n)$ is encoded by the corresponding multiples of these two points. In the source, the model is constructed over $F=K(h_1,h_2)$ with $h_i^2=t_i^3+at_i+b$: the pair is represented on $E$ by $mP_1+nP_2$, where $P_i=(t_i,h_i)$.

The construction requires existential definitions of the cyclic subgroups and the model domain, including the identity point, as well as the named parameter, addition, and the predicates $\mathcal Z$, $\mathcal W$, and $D$. For $\mathcal W$, Proposition 4.2 expresses coordinate swapping in the point model, where the two diagonal points $P_1+P_2$ and $-P_1+P_2$ can also be named through their coordinates. The integer-pair structure with only the parameter $e$ does not allow this: if $D$ is false outside the prescribed inputs, the reflection $(m,n)\mapsto(-m,n)$ preserves $+$, $\mathcal Z$, $D$ and $e$, but not swapping. For $D((m,1),(n,r))$, Theorem 4.5 gives the coordinate equation when $n$ and $r$ are both nonzero; the cases $n=0$ or $r=0$ require separate treatment. Finally, the positive existential problem over $F$, with the square roots named and a predicate for membership in $K$, must be reduced to the positive existential problem over $K$.

## Sources

- K. H. Kim and F. W. Roush, *Diophantine undecidability of $\mathbb{C}(t_1, t_2)$*, J. Algebra 150 (1992), no. 1, 35–44, https://doi.org/10.1016/S0021-8693(05)80047-X; the statement as recalled in Theorem 4.1 of the version of the second source read.
- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of characteristic zero*, in: Model Theory with Applications to Algebra and Analysis, Cambridge University Press, 2008, pp. 237–254, https://doi.org/10.1017/CBO9780511735219.008; Theorem 4.1 of arXiv:math/0610162v1 states the result and its section on $\mathbb{C}(t_1, t_2)$ outlines the proof.
