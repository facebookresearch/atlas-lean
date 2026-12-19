# A Diophantine model of the positive integers implies undecidability over a rational subring

Let $S$ be a computable set of rational primes and let $R=\mathbb Z[1/S]$ be the rationals whose reduced denominators have no prime factors outside $S$. A Diophantine model of the positive integers in $R$ is a bijection $\varphi:\mathbb Z_{>0}\to A$ onto a subset $A\subseteq R$ such that $A$ and the two relations

$$
\{(\varphi(i),\varphi(j),\varphi(i+j)):i,j\in\mathbb Z_{>0}\},\qquad
\{(\varphi(i),\varphi(j),\varphi(ij)):i,j\in\mathbb Z_{>0}\}
$$

are Diophantine over $R$. This means that each set is defined by a polynomial equation over $R$ with additional existentially quantified variables ranging over $R$.

**Lemma (Eisenträger–Everest, following Definition 1.4).** If $R$ admits such a model, Hilbert's tenth problem over $R$ is undecidable. The reduction uses the model's domain for positive-integer variables and its two Diophantine graphs for arithmetic; it does not require the positive integers themselves to be a Diophantine subset of $R$.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Kirsten Eisenträger and Graham Everest, *Descent on elliptic curves and Hilbert's tenth problem*, Proc. Amer. Math. Soc. 137 (2009), no. 6, 1951–1959, https://doi.org/10.1090/S0002-9939-08-09740-2; [arXiv:0707.1485v5](https://arxiv.org/pdf/0707.1485v5), Definition 1.4 and the discussion of models and transfer immediately following it, pp. 2–3; application after Lemma 3.3, p. 8.
- Alexandra Shlapentokh, *Defining integers*, Bull. Symbolic Logic 17 (2011), no. 2, 230–251, https://doi.org/10.2178/bsl/1305810912; [arXiv:1008.0809v1](https://arxiv.org/pdf/1008.0809v1), Proposition 3.5(2) and Theorem 4.1, p. 9.
