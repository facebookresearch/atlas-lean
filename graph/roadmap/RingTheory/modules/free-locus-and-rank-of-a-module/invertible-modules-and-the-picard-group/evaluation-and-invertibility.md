# Invertibility of a semimodule by evaluation

Let $R$ be a commutative semiring with identity. For an $R$-semimodule $L$, let $L^\vee=\operatorname{Hom}_R(L,R)$. Call $L$ **invertible** when the canonical $R$-linear map

$$
L^\vee\otimes_R L\longrightarrow R,\qquad \lambda\otimes x\longmapsto\lambda(x),
$$

is bijective. This definition uses the dual of $L$ itself and does not require additive inverses in $R$ or $L$.

## Sources

- Charles A. Weibel, [*The K-book*, Chapter I](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.I.pdf), author’s chapter PDF of 1 September 2012, §3, Lemma 3.1 and proof, pp. 15–16, for the evaluation isomorphism of a line bundle over a commutative ring.
- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.119.2, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I), proof of (1) ⇒ (3) and the paragraph after the proof, for evaluation over a commutative ring. The declaration uses bijectivity of this particular map as its definition over a semiring.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L77 "Module.Invertible").
