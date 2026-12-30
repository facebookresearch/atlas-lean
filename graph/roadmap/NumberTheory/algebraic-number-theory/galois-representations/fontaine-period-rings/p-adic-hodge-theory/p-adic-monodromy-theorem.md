# p-adic monodromy theorem

Let $K$ be a finite extension of $\mathbb{Q}_p$. A $p$-adic representation of $G_K$ is de Rham if and only if it
is potentially semistable: for every de Rham representation $V$ there is a finite extension $K'/K$ in $\bar K$
such that $V|_{G_{K'}}$ is semistable. (The converse, that potentially semistable representations are de Rham,
is elementary.)

## Depends on

- [de Rham representations](de-rham-representations.md)
- [Semistable and potentially semistable representations](semistable-representations.md)

## Proof depends on

- [Berger's differential equation of a de Rham representation](p-adic-differential-equations/berger-differential-equation.md), for the module $N_{\mathrm{dR}}(V)$ with its connection and Frobenius structure.
- [The p-adic local monodromy theorem](p-adic-differential-equations/local-monodromy.md), applied to $N_{\mathrm{dR}}(V)$, for its quasi-unipotence.
- [Quasi-unipotence and potential semistability](p-adic-differential-equations/potential-semistability-criterion.md), for the implication from quasi-unipotence of this equation to potential semistability of $V$.
- [Semistable and potentially semistable representations](semistable-representations.md), for the converse by descent of de Rham admissibility.

## Sources

- L. Berger, *Représentations p-adiques et équations différentielles*, Invent. Math. 148 (2002), 219–284,
  author's version <https://perso.ens-lyon.fr/laurent.berger/articles/article02.pdf>: introduction,
  Théorème 0.7 (using the local monodromy theorem of André, Kedlaya and Mebkhout), and
  Corollaire 5.22 (not read; unverified).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §8.3.1, Theorem A and Remark 8.50 (the $p$-adic monodromy conjecture, first proved by Berger).
- Provenance: L. Alpöge's Lean code in the repository leanprover-community/riemann-hypothesis, commit
  79c751e0b0a5ea3bbfc20198c852fa85f28661e6
  (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>),
  whose README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0,
  uses the theorem as `GlobalTheory.Published.DeRhamPotSemistable`.
