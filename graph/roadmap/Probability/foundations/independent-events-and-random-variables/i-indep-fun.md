# Independent random variables

Let $\Omega$ be a set with a σ-algebra and a measure $\mu$, let $\iota$ be a set of indices, and for each $i \in \iota$
let $f_i \colon \Omega \to \beta_i$ be a function into a set $\beta_i$ with a σ-algebra $\mathcal B_i$. The family
$(f_i)_{i \in \iota}$ is independent with respect to $\mu$ if the σ-algebras
$\sigma(f_i) = \{f_i^{-1}(B) : B \in \mathcal B_i\}$ that the functions generate on $\Omega$ are independent: for every
finite set $S \subseteq \iota$, the empty set included, and all sets $A_i \in \sigma(f_i)$ for $i \in S$,

$$\mu\Big(\bigcap_{i \in S} A_i\Big) = \prod_{i \in S} \mu(A_i).$$

Equivalently, $\mu\big(\bigcap_{i \in S} f_i^{-1}(B_i)\big) = \prod_{i \in S} \mu\big(f_i^{-1}(B_i)\big)$ for every
finite set $S \subseteq \iota$ and all sets $B_i \in \mathcal B_i$ for $i \in S$. For $S = \emptyset$ the condition
reads $\mu(\Omega) = 1$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the definition: [`ProbabilityTheory.iIndepFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L135 "ProbabilityTheory.iIndepFun"), the independence of the σ-algebras the functions generate, for the constant kernel of $\mu$ and the Dirac measure on a point, with [`ProbabilityTheory.Kernel.iIndepFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Kernel/IndepFun.lean#L52 "ProbabilityTheory.Kernel.iIndepFun"), [`ProbabilityTheory.Kernel.iIndep`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Kernel/Indep.lean#L81 "ProbabilityTheory.Kernel.iIndep") and [`ProbabilityTheory.Kernel.iIndepSets`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Kernel/Indep.lean#L68 "ProbabilityTheory.Kernel.iIndepSets"), the product formula over the finite sets of indices; and, for the equivalent form, [`ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L652 "ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul").
