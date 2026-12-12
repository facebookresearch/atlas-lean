# Path feasibility with two-way transducers is hard for every level of exponential space

Already for loop-free string programs whose only operations are two-way finite transducers, with assertions given by recognisable relations, path feasibility, with the alphabet part of the input, is hard for $n$-fold exponential space for every $n \ge 1$.

For a natural number $k$ put $\exp_0(k) = k$ and $\exp_{j+1}(k) = 2^{\exp_j(k)}$. For $n \ge 1$, $n$-EXPSPACE is the class of decision problems decided by a deterministic Turing machine that uses at most $\exp_n(p(m))$ tape cells on every input of length $m$, for some polynomial $p$; for $n = 1$ this is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md). Let $\mathrm{SL}[\mathrm{2FT}]$ be the fragment of [the string constraint language SL](string-constraint-language-sl.md) whose assignments all have the form $y := T(x)$ with a [two-way finite transducer](two-way-finite-transducers.md) $T$, its assertions being recognisable relations given by representations.

For every $n \ge 1$, the path feasibility problem of $\mathrm{SL}[\mathrm{2FT}]$, whose input is a finite alphabet $\Sigma$ together with a program of $\mathrm{SL}[\mathrm{2FT}]$ over $\Sigma$ (the alphabet is part of the input), is $n$-EXPSPACE-hard under polynomial-time many-one reductions.

## Depends on

- [The string constraint language SL](string-constraint-language-sl.md)
- [Two-way finite transducers](two-way-finite-transducers.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Nondeterministic Turing machine computations as torus tilings with an initial condition](../../np-completeness/strings-and-puzzles/tilings-packings-and-puzzles/tiling-and-packing/turing-machine-computations-as-torus-tilings.md)

## Remarks

The source's claims beyond the statement above. "Proposition 4.7. The path feasibility problem of the following two fragments is non-elementary: SL with 2FTs, and SL with FTs+replaceAll." (Section 4.2.) The source defines: "non-elementary (problems not a member of the class elementary, where elementary comprises elementary recursive functions, which is the union of the complexity classes exptime, 2-exptime, 3-exptime, . . ., or alternatively, the union of the complexity classes expspace, 2-expspace, 3-expspace, . . .)" (Section 2, "Computational Complexity"). Its proof reduces tiling problems and concludes: "Thus, with n + 1 transducers, we can encode a n-expspace-hard problem." (Appendix A.4.) The facts on tiling problems that the proof uses are cited by the source: "Tiling problems characterise many complexity classes [11]." (Appendix A.1), [11] being E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997. The second fragment is treated on [path feasibility with one-way transducers and replaceAll is hard for every level of exponential space](sl-with-one-way-transducers-and-replaceall-is-hard-for-every-exponential-space.md).

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 2 ("Computational Complexity"), Section 4.2 (the fragments $\mathrm{SL}[O]$), Theorem 4.5, Proposition 4.7 with the sketch after it (polynomial size: "Solving a tiling problem of corridor width $m$ can be reduced to checking whether a 2FT of size polynomial in $m$ and the number of tiles can output a specified symbol $\top$"), and Appendix A (Sections A.1–A.4, the reduction from tiling problems over corridors of $n$-fold exponential width; A.1 cites Börger, Grädel and Gurevich for the facts on tiling problems; polynomial size in A.3: "This can be done with a polynomial number of states").
