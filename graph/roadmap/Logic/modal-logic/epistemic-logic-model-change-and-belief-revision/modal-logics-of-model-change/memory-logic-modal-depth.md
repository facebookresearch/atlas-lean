# Modal depth of a memory-logic formula

The *modal depth* $\mathrm{md}(\varphi)$ of a formula $\varphi$ of the [monomodal memory logic](monomodal-memory-logic.md)
$\mathcal{ML}(\mathsf r,\mathsf k)$ is defined by recursion on $\varphi$:

$$
\begin{aligned}
\mathrm{md}(p) &= 0 \quad (p \text{ a letter}), & \mathrm{md}(\mathsf k) &= 0,\\
\mathrm{md}(\neg\varphi) &= \mathrm{md}(\varphi), & \mathrm{md}(\mathsf r\varphi) &= \mathrm{md}(\varphi),\\
\mathrm{md}(\varphi\wedge\psi) &= \max\{\mathrm{md}(\varphi),\mathrm{md}(\psi)\}, & \mathrm{md}(\Diamond\varphi) &= 1+\mathrm{md}(\varphi).
\end{aligned}
$$

Only the diamond adds to the depth; remember and known do not.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)

## Proof depends on

None.

## Remarks

Two other depths in the wiki are different notions: the [depth of a modal μ-calculus formula](../../modal-calculus/depth.md)
counts every connective along a root-to-leaf path, and the
[modal depth of Hennessy–Milner observation formulas](../../bisimulation/weak-hennessy-milner-logic/modal-depth.md)
measures the nesting of the modalities of a labelled transition system.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Definition 7, p. 5.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §3, Definition 18, p. 13.
