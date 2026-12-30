# Length induction in bounded arithmetic (LIND)

Let $\Gamma$ be a class of formulas in [Buss's language](buss-language.md), with induction variable $x$ and any finite number of parameters, including none. The scheme $\mathrm{LIND}(\Gamma)$ consists of the following sentences, one for each $\varphi$ in $\Gamma$, with the parameters suppressed in the notation and universally quantified over the whole implication. Here $x+1$ denotes $x+S0$.

$$
\bigl(\varphi(0)\land\forall x\,(\varphi(x)\to\varphi(x+1))\bigr)\to\forall x\,\varphi(|x|).
$$

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.LIND`.

- Olaf Beyersdorff, [*On the correspondence between arithmetic theories and propositional proof systems – a survey*](https://eprints.whiterose.ac.uk/id/eprint/74440/), *Mathematical Logic Quarterly* 55(2), 2009, §5 (pre-review numbering) (not read; unverified).
- Samuel R. Buss, [*Bounded arithmetic and propositional proof complexity*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf), in *Logic of Computation*, Springer, 1997, §2 (not read; unverified).
